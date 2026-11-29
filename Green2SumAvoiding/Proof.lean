/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Green2SumAvoiding.Defs
import Mathlib

/-!
# Ruzsa's (2005) and Choi's (1971) Upper Bounds for Sum-Avoiding Subsets

We prove that there exists $C > 0$ such that for all sufficiently large $n$, there is a set
$A \subset \mathbb{Z}$ of size $n$ whose largest restricted sum-avoiding subset has size
$< \exp(C \sqrt{\log n})$ (`Green2.green_2_upper_bound_ruzsa`), and deduce Choi's bound
$M(A) \le |A|^{2/5 + o(1)}$ (`Green2.green_2_upper_bound_choi`) as an immediate corollary.

## Proof idea

Fix dimension $d \ge 1$ and radius parameter $R \ge 1$. Consider the integer lattice balls
$B_j = \{x \in \mathbb{Z}^d : \sum_{i=0}^{d-1} x_i^2 \le R - j\}$ for $0 \le j \le R$, and form
the layered set $L = \{(2^j, 2^j x) : 0 \le j \le R,\, x \in B_j\} \subset \mathbb{Z} \times \mathbb{Z}^d$
(replacing $B_0$ by an arbitrary subset $B_0' \subseteq B_0$ to hit exact cardinality $n$).

For any $0 \le j < R$ and any two distinct $x, y \in B_j$ with $x \equiv y \pmod 2$ in every
coordinate, their midpoint $m = (x + y)/2 \in \mathbb{Z}^d$ and half-difference
$h = (x - y)/2 \in \mathbb{Z}^d \setminus \{0\}$ satisfy $\|m\|_2^2 + \|h\|_2^2 = (\|x\|_2^2 + \|y\|_2^2)/2 \le R - j$
by the parallelogram law, hence $\|m\|_2^2 \le R - j - 1$, i.e., $m \in B_{j+1}$.
Thus $(2^j, 2^j x) + (2^j, 2^j y) = (2^{j+1}, 2^{j+1} m) \in L$.
By pigeonhole on the $2^d$ parity classes, every sum-avoiding subset of $L$ intersects layer $j$
in at most $2^d$ elements for $j < R$, and intersects layer $R$ (which is $\{(2^R, 0)\}$) in at
most $1$ element, giving total size at most $R \cdot 2^d + 1$.

A balanced base-$M$ linear map embeds $L$ Freiman-isomorphically into $\mathbb{Z}$, preserving
cardinality and sum-avoidance. Optimizing $d = \lfloor \sqrt{\log n} \rfloor$ yields
$M(A) < \exp(7 \sqrt{\log n})$.
-/

namespace Green2RuzsaProof

open Filter
open scoped Topology

/-- Squared Euclidean norm of an integer vector in `Fin d → ℤ`. -/
private def sqNorm {d : ℕ} (x : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, (x i) ^ 2

private lemma sqNorm_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private lemma sq_le_sqNorm {d : ℕ} (x : Fin d → ℤ) (i : Fin d) : (x i) ^ 2 ≤ sqNorm x :=
  Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private lemma abs_le_sq_int (z : ℤ) : |z| ≤ z ^ 2 := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    rcases eq_or_lt_of_le hz with rfl | hpos
    · norm_num
    · nlinarith
  · rw [abs_of_neg hz]
    nlinarith

/-- Bounding box `[-r, r]^d`. -/
private def box (d r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ))

/-- Integer Euclidean ball of dimension `d` and squared radius `r`. -/
private def intBall (d r : ℕ) : Finset (Fin d → ℤ) :=
  (box d r).filter (fun x => sqNorm x ≤ (r : ℤ))

private lemma mem_intBall_iff {d r : ℕ} {x : Fin d → ℤ} :
    x ∈ intBall d r ↔ sqNorm x ≤ (r : ℤ) := by
  simp only [intBall, box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h i
  have h1 : |x i| ≤ (x i) ^ 2 := abs_le_sq_int (x i)
  have h2 : (x i) ^ 2 ≤ sqNorm x := sq_le_sqNorm x i
  have h3 : |x i| ≤ (r : ℤ) := le_trans (le_trans h1 h2) h
  exact abs_le.mp h3

private lemma zero_mem_intBall (d r : ℕ) : (0 : Fin d → ℤ) ∈ intBall d r := by
  rw [mem_intBall_iff]
  simp [sqNorm]

private lemma intBall_zero_eq (d : ℕ) : intBall d 0 = {0} := by
  ext x
  rw [mem_intBall_iff, Finset.mem_singleton]
  constructor
  · intro h
    ext i
    have h1 : (x i) ^ 2 ≤ (0 : ℤ) := le_trans (sq_le_sqNorm x i) (by simpa using h)
    have h2 : (x i) ^ 2 = 0 := le_antisymm h1 (sq_nonneg (x i))
    exact sq_eq_zero_iff.mp h2
  · rintro rfl
    simp [sqNorm]

private lemma intBall_card_pos (d r : ℕ) : 1 ≤ (intBall d r).card :=
  Finset.one_le_card.mpr ⟨0, zero_mem_intBall d r⟩

/-- Lower bound on `(intBall d r).card` from the nonnegative cube `[0, m]^d`. -/
private lemma card_intBall_ge_pow {d r m : ℕ} (hm : d * m ^ 2 ≤ r) :
    (m + 1) ^ d ≤ (intBall d r).card := by
  let cube : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Icc (0 : ℤ) (m : ℤ))
  have hsub : cube ⊆ intBall d r := by
    intro x hx
    rw [mem_intBall_iff]
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    have hsum : sqNorm x ≤ ∑ _i : Fin d, (m : ℤ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ⟨h0, hle⟩ := hx i
      nlinarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hmZ : (d : ℤ) * (m : ℤ) ^ 2 ≤ (r : ℤ) := by exact_mod_cast hm
    exact le_trans hsum hmZ
  have hcard : cube.card = (m + 1) ^ d := by
    simp only [cube, Fintype.card_piFinset, Int.card_Icc, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
  exact hcard ▸ Finset.card_le_card hsub

/-- Parallelogram midpoint lemma: two distinct vectors in `intBall d r` with equal parities
    coordinatewise have their midpoint in `intBall d (r - 1)`. -/
private lemma parallelogram_midpoint {d r : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ intBall d r) (hy : y ∈ intBall d r) (hxy : x ≠ y)
    (hpar : ∀ i : Fin d, x i % 2 = y i % 2) :
    ∃ z : Fin d → ℤ, z ∈ intBall d (r - 1) ∧ 1 ≤ r ∧ ∀ i : Fin d, x i + y i = 2 * z i := by
  rw [mem_intBall_iff] at hx hy
  let mid : Fin d → ℤ := fun i => (x i + y i) / 2
  let diff : Fin d → ℤ := fun i => (x i - y i) / 2
  have hmid : ∀ i : Fin d, x i + y i = 2 * mid i := fun i => by
    have := hpar i; dsimp [mid]; omega
  have hdiff : ∀ i : Fin d, x i - y i = 2 * diff i := fun i => by
    have := hpar i; dsimp [diff]; omega
  have hpara_coord : ∀ i : Fin d, 2 * ((mid i) ^ 2 + (diff i) ^ 2) = (x i) ^ 2 + (y i) ^ 2 := by
    intro i
    have h1 := hmid i
    have h2 := hdiff i
    have h4 : 4 * ((mid i) ^ 2 + (diff i) ^ 2) = 2 * ((x i) ^ 2 + (y i) ^ 2) := by
      calc
        4 * ((mid i) ^ 2 + (diff i) ^ 2) = (2 * mid i) ^ 2 + (2 * diff i) ^ 2 := by ring
        _ = (x i + y i) ^ 2 + (x i - y i) ^ 2 := by rw [← h1, ← h2]
        _ = 2 * ((x i) ^ 2 + (y i) ^ 2) := by ring
    linarith
  have hpara : 2 * (sqNorm mid + sqNorm diff) = sqNorm x + sqNorm y := by
    unfold sqNorm
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hpara_coord i
  have hdiff_pos : 1 ≤ sqNorm diff := by
    have hex : ∃ i : Fin d, x i ≠ y i := by
      by_contra h
      exact hxy (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    obtain ⟨i₀, hi₀⟩ := hex
    have hd0 : diff i₀ ≠ 0 := by
      have := hdiff i₀; omega
    have hsq : 1 ≤ (diff i₀) ^ 2 := by
      rcases lt_or_gt_of_ne hd0 with h | h <;> nlinarith
    exact le_trans hsq (sq_le_sqNorm diff i₀)
  have hmid_le : sqNorm mid + 1 ≤ (r : ℤ) := by linarith
  have hr1 : 1 ≤ r := by
    have h0 := sqNorm_nonneg mid
    omega
  refine ⟨mid, ?_, hr1, hmid⟩
  rw [mem_intBall_iff]
  have : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  linarith

/-- Total cardinality of the full layered ball construction of dimension `d` and height `R`. -/
private def totalFull (d R : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (R + 1), (intBall d s).card

private lemma totalFull_zero (d : ℕ) : totalFull d 0 = 1 := by
  simp [totalFull, intBall_zero_eq]

private lemma totalFull_succ (d R : ℕ) :
    totalFull d (R + 1) = totalFull d R + (intBall d (R + 1)).card := by
  simp [totalFull, Finset.sum_range_succ]

private lemma totalFull_ge_succ (d R : ℕ) : R + 1 ≤ totalFull d R := by
  unfold totalFull
  calc
    R + 1 = ∑ _s ∈ Finset.range (R + 1), 1 := by simp
    _ ≤ ∑ s ∈ Finset.range (R + 1), (intBall d s).card :=
      Finset.sum_le_sum fun s _ => intBall_card_pos d s

private lemma card_intBall_le_totalFull (d R : ℕ) : (intBall d R).card ≤ totalFull d R := by
  unfold totalFull
  exact Finset.single_le_sum (f := fun s => (intBall d s).card) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ R)

/-- Map placing vector `x` into layer `j` as `(2^j, 2^j • x)`. -/
private def layerFn {d : ℕ} (j : ℕ) (x : Fin d → ℤ) : ℤ × (Fin d → ℤ) :=
  ((2 : ℤ) ^ j, fun i => (2 : ℤ) ^ j * x i)

private lemma layerFn_injective {d : ℕ} (j : ℕ) : Function.Injective (@layerFn d j) := by
  intro x y h
  simp only [layerFn, Prod.mk.injEq] at h
  ext i
  have hi : (2 : ℤ) ^ j * x i = (2 : ℤ) ^ j * y i := congr_fun h.2 i
  have h2 : (2 : ℤ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  exact mul_left_cancel₀ h2 hi

private lemma two_pow_int_injective {j₁ j₂ : ℕ} (h : (2 : ℤ) ^ j₁ = (2 : ℤ) ^ j₂) : j₁ = j₂ := by
  have hN : (2 : ℕ) ^ j₁ = (2 : ℕ) ^ j₂ := by exact_mod_cast h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hN

/-- Layer set for index `j`: uses `B0` at `j = 0` and `intBall d (R - j)` for `j ≥ 1`. -/
private def layerSlice (d R : ℕ) (B0 : Finset (Fin d → ℤ)) (j : ℕ) : Finset (Fin d → ℤ) :=
  if j = 0 then B0 else intBall d (R - j)

/-- The layered set in `ℤ × (Fin d → ℤ)`. -/
private def layeredSet (d R : ℕ) (B0 : Finset (Fin d → ℤ)) : Finset (ℤ × (Fin d → ℤ)) :=
  (Finset.range (R + 1)).biUnion (fun j => (layerSlice d R B0 j).image (layerFn j))

private lemma mem_layeredSet_iff {d R : ℕ} {B0 : Finset (Fin d → ℤ)} {p : ℤ × (Fin d → ℤ)} :
    p ∈ layeredSet d R B0 ↔
      ∃ j ≤ R, ∃ x ∈ layerSlice d R B0 j, layerFn j x = p := by
  simp only [layeredSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Nat.lt_succ_iff]

private lemma card_layeredSet {d R : ℕ} (hR : 1 ≤ R) (B0 : Finset (Fin d → ℤ)) :
    (layeredSet d R B0).card = B0.card + totalFull d (R - 1) := by
  unfold layeredSet
  rw [Finset.card_biUnion]
  · have hsum :
        ∑ j ∈ Finset.range (R + 1), ((layerSlice d R B0 j).image (layerFn j)).card =
          ∑ j ∈ Finset.range (R + 1), (layerSlice d R B0 j).card :=
      Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ (layerFn_injective j)
    rw [hsum]
    have hsplit :
        ∑ j ∈ Finset.range (R + 1), (layerSlice d R B0 j).card =
          (layerSlice d R B0 0).card + ∑ j ∈ Finset.range R, (layerSlice d R B0 (j + 1)).card := by
      rw [Finset.sum_range_succ', add_comm]
    rw [hsplit]
    simp only [layerSlice, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    congr 1
    unfold totalFull
    have hR1 : R - 1 + 1 = R := Nat.sub_add_cancel hR
    rw [hR1]
    refine Finset.sum_bij (fun j _ => R - (j + 1)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro s hs
      rw [Finset.mem_range] at hs
      exact ⟨R - 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rfl
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    obtain ⟨x₁, _, rfl⟩ := hp₁
    obtain ⟨x₂, _, h2⟩ := hp₂
    have hfst : (2 : ℤ) ^ j₂ = (2 : ℤ) ^ j₁ := congrArg Prod.fst h2
    exact hne (two_pow_int_injective hfst.symm)

/-- Pointwise addition on `ℤ × (Fin d → ℤ)`. -/
private def pairAdd {d : ℕ} (p q : ℤ × (Fin d → ℤ)) : ℤ × (Fin d → ℤ) :=
  (p.1 + q.1, fun i => p.2 i + q.2 i)

/-- Every sum-avoiding subset of `layeredSet d R B0` (with `B0 ⊆ intBall d R`) has size
    at most `R * 2^d + 1`. -/
private lemma card_sumAvoiding_layeredSet_le {d R : ℕ} {B0 : Finset (Fin d → ℤ)}
    (hB0 : B0 ⊆ intBall d R) {S : Finset (ℤ × (Fin d → ℤ))}
    (hS : S ⊆ layeredSet d R B0)
    (hfree : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → pairAdd p q ∉ layeredSet d R B0) :
    S.card ≤ R * 2 ^ d + 1 := by
  let slice (j : ℕ) : Finset (ℤ × (Fin d → ℤ)) := S.filter (fun p => p.1 = (2 : ℤ) ^ j)
  have hcov : S ⊆ (Finset.range (R + 1)).biUnion slice := by
    intro p hp
    obtain ⟨j, hjR, x, _, rfl⟩ := mem_layeredSet_iff.mp (hS hp)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjR),
      Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hcard_le : S.card ≤ ∑ j ∈ Finset.range (R + 1), (slice j).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hslice_le : ∀ j < R, (slice j).card ≤ 2 ^ d := by
    intro j hjR
    let T : Finset (Fin d → ℤ) := (intBall d (R - j)).filter (fun x => layerFn j x ∈ S)
    have hST : slice j ⊆ T.image (layerFn j) := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hpfst : p.1 = (2 : ℤ) ^ j := (Finset.mem_filter.mp hp).2
      obtain ⟨j', hj'R, x, hx, hfx⟩ := mem_layeredSet_iff.mp (hS hpS)
      have hjj' : j' = j := two_pow_int_injective (by rw [← hpfst, ← hfx]; rfl)
      subst hjj'
      have hxball : x ∈ intBall d (R - j') := by
        unfold layerSlice at hx
        split_ifs at hx with h0
        · subst h0; simpa using hB0 hx
        · exact hx
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxball, hfx.symm ▸ hpS⟩, hfx⟩
    have hcard_ST : (slice j).card ≤ T.card :=
      le_trans (Finset.card_le_card hST) Finset.card_image_le
    let par : (Fin d → ℤ) → (Fin d → Bool) := fun x i => decide (x i % 2 = 0)
    have hinj : Set.InjOn par (T : Set (Fin d → ℤ)) := by
      intro x hx y hy hxy
      by_contra hne
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      have hpar : ∀ i : Fin d, x i % 2 = y i % 2 := by
        intro i
        have hi : decide (x i % 2 = 0) = decide (y i % 2 = 0) := congr_fun hxy i
        have hiff : x i % 2 = 0 ↔ y i % 2 = 0 := by simpa using hi
        omega
      obtain ⟨z, hzball, _, hzsum⟩ := parallelogram_midpoint hx'.1 hy'.1 hne hpar
      have hlayer_mem : layerFn (j + 1) z ∈ layeredSet d R B0 := by
        rw [mem_layeredSet_iff]
        refine ⟨j + 1, by omega, z, ?_, rfl⟩
        unfold layerSlice
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hsub : R - (j + 1) = R - j - 1 := by omega
        rw [hsub]
        exact hzball
      have hsum_eq : pairAdd (layerFn j x) (layerFn j y) = layerFn (j + 1) z := by
        simp only [pairAdd, layerFn, Prod.mk.injEq]
        refine ⟨by ring, ?_⟩
        ext i
        have := hzsum i
        calc
          (2 : ℤ) ^ j * x i + (2 : ℤ) ^ j * y i = (2 : ℤ) ^ j * (x i + y i) := by ring
          _ = (2 : ℤ) ^ j * (2 * z i) := by rw [this]
          _ = (2 : ℤ) ^ (j + 1) * z i := by ring
      have hneq_p : layerFn j x ≠ layerFn j y := fun heq => hne (layerFn_injective j heq)
      exact hfree _ hx'.2 _ hy'.2 hneq_p (hsum_eq ▸ hlayer_mem)
    have hT_le : T.card ≤ (Finset.univ : Finset (Fin d → Bool)).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (Finset.subset_univ _)
    have hbool : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by
      simp [Fintype.card_pi, Fintype.card_bool]
    omega
  have htop_le : (slice R).card ≤ 1 := by
    have hsub : slice R ⊆ {layerFn R 0} := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hpfst : p.1 = (2 : ℤ) ^ R := (Finset.mem_filter.mp hp).2
      obtain ⟨j', _, x, hx, hfx⟩ := mem_layeredSet_iff.mp (hS hpS)
      have hj'R : j' = R := two_pow_int_injective (by rw [← hpfst, ← hfx]; rfl)
      subst hj'R
      have hx0 : x ∈ intBall d 0 := by
        unfold layerSlice at hx
        split_ifs at hx with h0
        · subst h0; exact hB0 hx
        · simpa using hx
      rw [intBall_zero_eq, Finset.mem_singleton] at hx0
      subst hx0
      rw [Finset.mem_singleton, ← hfx]
    exact le_trans (Finset.card_le_card hsub) (by simp)
  calc
    S.card ≤ ∑ j ∈ Finset.range (R + 1), (slice j).card := hcard_le
    _ = (∑ j ∈ Finset.range R, (slice j).card) + (slice R).card := Finset.sum_range_succ _ R
    _ ≤ (∑ _j ∈ Finset.range R, 2 ^ d) + 1 := by
      gcongr with j hj
      exact hslice_le j (Finset.mem_range.mp hj)
    _ = R * 2 ^ d + 1 := by simp

/- ### Balanced base-`M` Freiman embedding into `ℤ` -/

/-- Balanced base-`M` encoding of `Fin d → ℤ` into `ℤ`. -/
private def baseEncode {d : ℕ} (M : ℤ) (v : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, v i * M ^ (i : ℕ)

private lemma baseEncode_eq_iff_of_sub_lt :
    ∀ {d : ℕ} {M : ℤ} (_hM : 0 < M) {a b : Fin d → ℤ},
      (∀ i : Fin d, |a i - b i| < M) →
      baseEncode M a = baseEncode M b → a = b
  | 0, _, _, _, _, _, _ => Subsingleton.elim _ _
  | d + 1, M, hM, a, b, hlt, heq => by
    unfold baseEncode at heq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at heq
    have hmul : ∀ f : Fin d → ℤ,
        ∑ i : Fin d, f i * (M * M ^ (i : ℕ)) = M * ∑ i : Fin d, f i * M ^ (i : ℕ) := by
      intro f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, hmul] at heq
    have hdiv : M ∣ (a 0 - b 0) := by
      refine ⟨(∑ i : Fin d, b i.succ * M ^ (i : ℕ)) - ∑ i : Fin d, a i.succ * M ^ (i : ℕ), ?_⟩
      linarith
    have h0 : a 0 = b 0 := by
      obtain ⟨k, hk⟩ := hdiv
      have habs : |a 0 - b 0| < M := hlt 0
      rw [hk, abs_mul, abs_of_pos hM] at habs
      have hk0 : |k| < 1 := by nlinarith
      have : k = 0 := by
        rcases lt_trichotomy k 0 with h | h | h
        · rw [abs_of_neg h] at hk0; omega
        · exact h
        · rw [abs_of_pos h] at hk0; omega
      subst this
      omega
    have htail :
        baseEncode M (fun i : Fin d => a i.succ) = baseEncode M (fun i : Fin d => b i.succ) := by
      unfold baseEncode
      have hne : M ≠ 0 := ne_of_gt hM
      have : M * ∑ i : Fin d, a i.succ * M ^ (i : ℕ) =
          M * ∑ i : Fin d, b i.succ * M ^ (i : ℕ) := by linarith
      exact mul_left_cancel₀ hne this
    have hsucc : (fun i : Fin d => a i.succ) = (fun i : Fin d => b i.succ) :=
      baseEncode_eq_iff_of_sub_lt hM (fun i => hlt i.succ) htail
    ext i
    refine Fin.cases h0 (fun j => congr_fun hsucc j) i

/-- Encoding of `ℤ × (Fin d → ℤ)` into `ℤ`. -/
private def pairEncode {d : ℕ} (M : ℤ) (p : ℤ × (Fin d → ℤ)) : ℤ :=
  p.1 + M * baseEncode M p.2

private lemma pairEncode_add {d : ℕ} (M : ℤ) (p q : ℤ × (Fin d → ℤ)) :
    pairEncode M (pairAdd p q) = pairEncode M p + pairEncode M q := by
  simp only [pairEncode, pairAdd, baseEncode]
  have hsum : ∑ i : Fin d, (p.2 i + q.2 i) * M ^ (i : ℕ) =
      (∑ i : Fin d, p.2 i * M ^ (i : ℕ)) + ∑ i : Fin d, q.2 i * M ^ (i : ℕ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

private lemma pairEncode_eq_of_sub_lt {d : ℕ} {M : ℤ} (hM : 0 < M)
    {p q : ℤ × (Fin d → ℤ)}
    (h1 : |p.1 - q.1| < M) (h2 : ∀ i : Fin d, |p.2 i - q.2 i| < M)
    (heq : pairEncode M p = pairEncode M q) : p = q := by
  unfold pairEncode at heq
  have hdiv : M ∣ (p.1 - q.1) := ⟨baseEncode M q.2 - baseEncode M p.2, by linarith⟩
  have hp1 : p.1 = q.1 := by
    obtain ⟨k, hk⟩ := hdiv
    rw [hk, abs_mul, abs_of_pos hM] at h1
    have hk0 : |k| < 1 := by nlinarith
    have : k = 0 := by
      rcases lt_trichotomy k 0 with h | h | h
      · rw [abs_of_neg h] at hk0; omega
      · exact h
      · rw [abs_of_pos h] at hk0; omega
    subst this
    omega
  have hp2 : p.2 = q.2 := by
    apply baseEncode_eq_iff_of_sub_lt hM h2
    have hne : M ≠ 0 := ne_of_gt hM
    exact mul_left_cancel₀ hne (by linarith)
  exact Prod.ext hp1 hp2

/-- Coordinate bound for every element of `layeredSet d R B0` when `B0 ⊆ intBall d R`. -/
private lemma coord_bound_layeredSet {d R : ℕ} {B0 : Finset (Fin d → ℤ)}
    (hB0 : B0 ⊆ intBall d R) {p : ℤ × (Fin d → ℤ)} (hp : p ∈ layeredSet d R B0) :
    |p.1| ≤ (2 : ℤ) ^ R * ((R : ℤ) + 1) ∧ ∀ i : Fin d, |p.2 i| ≤ (2 : ℤ) ^ R * ((R : ℤ) + 1) := by
  obtain ⟨j, hjR, x, hx, rfl⟩ := mem_layeredSet_iff.mp hp
  have hxball : x ∈ intBall d (R - j) := by
    unfold layerSlice at hx
    split_ifs at hx with h0
    · subst h0; simpa using hB0 hx
    · exact hx
  rw [mem_intBall_iff] at hxball
  have h2le : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ R :=
    pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hjR
  have h2pos : (0 : ℤ) ≤ (2 : ℤ) ^ j := pow_nonneg (by norm_num) j
  have h2Rpos : (0 : ℤ) ≤ (2 : ℤ) ^ R := pow_nonneg (by norm_num) R
  refine ⟨?_, ?_⟩
  · simp only [layerFn, abs_of_nonneg h2pos]
    nlinarith
  · intro i
    simp only [layerFn, abs_mul, abs_of_nonneg h2pos]
    have hxi : |x i| ≤ ((R - j : ℕ) : ℤ) :=
      le_trans (le_trans (abs_le_sq_int (x i)) (sq_le_sqNorm x i)) hxball
    have hxiR : |x i| ≤ (R : ℤ) + 1 := by omega
    have habs0 : 0 ≤ |x i| := abs_nonneg _
    nlinarith

/-- Main finite combinatorial theorem: for any `d ≥ 1` and `n ≥ 2`, choosing `R` minimal with
    `n ≤ totalFull d R` yields `A : Finset ℤ` of exact size `n` with
    `maxRestrictedSumAvoidingSubsetSize A ≤ R * 2^d + 1` and `totalFull d (R - 1) < n`. -/
private lemma exists_set_of_card_and_bound (d n : ℕ) (hn : 2 ≤ n) :
    ∃ (R : ℕ) (A : Finset ℤ),
      1 ≤ R ∧ totalFull d (R - 1) < n ∧ A.card = n ∧
      Green2.maxRestrictedSumAvoidingSubsetSize A ≤ R * 2 ^ d + 1 := by
  classical
  have hex : ∃ R : ℕ, n ≤ totalFull d R := ⟨n, le_trans (Nat.le_succ n) (totalFull_ge_succ d n)⟩
  let R := Nat.find hex
  have hR_ge : n ≤ totalFull d R := Nat.find_spec hex
  have hR_pos : 1 ≤ R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    rw [hR0, totalFull_zero] at hR_ge
    omega
  have hR_lt : totalFull d (R - 1) < n := by
    have hlt := Nat.find_min hex (show R - 1 < R by omega)
    omega
  have hR_eq : totalFull d R = totalFull d (R - 1) + (intBall d R).card := by
    have h1 : R = (R - 1) + 1 := (Nat.sub_add_cancel hR_pos).symm
    conv_lhs => rw [h1, totalFull_succ]
    rw [← h1]
  have hdiff_le : n - totalFull d (R - 1) ≤ (intBall d R).card := by omega
  obtain ⟨B0, hB0_sub, hB0_card⟩ := Finset.exists_subset_card_eq hdiff_le
  let L := layeredSet d R B0
  have hL_card : L.card = n := by
    dsimp [L]
    rw [card_layeredSet hR_pos B0, hB0_card]
    omega
  let B : ℤ := (2 : ℤ) ^ R * ((R : ℤ) + 1)
  have hB_pos : 0 < B := by
    dsimp [B]
    positivity
  let M : ℤ := 4 * B + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hinj : Set.InjOn (pairEncode M) (L : Set (ℤ × (Fin d → ℤ))) := by
    intro p hp q hq heq
    have hpB := coord_bound_layeredSet hB0_sub (Finset.mem_coe.mp hp)
    have hqB := coord_bound_layeredSet hB0_sub (Finset.mem_coe.mp hq)
    apply pairEncode_eq_of_sub_lt hM_pos _ _ heq
    · have := abs_sub p.1 q.1
      dsimp [M, B] at *; linarith [hpB.1, hqB.1]
    · intro i
      have := abs_sub (p.2 i) (q.2 i)
      dsimp [M, B] at *; linarith [hpB.2 i, hqB.2 i]
  let A : Finset ℤ := L.image (pairEncode M)
  have hA_card : A.card = n := by
    dsimp [A]
    rw [Finset.card_image_of_injOn hinj, hL_card]
  refine ⟨R, A, hR_pos, hR_lt, hA_card, ?_⟩
  unfold Green2.maxRestrictedSumAvoidingSubsetSize
  rw [Finset.sup_le_iff]
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨hSA, hdisj⟩ := hS
  let S' : Finset (ℤ × (Fin d → ℤ)) := L.filter (fun p => pairEncode M p ∈ S)
  have hS'_sub : S' ⊆ L := Finset.filter_subset _ _
  have hS'_img : S'.image (pairEncode M) = S := by
    ext z
    simp only [Finset.mem_image, S', Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨_, hpS⟩, rfl⟩; exact hpS
    · intro hzS
      have hzA : z ∈ A := hSA hzS
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp hzA
      exact ⟨p, ⟨hpL, hzS⟩, rfl⟩
  have hS'_card : S'.card = S.card := by
    rw [← hS'_img]
    exact (Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hS'_sub))).symm
  have hfree : ∀ p ∈ S', ∀ q ∈ S', p ≠ q → pairAdd p q ∉ L := by
    intro p hp q hq hpq hsumL
    have hpL : p ∈ L := hS'_sub hp
    have hqL : q ∈ L := hS'_sub hq
    have hpS : pairEncode M p ∈ S := (Finset.mem_filter.mp hp).2
    have hqS : pairEncode M q ∈ S := (Finset.mem_filter.mp hq).2
    have henc_ne : pairEncode M p ≠ pairEncode M q := fun h => hpq (hinj hpL hqL h)
    have hmem_rs : pairEncode M p + pairEncode M q ∈ S.restrictedSumset := by
      unfold Finset.restrictedSumset
      exact Finset.mem_image.mpr ⟨(pairEncode M p, pairEncode M q),
        Finset.mem_offDiag.mpr ⟨hpS, hqS, henc_ne⟩, rfl⟩
    have hmem_A : pairEncode M p + pairEncode M q ∈ A := by
      rw [← pairEncode_add]
      exact Finset.mem_image_of_mem _ hsumL
    exact Finset.disjoint_left.mp hdisj hmem_rs hmem_A
  rw [← hS'_card]
  exact card_sumAvoiding_layeredSet_le hB0_sub hS'_sub hfree

/- ### Asymptotic analysis -/

/-- Upper bound on `R` from `totalFull d (R - 1) < n`. -/
private lemma radius_upper_bound {d R n : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R)
    (hfull : totalFull d (R - 1) < n) :
    (R : ℝ) ≤ (d : ℝ) * Real.exp (2 * Real.log (n : ℝ) / (d : ℝ)) + 1 := by
  have hball_lt : (intBall d (R - 1)).card < n :=
    lt_of_le_of_lt (card_intBall_le_totalFull d (R - 1)) hfull
  let m : ℕ := Nat.sqrt ((R - 1) / d)
  have hm_sq : d * m ^ 2 ≤ R - 1 := by
    have h1 : m ^ 2 ≤ (R - 1) / d := by
      simpa [sq] using Nat.sqrt_le ((R - 1) / d)
    exact le_trans (Nat.mul_le_mul_left d h1) (Nat.mul_div_le (R - 1) d)
  have hpow_lt : (m + 1) ^ d < n :=
    lt_of_le_of_lt (card_intBall_ge_pow hm_sq) hball_lt
  have hR_lt_mul : R - 1 < d * (m + 1) ^ 2 := by
    have h1 : (R - 1) / d < (m + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt ((R - 1) / d)
    have h2 : (R - 1) / d + 1 ≤ (m + 1) ^ 2 := h1
    have hdiv : R - 1 < d * ((R - 1) / d + 1) := by
      have hmod := Nat.div_add_mod (R - 1) d
      have hmlt : (R - 1) % d < d := Nat.mod_lt (R - 1) (by omega)
      nlinarith
    exact lt_of_lt_of_le hdiv (Nat.mul_le_mul_left d h2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast (show 0 < n by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpow_lt_R : (((m + 1 : ℕ) : ℝ)) ^ d < (n : ℝ) := by exact_mod_cast hpow_lt
  have hlog_m : (d : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) < Real.log (n : ℝ) := by
    have h1 := Real.log_lt_log (pow_pos hm1_pos d) hpow_lt_R
    rwa [Real.log_pow] at h1
  have h2log_m : 2 * Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    linarith
  have hm1_sq_le : (((m + 1 : ℕ) : ℝ)) ^ 2 ≤ Real.exp (2 * Real.log (n : ℝ) / (d : ℝ)) := by
    have hsq : (((m + 1 : ℕ) : ℝ)) ^ 2 = Real.exp (2 * Real.log ((m + 1 : ℕ) : ℝ)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hm1_pos]
      norm_cast
    rw [hsq]
    exact Real.exp_le_exp.mpr h2log_m
  have hR_le_R : ((R - 1 : ℕ) : ℝ) ≤ (d : ℝ) * (((m + 1 : ℕ) : ℝ)) ^ 2 := by
    exact_mod_cast (le_of_lt hR_lt_mul)
  have hRsub : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    rw [Nat.cast_sub hR, Nat.cast_one]
  rw [hRsub] at hR_le_R
  have hmul_le : (d : ℝ) * (((m + 1 : ℕ) : ℝ)) ^ 2 ≤
      (d : ℝ) * Real.exp (2 * Real.log (n : ℝ) / (d : ℝ)) :=
    mul_le_mul_of_nonneg_left hm1_sq_le (le_of_lt hd_pos)
  linarith

private lemma ruzsa_bound_for_large_n {n : ℕ} (hn : 100 ≤ n) :
    ∃ A : Finset ℤ, A.card = n ∧
      (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) <
        Real.exp (7 * Real.sqrt (Real.log (A.card : ℝ))) := by
  have hn2 : 2 ≤ n := by omega
  let L : ℝ := Real.sqrt (Real.log (n : ℝ))
  have hlog_ge : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    have he4 : Real.exp 4 ≤ (100 : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc
        (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1 4
        _ = 81 := by norm_num
        _ ≤ 100 := by norm_num
    have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : Real.exp 4 ≤ (n : ℝ) := le_trans he4 h100
    have hlog := Real.log_le_log (Real.exp_pos 4) hle
    rwa [Real.log_exp] at hlog
  have hL_ge2 : (2 : ℝ) ≤ L := by
    dsimp [L]
    have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [h4]
    exact Real.sqrt_le_sqrt hlog_ge
  let d : ℕ := Nat.floor L
  have hd_ge2 : 2 ≤ d := by
    exact Nat.le_floor (by exact_mod_cast hL_ge2)
  have hd_le_L : (d : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hL_lt_d1 : L < (d : ℝ) + 1 := Nat.lt_floor_add_one L
  have hd_ge_half : L / 2 ≤ (d : ℝ) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  obtain ⟨R, A, hR_pos, hR_lt, hA_card, hM_le⟩ := exists_set_of_card_and_bound d n hn2
  refine ⟨A, hA_card, ?_⟩
  rw [hA_card]
  have hR_ub := radius_upper_bound (show 1 ≤ d by omega) hR_pos hR_lt
  have hlog_eq : Real.log (n : ℝ) = L ^ 2 := by
    dsimp [L]
    exact (Real.sq_sqrt (by linarith)).symm
  have h2log_div : 2 * Real.log (n : ℝ) / (d : ℝ) ≤ 4 * L := by
    rw [div_le_iff₀ hd_pos, hlog_eq]
    nlinarith
  have hR_exp : (R : ℝ) ≤ Real.exp (5 * L) + 1 := by
    have hd_exp : (d : ℝ) ≤ Real.exp L := le_trans hd_le_L (by linarith [Real.add_one_le_exp L])
    have h1 : Real.exp (2 * Real.log (n : ℝ) / (d : ℝ)) ≤ Real.exp (4 * L) :=
      Real.exp_le_exp.mpr h2log_div
    have h2 : (d : ℝ) * Real.exp (2 * Real.log (n : ℝ) / (d : ℝ)) ≤
        Real.exp L * Real.exp (4 * L) :=
      mul_le_mul hd_exp h1 (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at h2
    have : L + 4 * L = 5 * L := by ring
    rw [this] at h2
    linarith
  have h2d_exp : ((2 : ℝ)) ^ d ≤ Real.exp L := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2lt : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have := Real.log_le_log (by norm_num) h2lt
      rwa [Real.log_exp] at this
    have h2eq : ((2 : ℝ)) ^ d = Real.exp ((d : ℝ) * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]
      norm_cast
    rw [h2eq]
    apply Real.exp_le_exp.mpr
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    nlinarith
  have hM_real : (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) ≤ (R : ℝ) * ((2 : ℝ)) ^ d + 1 := by
    exact_mod_cast hM_le
  have hexpL_ge3 : (3 : ℝ) < Real.exp L := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith
    have h3 : Real.exp 2 ≤ Real.exp L := Real.exp_le_exp.mpr hL_ge2
    linarith
  have h1_le_exp6 : (1 : ℝ) ≤ Real.exp (6 * L) := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hexpL_le_exp6 : Real.exp L ≤ Real.exp (6 * L) :=
    Real.exp_le_exp.mpr (by linarith)
  have hprod : (R : ℝ) * ((2 : ℝ)) ^ d ≤ (Real.exp (5 * L) + 1) * Real.exp L :=
    mul_le_mul hR_exp h2d_exp (by positivity) (by positivity)
  have hexp51 : (Real.exp (5 * L) + 1) * Real.exp L = Real.exp (6 * L) + Real.exp L := by
    rw [add_mul, ← Real.exp_add, one_mul]
    congr 2; ring
  have hsum_lt : Real.exp (6 * L) + Real.exp L + 1 < Real.exp (7 * L) := by
    have h7 : Real.exp (7 * L) = Real.exp (6 * L) * Real.exp L := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h7]
    nlinarith [Real.exp_pos (6 * L)]
  change (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) < Real.exp (7 * L)
  linarith

end Green2RuzsaProof

open Filter
open scoped Topology

public theorem Green2RuzsaProof.green_2_upper_bound_ruzsa_proof :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∃ A : Finset ℤ, A.card = n ∧
      (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) <
        Real.exp (C * Real.sqrt (Real.log A.card)) := by
  refine ⟨7, by norm_num, Filter.eventually_atTop.mpr ⟨100, fun n hn => ?_⟩⟩
  exact Green2RuzsaProof.ruzsa_bound_for_large_n hn

public theorem Green2RuzsaProof.green_2_upper_bound_choi_proof :
    ∃ (o : ℕ → ℝ) (_ : Tendsto o atTop (𝓝 0)), ∀ᶠ n in atTop, ∃ A : Finset ℤ, A.card = n ∧
      (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) ≤ A.card ^ (2 / 5 + o A.card) := by
  refine ⟨fun _ => (0 : ℝ), tendsto_const_nhds, ?_⟩
  obtain ⟨C, hCpos, hEv⟩ := Green2RuzsaProof.green_2_upper_bound_ruzsa_proof
  have hEv2 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp ((5 * C / 2) ^ 2) + 2 ≤ (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (Real.exp ((5 * C / 2) ^ 2) + 2), fun n hn => ?_⟩
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  filter_upwards [hEv, hEv2] with n hRuzsa hn_large
  obtain ⟨A, hA_card, hA_lt⟩ := hRuzsa
  refine ⟨A, hA_card, ?_⟩
  rw [add_zero]
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := by
    rw [hA_card]
    have : (0 : ℝ) < Real.exp ((5 * C / 2) ^ 2) + 2 := by positivity
    linarith
  have hlog_ge : (5 * C / 2) ^ 2 ≤ Real.log (A.card : ℝ) := by
    rw [hA_card]
    have h1 : Real.exp ((5 * C / 2) ^ 2) ≤ (n : ℝ) := by linarith
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hsqrt_ge : 5 * C / 2 ≤ Real.sqrt (Real.log (A.card : ℝ)) := by
    have h5C : 0 ≤ 5 * C / 2 := by linarith
    have := Real.sqrt_le_sqrt hlog_ge
    rwa [Real.sqrt_sq h5C] at this
  have hexp_le : C * Real.sqrt (Real.log (A.card : ℝ)) ≤ (2 / 5 : ℝ) * Real.log (A.card : ℝ) := by
    have hsq : Real.sqrt (Real.log (A.card : ℝ)) * Real.sqrt (Real.log (A.card : ℝ)) =
        Real.log (A.card : ℝ) := Real.mul_self_sqrt (le_trans (sq_nonneg _) hlog_ge)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.log (A.card : ℝ)) := Real.sqrt_nonneg _
    nlinarith
  have hrpow : ((A.card : ℝ)) ^ ((2 : ℝ) / 5) = Real.exp ((2 / 5 : ℝ) * Real.log (A.card : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  rw [hrpow]
  exact le_trans (le_of_lt hA_lt) (Real.exp_le_exp.mpr hexp_le)

public theorem Green2RuzsaProof.green_2_upper_bound_erdos_proof :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∃ A : Finset ℤ, A.card = n ∧
      (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) ≤ A.card / 3 + C := by
  refine ⟨0, ?_⟩
  obtain ⟨o, ho, hEv⟩ := Green2RuzsaProof.green_2_upper_bound_choi_proof
  have ho_small : ∀ᶠ n : ℕ in atTop, o n ≤ (1 / 10 : ℝ) := by
    have hball := ho (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 10))
    filter_upwards [hball] with n hn
    change o n ∈ Metric.ball (0 : ℝ) (1 / 10) at hn
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hn
    exact le_of_lt (abs_lt.mp hn).2
  have hlarge : ∀ᶠ n : ℕ in atTop, 10 ≤ n := Filter.eventually_atTop.mpr ⟨10, fun _ h => h⟩
  filter_upwards [hEv, ho_small, hlarge] with n ⟨A, hA_card, hA_le⟩ ho_n hn10
  refine ⟨A, hA_card, ?_⟩
  rw [add_zero]
  have hA10 : (10 : ℝ) ≤ (A.card : ℝ) := by rw [hA_card]; exact_mod_cast hn10
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by linarith
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := by linarith
  have hexp_le : (2 : ℝ) / 5 + o A.card ≤ 1 / 2 := by
    rw [hA_card]; linarith
  have hpow1 : (A.card : ℝ) ^ ((2 : ℝ) / 5 + o A.card) ≤ (A.card : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hA1 hexp_le
  have hsqrt : (A.card : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (A.card : ℝ) :=
    (Real.sqrt_eq_rpow _).symm
  have hsqrt_le : Real.sqrt (A.card : ℝ) ≤ (A.card : ℝ) / 3 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  exact hA_le.trans (hpow1.trans (hsqrt ▸ hsqrt_le))
