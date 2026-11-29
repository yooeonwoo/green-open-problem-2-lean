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
public import Green2SumAvoiding.Proof

@[expose] public section

open Filter
open scoped Topology

namespace Green2

/-- Erdős (1965): $M(A) \le \frac{1}{3}|A| + O(1)$. -/
theorem green_2_upper_bound_erdos :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∃ A : Finset ℤ, A.card = n ∧
      (maxRestrictedSumAvoidingSubsetSize A : ℝ) ≤ A.card / 3 + C :=
  Green2RuzsaProof.green_2_upper_bound_erdos_proof

/-- Choi (1971): $M(A) \le |A|^{2/5 + o(1)}$. -/
theorem green_2_upper_bound_choi :
    ∃ (o : ℕ → ℝ) (_ : Tendsto o atTop (𝓝 0)), ∀ᶠ n in atTop, ∃ A : Finset ℤ, A.card = n ∧
      (maxRestrictedSumAvoidingSubsetSize A : ℝ) ≤ A.card ^ (2 / 5 + o A.card) :=
  Green2RuzsaProof.green_2_upper_bound_choi_proof

/-- Ruzsa (2005): $|S| < e^{C \sqrt{\log |A|}}$. -/
theorem green_2_upper_bound_ruzsa :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∃ A : Finset ℤ, A.card = n ∧
      (maxRestrictedSumAvoidingSubsetSize A : ℝ) < Real.exp (C * Real.sqrt (Real.log A.card)) :=
  Green2RuzsaProof.green_2_upper_bound_ruzsa_proof

end Green2
