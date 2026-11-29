# Upper Bounds for Sum-Avoiding Subsets (Green's Open Problem 2) in Lean 4

A complete, sorry-free Lean 4 / Mathlib formalization proving all three classical upper bounds on restricted sum-avoiding subsets in [`FormalConjectures/GreensOpenProblems/2.lean`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/2.lean):

- `Green2.green_2_upper_bound_ruzsa` (Ruzsa 2005): $M(A) < \exp(C \sqrt{\log |A|})$ (explicit $C = 7$).
- `Green2.green_2_upper_bound_choi` (Choi 1971): $M(A) \le |A|^{2/5 + o(1)}$.
- `Green2.green_2_upper_bound_erdos` (Erdős 1965): $M(A) \le |A|/3 + O(1)$.

## Proof Overview

Following I. Z. Ruzsa (2005), [`Green2SumAvoiding/Proof.lean`](Green2SumAvoiding/Proof.lean) constructs layered integer lattice balls $L = \{(2^j, 2^j x) : 0 \le j \le R,\ \|x\|_2^2 \le R - j\} \subset \mathbb{Z} \times \mathbb{Z}^d$, uses the parallelogram law and parity pigeonhole across $2^d$ classes to bound every restricted sum-avoiding subset by $R \cdot 2^d + 1$, embeds $L$ Freiman-isomorphically into $\mathbb{Z}$ via a balanced base-$M$ linear map, and chooses $d = \lfloor \sqrt{\log n} \rfloor$ to obtain $M(A) < \exp(7 \sqrt{\log n})$. Both Choi's $|A|^{2/5}$ bound and Erdős's $|A|/3$ bound follow immediately as corollaries.

## Verification

- Toolchain: Lean `v4.35.0-rc2` / Mathlib `v4.35.0-rc2`
- Standard axioms only: `[propext, Classical.choice, Quot.sound]`
- Zero `sorry`, zero `native_decide`, verified with `lake build`, `lake env leanchecker Solution`, and Palomar Comparator.

## References

- I. Z. Ruzsa, *Sum-Avoiding Subsets*, The Ramanujan Journal **9**(1–2) (2005), 77–82. https://doi.org/10.1007/s11139-005-0826-4
- S. L. G. Choi, *On a Combinatorial Problem in Number Theory*, Proc. London Math. Soc. (3) **23**(4) (1971), 629–642. https://doi.org/10.1112/plms/s3-23.4.629

## License

Apache-2.0. See [LICENSE](LICENSE).
