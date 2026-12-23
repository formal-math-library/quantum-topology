/-
The weight polynomial of a filtered graded vector space.
-/
import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Weight polynomials

A complex algebraic variety `X` has, by Deligne, a weight filtration on each of its compactly
supported cohomology groups, and its weight polynomial is the graded Euler characteristic
`∑_{i,k} (-1)^(i+k) t^k dim Gr^W_k H^i_c(X)`.  The polynomial depends on nothing but the family of
filtered vector spaces, and is defined here for any such family.

## Main definitions

* `IncreasingFiltration.weightPolynomial W`: `∑_{i,k} (-1)^(i+k) t^k dim Gr^W_k V i`.
-/

universe u v

namespace IncreasingFiltration

variable {K : Type u} [Field K] {V : ℕ → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- The weight polynomial of a graded vector space `V` with an increasing filtration `W i` on its
part of each degree `i`: the sum of `(-1)^(i+k) t^k dim Gr^W_k V i`, the graded piece in index
`k` being `W i k / W i (k-1)`.  For `V i = H^i_c(X)` and Deligne's weight filtration of a
complex variety `X` it is the weight polynomial of `X`.

See more: ors-hilbert-scheme-plane p.3
Convention: stated for any graded space with a filtration on each degree; weights are indices `0, 1, 2, …`, as those of compactly supported cohomology are; the source's domain is finitely many finite-dimensional degrees, outside which an infinite dimension or an infinite sum counts as zero. -/
noncomputable def weightPolynomial (W : ∀ i, IncreasingFiltration K (V i)) :
    LaurentPolynomial ℤ :=
  ∑ᶠ p : ℕ × ℕ,
    ((((p.1 + p.2 : ℕ) : ℤ).negOnePow : ℤ) * (Module.finrank K ((W p.1).gr p.2) : ℤ)) •
      LaurentPolynomial.T (p.2 : ℤ)

end IncreasingFiltration
