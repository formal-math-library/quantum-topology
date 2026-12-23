import Canon.Algebra.Polynomial.LaurentDegree

noncomputable section

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [Semiring R]

open Classical in
/-- The degree `deg f` of a Laurent polynomial `f = ∑_{i=r}^{s} a_i t^i` with `a_r ≠ 0` and
`a_s ≠ 0`: the span `s − r` of its exponents, a natural number. For `f = 0` the value is `⊥`,
the source's `−∞`.

Off `0` the value is defined as the span `exponentSpan f`, coerced to `WithBot ℕ`.
Departures from the source: any semiring `R` is allowed, where the source has a commutative
Noetherian unique factorization domain (statements using the degree carry the source's ring);
decidability of `f = 0` is classical.
Other notions with similar names, all different: Mathlib's `LaurentPolynomial.degree` (the largest
exponent, valued in `WithBot ℤ`: `5`, not `0`, at `T 5`); `absDegree` (the largest absolute
exponent: `2`, not `4`, at `T 2 + T (-2)`); `exponentSpan` (the same number off `0`: `0`, not
`⊥`, at `0`).
Not claimed: any law of the degree (additivity, unit invariance).
See more: friedl-vidussi-twisted-alexander-fibered, §2.3, unnumbered definition (pdf p. 11).
Catalogue: qt-def-span-degree-of-a-laurent-polynomial. -/
def spanDegree (f : R[T;T⁻¹]) : WithBot ℕ :=
  if f = 0 then ⊥ else (exponentSpan f : WithBot ℕ)

end LaurentPolynomial
