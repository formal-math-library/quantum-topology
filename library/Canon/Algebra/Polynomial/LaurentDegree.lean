import Mathlib.Algebra.Polynomial.Laurent

noncomputable section

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [Semiring R]

/-- The degree `deg P = min {n ∈ ℕ | P = Σ_{i=-n}^{n} c_i A^i}`: the largest `|i|` with `c_i ≠ 0`.
See more: marche-santharoubane-asymptotics, p. 12, unnumbered (start of §2.2).
Catalogue: qt-def-degree-of-a-laurent-polynomial. -/
def absDegree (P : R[T;T⁻¹]) : ℕ := P.coeff.support.sup Int.natAbs

/-- The span `max {d | c_d ≠ 0} - min {d | c_d ≠ 0}` of the exponents.
For `P ≠ 0` it is the top exponent minus the bottom one. At `P = 0` (outside the printed formula,
whose `max` and `min` need a nonzero coefficient) the value is `0`, ours: it collides with the
span `0` of a monomial `T n`, so statements about the span, such as additivity under products,
need nonzero arguments.
See more: detcherry-kalfagianni-yang-tv-volume, p. 21, unnumbered (recalled definition).
See more: ohtsuki-problems-invariants, §1.2, unnumbered, definition before Problem 1.13.
Catalogue: qt-def-span-of-a-laurent-polynomial. -/
def exponentSpan (P : R[T;T⁻¹]) : ℕ :=
  P.coeff.support.sup fun i => P.coeff.support.sup fun j => (i - j).toNat

end LaurentPolynomial
