import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Order.Bounds.Defs

namespace LaurentPolynomial

open scoped LaurentPolynomial

/-- The Friedl–Vidussi notion of a monic Laurent polynomial: the coefficient of `f` at its highest
exponent is invertible in the coefficient ring. The highest exponent is the largest `d` for which
`T d` occurs in `f` with non-zero coefficient. We write `IsTopMonic` to keep this apart from
Mathlib's `Monic`, which requires the leading coefficient to equal `1`; for integer coefficients
the present notion also allows `-1`.

See more: standard textbooks
See more: friedl-vidussi-twisted-alexander-fibered p.11
Convention: `R` is any commutative semiring (the source: a commutative Noetherian unique factorization domain); `0` has no top coefficient and is not monic, so nothing is over the zero ring. -/
def IsTopMonic {R : Type*} [CommSemiring R] (f : R[T;T⁻¹]) : Prop :=
  ∃ d : ℤ,
    IsGreatest {k : ℤ | f.coeff k ≠ 0} d ∧ IsUnit (f.coeff d)

end LaurentPolynomial
