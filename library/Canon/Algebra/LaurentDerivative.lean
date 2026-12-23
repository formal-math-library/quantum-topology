import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# The formal derivative of a Laurent polynomial

Mathlib has the derivative of polynomials (`Polynomial.derivative`) but none for Laurent
polynomials. This file defines it, as a linear map, by the same rule on monomials, which now
have arbitrary integer exponents.

## Main definitions

* `LaurentPolynomial.derivative`: the formal derivative `d/dT` on `R[T;T⁻¹]`.

The first lemmas (monomials, Leibniz rule, agreement with `Polynomial.derivative`, behaviour under
`T ↦ T⁻¹`, values at `T = 1`) are in `Canon.Lemmas.LaurentPolynomial.Derivative`.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [Ring R]

/-- The formal derivative `d/dT` of Laurent polynomials over a ring `R`, as an `R`-linear map:
the monomial `a T^n` goes to `(n a) T^(n - 1)` for every integer exponent `n`, negative ones
included, so that `T⁻¹` goes to `-T⁻²` and constants go to `0`.

See more: standard textbooks -/
noncomputable def derivative : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  (Finsupp.lsum ℕ fun n : ℤ => n • AddMonoidAlgebra.lsingle (R := R) (n - 1)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

end LaurentPolynomial
