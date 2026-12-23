import Mathlib.Algebra.Polynomial.Laurent


namespace LaurentPolynomial

variable {R : Type*} [Semiring R]

noncomputable def lowestDegree (f : R[T;T⁻¹]) : WithTop ℤ :=
  f.coeff.support.min

end LaurentPolynomial
