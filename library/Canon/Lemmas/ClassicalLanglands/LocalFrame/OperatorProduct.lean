import Canon.Lemmas.ClassicalLanglands.LocalFrame.Operators

/-!
# Normal forms times a variable

Multiplying a normal form of a differential operator by a variable composes the operator with the
derivation of that coordinate on the right.

## Main results

* `DerivedGeometry.CoordinateSystem.operator_mul_X`
-/

noncomputable section

open MvPolynomial

namespace DerivedGeometry.CoordinateSystem

variable {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]

/-- Multiplying a normal form by a variable composes it with the derivation on the right. -/
theorem operator_mul_X (d : CoordinateSystem k B ι) (p : MvPolynomial ι B) (i : ι) :
    d.operator (p * MvPolynomial.X i) = d.operator p * (d.deriv i : B →ₗ[k] B) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m b =>
    rw [MvPolynomial.X, monomial_mul, mul_one, operator_monomial, operator_monomial,
      derivMonomial_add, derivMonomial_single]
    exact (smul_mul_assoc b _ _).symm
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]

end DerivedGeometry.CoordinateSystem

end
