/-
The sum of the coefficients of an element of a monoid algebra.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# The sum of the coefficients in a monoid algebra

The sum of the coefficients of an element of `k[G]` is its image under the algebra homomorphism
`k[G] → k` that sends every element of `G` to `1`; so it is additive, multiplicative and linear.
-/

namespace MonoidAlgebra

variable {k G : Type*} [CommSemiring k] [Monoid G]

/-- The sum of the coefficients is the value of the algebra homomorphism `k[G] → k` that sends
every element of `G` to `1`. -/
theorem sum_coeff_eq_lift (x : MonoidAlgebra k G) :
    (x.coeff.sum fun _ c => c) = MonoidAlgebra.lift k k G 1 x := by
  rw [MonoidAlgebra.lift_apply]
  exact Finsupp.sum_congr fun w _ => by simp

/-- The sum of the coefficients of a product is the product of the sums. -/
theorem sum_coeff_mul (a b : MonoidAlgebra k G) :
    ((a * b).coeff.sum fun _ c => c) = (a.coeff.sum fun _ c => c) * (b.coeff.sum fun _ c => c) := by
  rw [sum_coeff_eq_lift, sum_coeff_eq_lift, sum_coeff_eq_lift, map_mul]

/-- The sum of the coefficients is additive. -/
theorem sum_coeff_add (a b : MonoidAlgebra k G) :
    ((a + b).coeff.sum fun _ c => c) = (a.coeff.sum fun _ c => c) + (b.coeff.sum fun _ c => c) := by
  rw [sum_coeff_eq_lift, sum_coeff_eq_lift, sum_coeff_eq_lift, map_add]

/-- The sum of the coefficients of a scalar multiple. -/
theorem sum_coeff_smul (r : k) (a : MonoidAlgebra k G) :
    ((r • a).coeff.sum fun _ c => c) = r * (a.coeff.sum fun _ c => c) := by
  rw [sum_coeff_eq_lift, sum_coeff_eq_lift, map_smul, smul_eq_mul]

/-- The sum of the coefficients of an element of `G` is `1`. -/
theorem sum_coeff_of (g : G) : ((MonoidAlgebra.of k G g).coeff.sum fun _ c => c) = 1 := by
  rw [sum_coeff_eq_lift, MonoidAlgebra.lift_of, MonoidHom.one_apply]

/-- The sum of the coefficients of `1` is `1`. -/
theorem sum_coeff_one : ((1 : MonoidAlgebra k G).coeff.sum fun _ c => c) = 1 := by
  rw [sum_coeff_eq_lift, map_one]

/-- The sum of the coefficients of `0` is `0`. -/
theorem sum_coeff_zero : ((0 : MonoidAlgebra k G).coeff.sum fun _ c => c) = 0 := by
  rw [sum_coeff_eq_lift, map_zero]

end MonoidAlgebra
