import Canon.Analysis.Complex.CircleGroup
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tests for `Complex.circleGroup`
-/

namespace Complex.circleGroup

open Complex

/-- The product in the circle group is the product of complex numbers. -/
theorem mul_val (a b : Complex.unitCircleSet) :
    (Complex.circleGroup.mul a b).1 = a.1 * b.1 :=
  rfl

/-- The unit of the circle group is the complex number `1`. -/
theorem one_val : (Complex.circleGroup.one).1 = 1 :=
  rfl

/-- The inverse of an element of the circle group is its complex conjugate. -/
theorem inv_val_eq_conj :
    ∀ a : Complex.unitCircleSet, (Complex.circleGroup.inv a).1 = (starRingEnd ℂ) a.1 := by
  intro a
  have h : (Complex.circleGroup.inv a).1 = a.1⁻¹ := rfl
  rw [h, Complex.inv_def, Complex.normSq_eq_norm_sq, a.2]
  simp

/-- The imaginary unit lies on the circle, and its square in the circle group is `-1`. -/
theorem I_mul_I_val :
    (Complex.circleGroup.mul ⟨I, norm_I⟩ ⟨I, norm_I⟩).1 = -1 :=
  Complex.I_mul_I

/-- The inverse of the imaginary unit in the circle group is `-i`. -/
theorem inv_I_val : (Complex.circleGroup.inv ⟨I, norm_I⟩).1 = -I :=
  Complex.inv_I

/-- Each `exp (i t)`, `t` real, lies on the circle, and `t ↦ exp (i t)` turns sums into
products in the circle group. -/
theorem exp_add (s t : ℝ) :
    (Complex.circleGroup.mul ⟨exp (s * I), norm_exp_ofReal_mul_I s⟩
      ⟨exp (t * I), norm_exp_ofReal_mul_I t⟩).1 = exp ((s + t : ℝ) * I) := by
  rw [mul_val, ← Complex.exp_add, ofReal_add, add_mul]

/-- The circle group is commutative. -/
theorem mul_comm_val (a b : Complex.unitCircleSet) :
    Complex.circleGroup.mul a b = Complex.circleGroup.mul b a :=
  Subtype.ext (mul_comm a.1 b.1)

/-- The elements of the circle group whose square is the unit are `1` and `-1`. -/
theorem mul_self_eq_one_iff_val (a : Complex.unitCircleSet) :
    Complex.circleGroup.mul a a = Complex.circleGroup.one ↔ a.1 = 1 ∨ a.1 = -1 := by
  rw [Subtype.ext_iff, mul_val, one_val]
  exact _root_.mul_self_eq_one_iff

/-- Every element of the circle group has absolute value `1`, and so does every power of it:
the real number `2` is not the underlying number of any power of any element. -/
theorem pow_val_ne_two (a : Complex.unitCircleSet) (n : ℕ) :
    (Complex.circleGroup.npow n a).1 ≠ 2 := by
  intro h
  have h1 := (Complex.circleGroup.npow n a).2
  rw [h] at h1
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  have h3 : ‖(2 : ℂ)‖ = 1 := h1
  rw [h2] at h3
  norm_num at h3

/-- The circle group is Mathlib's `Circle`: the identity on underlying complex numbers is an
isomorphism of groups. -/
noncomputable def equivCircle :
    @MulEquiv Complex.unitCircleSet Circle Complex.circleGroup.toMul _ :=
  letI := Complex.circleGroup
  { toFun := fun a => ⟨a.1, mem_sphere_zero_iff_norm.mpr a.2⟩
    invFun := fun c => ⟨c.1, mem_sphere_zero_iff_norm.mp c.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }

/-- The isomorphism with Mathlib's `Circle` does not change the underlying complex number. -/
theorem equivCircle_val (a : Complex.unitCircleSet) : (equivCircle a : ℂ) = a.1 :=
  rfl

end Complex.circleGroup
