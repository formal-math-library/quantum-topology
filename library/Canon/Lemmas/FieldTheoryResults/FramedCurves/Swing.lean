/-
The rotation that takes one unit vector to another.
-/
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Swinging one unit vector to another

Two unit vectors that are not opposite span a plane, in which a rotation takes the first to the
second.  It fixes the orthogonal vectors and depends continuously on the two vectors.

## Main definitions

* `FieldTheoryResults.FramedCurves.swing x y`: this rotation.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

/-- The rotation in the plane of the unit vectors `x` and `y` that takes `x` to `y`. -/
def swing (x y : E) : E →ₗ[ℝ] E :=
  LinearMap.id - (innerₛₗ ℝ (x + y)).smulRight ((1 + ⟪x, y⟫)⁻¹ • (x + y)) +
    (innerₛₗ ℝ x).smulRight ((2 : ℝ) • y)

theorem swing_apply (v : E) : swing x y v =
    v - ⟪x + y, v⟫ • (1 + ⟪x, y⟫)⁻¹ • (x + y) + ⟪x, v⟫ • (2 : ℝ) • y := rfl

/-- A rotation keeps inner products. -/
theorem inner_swing (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 1 + ⟪x, y⟫ ≠ 0) (v w : E) :
    ⟪swing x y v, swing x y w⟫ = ⟪v, w⟫ := by
  have hx' : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hy' : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  simp only [swing_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hx', hy', real_inner_comm x y, real_inner_comm x v,
    real_inner_comm y v]
  field_simp
  ring

theorem swing_left (hx : ‖x‖ = 1) (h : 1 + ⟪x, y⟫ ≠ 0) : swing x y x = y := by
  have hx' : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [swing_apply, inner_add_left, hx', real_inner_comm, smul_smul, mul_inv_cancel₀ h]
  module

theorem swing_self (hx : ‖x‖ = 1) (v : E) : swing x x v = v := by
  have hx' : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [swing_apply, inner_add_left, hx']
  module

/-- The rotation depends continuously on the two vectors. -/
theorem continuous_swing {X : Type*} [TopologicalSpace X] {f g v : X → E} (hf : Continuous f)
    (hg : Continuous g) (hv : Continuous v) (h : ∀ z, 1 + ⟪f z, g z⟫ ≠ 0) :
    Continuous fun z => swing (f z) (g z) (v z) := by
  simp only [swing_apply]
  have h1 : Continuous fun z => (1 + ⟪f z, g z⟫)⁻¹ := (continuous_const.add (hf.inner hg)).inv₀ h
  fun_prop

end FieldTheoryResults.FramedCurves
