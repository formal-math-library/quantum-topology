/-
The half space model of the unit ball of a Euclidean space.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# The half space model of the ball

* `ComplementaryLemmas.StringLink.halfSpace`: the inversion that exchanges the unit ball with a half space.
* `ComplementaryLemmas.StringLink.inner_halfSpace_pos_iff`,
  `ComplementaryLemmas.StringLink.inner_halfSpace_eq_zero_iff`: the open ball corresponds to the open half
  space and the sphere to its boundary.
-/

open ContDiff Topology Function EuclideanGeometry

noncomputable section

namespace ComplementaryLemmas.StringLink

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e x : E}

/-- The inversion with the centre `-e` that exchanges the unit ball with the half space of the
points `y` with `0 ≤ ⟪e, y⟫`, for a unit vector `e`. -/
def halfSpace (e : E) (x : E) : E := inversion (-e) (√2) x

/-- The map is an involution. -/
theorem halfSpace_halfSpace (e x : E) : halfSpace e (halfSpace e x) = x :=
  inversion_inversion _ (by positivity) x

/-- The origin corresponds to `e`. -/
theorem halfSpace_zero (he : ‖e‖ = 1) : halfSpace e 0 = e := by
  rw [halfSpace, inversion, vsub_eq_sub, vadd_eq_add, zero_sub, neg_neg, dist_zero_left, norm_neg,
    he, div_one, Real.sq_sqrt zero_le_two, two_smul, add_neg_cancel_right]

/-- The point `e` corresponds to the origin. -/
theorem halfSpace_self (he : ‖e‖ = 1) : halfSpace e e = 0 := by
  have h := halfSpace_halfSpace e 0
  rwa [halfSpace_zero he] at h

/-- Only the centre is mapped to the centre. -/
theorem halfSpace_eq_neg_iff : halfSpace e x = -e ↔ x = -e :=
  inversion_eq_center (by positivity)

/-- The map is smooth outside the centre. -/
theorem contDiffAt_halfSpace (hx : x ≠ -e) : ContDiffAt ℝ ∞ (halfSpace e) x :=
  ContDiffAt.inversion contDiffAt_const contDiffAt_const contDiffAt_id hx

/-- The derivatives of the map are invertible. -/
theorem bijective_fderiv_halfSpace (hx : x ≠ -e) : Bijective (fderiv ℝ (halfSpace e) x) := by
  have h1 : fderiv ℝ (halfSpace e) x = _ := (hasFDerivAt_inversion (R := √2) hx).fderiv
  rw [h1]
  have h2 : (√2 / dist x (-e)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (by positivity) (dist_ne_zero.2 hx))
  exact (MulAction.bijective₀ h2).comp ((ℝ ∙ (x - -e))ᗮ.reflection).bijective

/-- The unit ball corresponds to the half space. -/
theorem inner_halfSpace (he : ‖e‖ = 1) (hx : x ≠ -e) :
    inner ℝ e (halfSpace e x) = (1 - ‖x‖ ^ 2) / ‖x + e‖ ^ 2 := by
  have h1 : ‖x + e‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hx (eq_neg_of_add_eq_zero_left h)
  have h2 : ‖x + e‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ e x + 1 := by
    rw [norm_add_sq_real, he, real_inner_comm]
    ring
  rw [halfSpace, inversion, vsub_eq_sub, vadd_eq_add, sub_neg_eq_add, dist_eq_norm, sub_neg_eq_add,
    inner_add_right, inner_smul_right, inner_add_right, inner_neg_right,
    real_inner_self_eq_norm_sq, he, div_pow, Real.sq_sqrt zero_le_two]
  rw [eq_div_iff (pow_ne_zero 2 h1)]
  field_simp
  rw [h2]
  ring

/-- A point of the closed ball lies in the closed half space. -/
theorem inner_halfSpace_nonneg (he : ‖e‖ = 1) (hx : x ≠ -e) (h : ‖x‖ ≤ 1) :
    0 ≤ inner ℝ e (halfSpace e x) := by
  rw [inner_halfSpace he hx]
  exact div_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg x) h)) (by positivity)

/-- The open ball corresponds to the open half space. -/
theorem inner_halfSpace_pos_iff (he : ‖e‖ = 1) (hx : x ≠ -e) :
    0 < inner ℝ e (halfSpace e x) ↔ ‖x‖ < 1 := by
  have h1 : 0 < ‖x + e‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 fun h => hx (eq_neg_of_add_eq_zero_left h)) 2
  rw [inner_halfSpace he hx, div_pos_iff_of_pos_right h1, sub_pos, sq_lt_one_iff₀ (norm_nonneg x)]

/-- The sphere corresponds to the boundary of the half space. -/
theorem inner_halfSpace_eq_zero_iff (he : ‖e‖ = 1) (hx : x ≠ -e) :
    inner ℝ e (halfSpace e x) = 0 ↔ ‖x‖ = 1 := by
  have h1 : ‖x + e‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 fun h => hx (eq_neg_of_add_eq_zero_left h))
  rw [inner_halfSpace he hx, div_eq_zero_iff, or_iff_left h1, sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero]

end ComplementaryLemmas.StringLink
