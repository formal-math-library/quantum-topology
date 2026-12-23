/-
Properties of the metric of the Poincaré ball at each point.
-/
import Canon.Geometry.Hyperbolic.Model
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# The metric of the Poincaré ball at a point

At every point of the ball and in every dimension the metric is a symmetric, positive definite
form that is conformal to the Euclidean one: its orthogonality and its angles are the Euclidean
ones, and its length is the same in all directions.

* `RefAgreement.Mostow.riemannianMetric_comm`, `RefAgreement.Mostow.riemannianMetric_self_pos`:
  symmetry and positive definiteness.
* `RefAgreement.Mostow.riemannianMetric_self`: the squared length of a vector.
* `RefAgreement.Mostow.riemannianMetric_self_eq_of_norm_eq`,
  `RefAgreement.Mostow.riemannianMetric_eq_zero_iff`,
  `RefAgreement.Mostow.riemannianMetric_cos_angle`: conformality.
-/

open PoincareBall
open scoped RealInnerProductSpace

noncomputable section

namespace RefAgreement.Mostow

variable {n : ℕ} (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  (v w : EuclideanSpace ℝ (Fin n))

/-- The conformal factor of the metric at a point is positive. -/
private theorem riemannianMetric_factor_pos :
    0 < (2 / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) ^ 2 := by
  have h := mem_ball_zero_iff.1 x.2
  have : 0 < 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))]
  positivity

/-- The metric at a point is a multiple of the Euclidean inner product. -/
private theorem riemannianMetric_apply :
    riemannianMetric n x v w =
      (2 / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) ^ 2 * ⟪v, w⟫ := by
  simp only [riemannianMetric, smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply]

/-- The metric at each point is symmetric. -/
theorem riemannianMetric_comm : riemannianMetric n x v w = riemannianMetric n x w v := by
  rw [riemannianMetric_apply, riemannianMetric_apply, real_inner_comm]

/-- The squared length of a vector at a point. -/
theorem riemannianMetric_self :
    riemannianMetric n x v v = (2 * ‖v‖ / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) ^ 2 := by
  rw [riemannianMetric_apply, real_inner_self_eq_norm_sq]
  ring

variable {v w}

/-- The metric at each point is positive definite. -/
theorem riemannianMetric_self_pos (hv : v ≠ 0) : 0 < riemannianMetric n x v v := by
  rw [riemannianMetric_apply]
  exact mul_pos (riemannianMetric_factor_pos x) (real_inner_self_pos.2 hv)

/-- Vectors of one Euclidean length have one length at each point, whatever their direction. -/
theorem riemannianMetric_self_eq_of_norm_eq (h : ‖v‖ = ‖w‖) :
    riemannianMetric n x v v = riemannianMetric n x w w := by
  rw [riemannianMetric_self, riemannianMetric_self, h]

/-- Orthogonality at each point is Euclidean orthogonality. -/
theorem riemannianMetric_eq_zero_iff : riemannianMetric n x v w = 0 ↔ ⟪v, w⟫ = 0 := by
  rw [riemannianMetric_apply, mul_eq_zero]
  exact or_iff_right (riemannianMetric_factor_pos x).ne'

/-- The angle of two vectors at each point is their Euclidean angle. -/
theorem riemannianMetric_cos_angle (v w : EuclideanSpace ℝ (Fin n)) :
    riemannianMetric n x v w / √(riemannianMetric n x v v * riemannianMetric n x w w) =
      Real.cos (InnerProductGeometry.angle v w) := by
  have hf := riemannianMetric_factor_pos x
  rw [InnerProductGeometry.cos_angle, riemannianMetric_apply, riemannianMetric_apply,
    riemannianMetric_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    show ∀ a b : ℝ, (2 / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) ^ 2 * a ^ 2 *
        ((2 / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) ^ 2 * b ^ 2) =
      ((2 / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) ^ 2 * (a * b)) ^ 2 from
      fun a b => by ring,
    Real.sqrt_sq (mul_nonneg hf.le (mul_nonneg (norm_nonneg v) (norm_nonneg w))),
    mul_div_mul_left _ _ hf.ne']

end RefAgreement.Mostow

end
