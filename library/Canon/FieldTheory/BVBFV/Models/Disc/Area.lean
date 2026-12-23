/-
The area form of the closed disc has integral one.
-/
import Canon.FieldTheory.BVBFV.Models.Disc.Kernel
import Canon.Lemmas.Manifold.AngularForm.SphereArea
import Canon.Lemmas.Manifold.Integral.BoundaryStokes
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The area form of the closed disc

* `BVBFV.ClosedDisc.integral_area`: the normalised area form has the integral one.
-/

open MeasureTheory
open scoped Manifold ContDiff ComplexConjugate Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.ClosedDisc

open Manifold

/-- The determinant of two vectors of the plane, in complex coordinates. -/
theorem det_eq_im_conj_mul (u : Fin (1 + 1) → EuclideanSpace ℝ (Fin (1 + 1))) :
    (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis.det u =
      (conj (toComplex (u 0)) * toComplex (u 1)).im := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, toComplex_apply]
  ring

/-- The value of the rotation form on the circle. -/
theorem turn_sphereInclusion (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
    (η : Fin 1 → TangentSpace (𝓡 1) v) :
    pullback (𝓡 1) (𝓡∂ (1 + 1)) (ClosedBall.sphereInclusion 1) turn v η =
      (2 * π)⁻¹ * (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis.det
        (Fin.cons (v : EuclideanSpace ℝ (Fin (1 + 1))) fun i => mvfderiv (𝓡 1)
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 →
            EuclideanSpace ℝ (Fin (1 + 1))) v (η i)) := by
  rw [det_eq_im_conj_mul, pullback_apply, turn_apply, mvfderiv_point,
    ClosedBall.mvfderiv_val_mfderiv_sphereInclusion]
  rfl

/-- The rotation form has the integral one over the circle. -/
theorem integral_turn : Manifold.integral (𝓡 1) (sphereOrientation 1)
    (pullback (𝓡 1) (𝓡∂ (1 + 1)) (ClosedBall.sphereInclusion 1) turn) = 1 := by
  have h := AngularForm.integral_sphere_det (n := 1)
    (b := (2 * π) • pullback (𝓡 1) (𝓡∂ (1 + 1)) (ClosedBall.sphereInclusion 1) turn) fun v η => by
      show (2 * π) * pullback (𝓡 1) (𝓡∂ (1 + 1)) (ClosedBall.sphereInclusion 1) turn v η = _
      rw [turn_sphereInclusion, mul_inv_cancel_left₀ (by positivity)]
  have hv : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) = π := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp)]
    simp [Real.pi_nonneg]
  rw [integral_smul_top _ finrank_euclideanSpace_fin.symm, smul_eq_mul, hv] at h
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  refine mul_left_cancel₀ hπ (h.trans ?_)
  norm_num

/-- **The disc has area one** for the normalised area form. -/
theorem integral_area :
    Manifold.integral (𝓡∂ (1 + 1)) (ClosedBall.orientation (1 + 1)) area = 1 := by
  rw [area, (ClosedBall.isBoundary_sphereInclusion 1).integral_extDeriv_eq
    (ClosedBall.contMDiff_sphereInclusion 1) isSmoothForm_turn, integral_turn]

end BVBFV.ClosedDisc
