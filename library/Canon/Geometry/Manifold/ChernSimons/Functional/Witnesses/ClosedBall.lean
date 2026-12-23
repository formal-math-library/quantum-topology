/-
The integral over the closed ball of a constant form.
-/
import Canon.Lemmas.Manifold.AngularForm.SphereArea
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.BoundaryStokes
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Manifold.Models.ClosedBallBoundary

/-!
# The volume of the closed ball

A constant form of top degree on `ℝⁿ⁺¹` has over the closed unit ball the integral of its value on
the standard basis times the volume of the ball.

## Main results

* `Manifold.ClosedBall.integral_pullback_const`: this value.
-/

open MeasureTheory Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.ClosedBall

variable {n : ℕ} (c : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ)

/-- A form of top degree is a multiple of the determinant. -/
theorem apply_eq_mul_det (v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    c v = c (fun i => EuclideanSpace.single i 1) *
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det v := by
  have h := c.toAlternatingMap.eq_smul_basis_det (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  refine (DFunLike.congr_fun h v).trans (congrArg (· * _) (congrArg c (funext fun i => ?_)))
  simp

/-- **The integral of a constant form over the closed ball.** -/
theorem integral_pullback_const [NeZero n] :
    integral (𝓡∂ (n + 1)) (orientation (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) val fun _ => c) =
      c (fun i => EuclideanSpace.single i 1) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let β : (x : EuclideanSpace ℝ (Fin (n + 1))) → TangentSpace (𝓡 (n + 1)) x [⋀^Fin n]→L[ℝ] ℝ :=
    c.curryLeft
  let C : (x : EuclideanSpace ℝ (Fin (n + 1))) →
    TangentSpace (𝓡 (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ := fun _ => c
  have hβ : IsSmoothForm (𝓡 (n + 1)) β := (isSmoothForm_self_iff β).2 c.curryLeft.contDiff
  have hd : extDeriv (𝓡 (n + 1)) β = ((n : ℝ) + 1) • C := by
    refine (extDeriv_self β).trans (funext fun x => ?_)
    rw [_root_.extDeriv, ContinuousLinearMap.fderiv,
      ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    rfl
  have hval : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞
    (val : ClosedBall (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) := contMDiff_val
  have h1 := (isBoundary_sphereInclusion n).integral_extDeriv_eq (contMDiff_sphereInclusion n)
    (hβ.pullback hval)
  rw [extDeriv_pullback hβ hval, hd, pullback_smul, integral_smul_top _ (by simp)] at h1
  let b := pullback (𝓡 n) (𝓡∂ (n + 1)) (sphereInclusion n)
    (pullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) val β)
  have hb : ∀ v (η : Fin n → TangentSpace (𝓡 n) v), b v η =
      c (fun i => EuclideanSpace.single i 1) * (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons (v : EuclideanSpace ℝ (Fin (n + 1))) fun i => mvfderiv (𝓡 n)
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) v (η i)) := fun v η => by
    refine Eq.trans ?_ (apply_eq_mul_det c _)
    refine (pullback_apply _ _ _ _).trans ((pullback_apply _ _ _ _).trans ?_)
    exact congrArg c (funext fun j => Fin.cases rfl
      (fun i => mvfderiv_val_mfderiv_sphereInclusion n v (η i)) j)
  by_cases hr : c (fun i => EuclideanSpace.single i 1) = 0
  · have hc : C = 0 := funext fun x => ContinuousAlternatingMap.ext fun v =>
      (apply_eq_mul_det c v).trans (by rw [hr, zero_mul]; rfl)
    show integral (𝓡∂ (n + 1)) (orientation (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) val C) = _
    rw [hr, zero_mul, hc, pullback_zero]
    have h0 := integral_smul_top (orientation (n + 1)) (k := n + 1) (by simp) 0
      (0 : (x : ClosedBall (n + 1)) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    rwa [zero_smul, zero_smul] at h0
  have h2 := AngularForm.integral_sphere_det (n := n)
    (b := (c fun i => EuclideanSpace.single i 1)⁻¹ • b) fun v η => by
      show (c fun i => EuclideanSpace.single i 1)⁻¹ * b v η = _
      rw [hb, inv_mul_cancel_left₀ hr]
  rw [integral_smul_top _ (by simp), ← h1, smul_eq_mul, smul_eq_mul] at h2
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  show integral (𝓡∂ (n + 1)) (orientation (n + 1)) (pullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) val C) = _
  field_simp at h2
  linear_combination h2

end Manifold.ClosedBall
