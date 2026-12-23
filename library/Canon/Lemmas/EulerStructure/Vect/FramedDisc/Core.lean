/-
Linear maps of positive determinant are joined to the identity.
-/
import Canon.Lemmas.Matrix.DetPosConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Paths of linear maps

## Main results

* `EulerVect.exists_path_of_det_pos`: linear maps of `ℝ × ℂ` of positive determinant are joined to
  the identity by bijective maps.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

namespace EulerVect

/-- Linear maps of `ℝ × ℂ` of positive determinant are joined to the identity by bijective
maps. -/
theorem exists_path_of_det_pos (L : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) (hL : 0 < LinearMap.det L.toLinearMap) :
    ∃ γ : ℝ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ, Continuous γ ∧ γ 0 = ContinuousLinearMap.id ℝ (ℝ × ℂ) ∧
      γ 1 = L ∧ ∀ t, Injective (γ t) := by
  classical
  let b := Module.finBasis ℝ (ℝ × ℂ)
  have hA : LinearMap.toMatrix b b L.toLinearMap ∈ Matrix.DetPos _ := by
    show (0 : ℝ) < Matrix.det (LinearMap.toMatrix b b L.toLinearMap)
    rw [LinearMap.det_toMatrix]
    exact hL
  have hj := (Matrix.joinedIn_detPos_one hA).symm
  let Φ : Matrix _ _ ℝ →ₗ[ℝ] (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (Matrix.toLin b b).toLinearMap
  refine ⟨fun t => Φ (hj.somePath.extend t),
    Φ.continuous_of_finiteDimensional.comp hj.somePath.continuous_extend, ?_, ?_, fun t => ?_⟩
  · show Φ _ = _
    rw [Path.extend_zero]
    refine ContinuousLinearMap.ext fun x => ?_
    simp [Φ]
  · show Φ _ = _
    rw [Path.extend_one]
    refine ContinuousLinearMap.ext fun x => ?_
    simp [Φ]
  · have hmem : 0 < (hj.somePath.extend t).det := hj.somePath_mem _
    have hdet : LinearMap.det (Matrix.toLin b b (hj.somePath.extend t)) ≠ 0 := by
      rw [LinearMap.det_toLin]
      exact hmem.ne'
    exact (LinearMap.equivOfDetNeZero _ hdet).injective

end EulerVect
