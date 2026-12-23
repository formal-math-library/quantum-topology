/-
An immersion of space in the 3-sphere over the half-space that is not injective.
-/
import Canon.Lemmas.CGP.SphereUnknot
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A winding map of space to the 3-sphere

The chart `CGP.SphereUnknot.chart` after the map `(x, y, z) ↦ (x, exp y cos z, exp y sin z)` of
space.

## Main definitions and results

* `CGP.SphereUnknot.windingMap`: the map.
* `CGP.SphereUnknot.contMDiff_windingMap`, `CGP.SphereUnknot.preserves_windingMap`: it is smooth and
  preserves orientation.
* `CGP.SphereUnknot.not_injective_windingMap`: it is not injective.
-/

open scoped Manifold ContDiff
open RibbonGraphB

noncomputable section

namespace CGP.SphereUnknot

/-- The map `(x, y, z) ↦ (x, exp y cos z, exp y sin z)` of space. -/
def windingSpace (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, Real.exp p.2.1 * Real.cos p.2.2, Real.exp p.2.1 * Real.sin p.2.2)

theorem contDiff_windingSpace : ContDiff ℝ ∞ windingSpace := by
  unfold windingSpace
  fun_prop

theorem preserves_windingSpace :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) windingSpace := fun p => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  let a := Real.exp p.2.1 * Real.cos p.2.2
  let b := Real.exp p.2.1 * Real.sin p.2.2
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (b • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : HasFDerivAt (fun q : ℝ × ℝ => (Real.exp q.1 * Real.cos q.2, Real.exp q.1 * Real.sin q.2))
      L p.2 := by
    have h1 := (Real.hasDerivAt_exp p.2.1).comp_hasFDerivAt p.2 (hasFDerivAt_fst (𝕜 := ℝ))
    have h2 := (Real.hasDerivAt_cos p.2.2).comp_hasFDerivAt p.2 (hasFDerivAt_snd (𝕜 := ℝ))
    have h3 := (Real.hasDerivAt_sin p.2.2).comp_hasFDerivAt p.2 (hasFDerivAt_snd (𝕜 := ℝ))
    refine ((h1.mul h2).prodMk (h1.mul h3)).congr_fderiv ?_
    ext <;> simp [L, a, b, mul_comm]
  have hd : HasFDerivAt windingSpace ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (L ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    HasFDerivAt.prodMk (hasFDerivAt_fst (p := p)) (hL.comp p (hasFDerivAt_snd (p := p)))
  rw [hd.fderiv]
  have h := LinearMap.det_prodMap (R := ℝ) (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
  have hM : (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = Matrix.toLin (Module.Basis.finTwoProd ℝ)
      (Module.Basis.finTwoProd ℝ) !![a, -b; b, a] := by
    rw [Matrix.toLin_finTwoProd]
    ext <;> simp [L]
  have hdet : LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = Real.exp p.2.1 ^ 2 := by
    rw [hM, LinearMap.det_toLin, Matrix.det_fin_two_of]
    linear_combination Real.exp p.2.1 ^ 2 * Real.cos_sq_add_sin_sq p.2.2
  rw [LinearMap.det_id, one_mul, hdet] at h
  exact lt_of_lt_of_eq (by positivity) h.symm

/-- The chart of the 3-sphere after the winding map of space. -/
def windingMap (p : ℝ × ℝ × ℝ) : Carrier :=
  chart (windingSpace p)

theorem contMDiff_windingMap : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ windingMap :=
  contMDiff_chart.comp contDiff_windingSpace.contMDiff

theorem preserves_windingMap :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation (2 + 1)))
      windingMap := fun p =>
  (preserves_chart _).comp (preserves_windingSpace p) (contMDiff_chart.mdifferentiableAt (by simp))
    (contDiff_windingSpace.contMDiff.mdifferentiableAt (by simp))

theorem not_injective_windingMap : ¬ Function.Injective windingMap := fun h => by
  have h0 := h (a₁ := (0, 0, 0)) (a₂ := (0, 0, 2 * Real.pi)) (by simp [windingMap, windingSpace])
  simp [Real.pi_ne_zero] at h0

end CGP.SphereUnknot
