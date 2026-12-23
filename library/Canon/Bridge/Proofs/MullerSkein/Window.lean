/-
Oriented coordinate balls of a thickened marked surface over its planar windows.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PlaneWindow
import Canon.Skein.Algebra

/-!
# Balls over planar windows

A planar window of a marked surface of the other part of the library is an orientation preserving embedding
of the plane in the interior, away from the marked points.  Scaled in the plane by `k > 0` and
completed by an increasing affine change of the height it is an oriented coordinate ball of the
thickened surface: the ball in which a crossing of a diagram is the standard crossing of
vertical ribbons.

## Main definitions and results

* `Canon.MarkedSurface.windowBall φ k h₀ δ`: the map `p ↦ (φ (k p₀, k p₁), h₀ + δ p₂)`;
* `Canon.MarkedSurface.IsPlanarWindow.preserves`: a window preserves orientation;
* `Canon.MarkedSurface.IsPlanarWindow.isOrientedBall_windowBall`: the ball.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- The window `φ` scaled by `k` in the plane, thickened, with the height `p₂` carried to
`h₀ + δ p₂`. -/
def windowBall (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (k h₀ δ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : S.carrier × ℝ :=
  (φ (k • !₂[p 0, p 1]), h₀ + δ * p 2)

/-- A window preserves orientation. -/
theorem IsPlanarWindow.preserves (hφ : IsPlanarWindow S φ) :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.ofOther S.orientation)
      φ := by
  rw [← Manifold.Orientation.ofOther_toOther (Manifold.Orientation.euclidean 2),
    Manifold.Orientation.toOther_euclidean, Manifold.Orientation.preserves_ofOther_iff]
  exact fun z =>
    (isPositiveFrame_iff_preservesOrientationAt (hφ.injective_mfderiv z)).1 (hφ.2.2 z).2.2

/-- A window scaled in the plane, thickened and moved along the line is an oriented coordinate
ball of the thickened surface. -/
theorem IsPlanarWindow.isOrientedBall_windowBall (hφ : IsPlanarWindow S φ) {k δ : ℝ} (hk : 0 < k)
    (hδ : 0 < δ) (h₀ : ℝ) :
    Skein.IsOrientedBall (Skein.thickenedOrientation (Manifold.Orientation.ofOther S.orientation))
      (windowBall φ k h₀ δ) := by
  have hs : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => k • q := contDiff_id.const_smul k
  have hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ fun q => φ (k • q) := hφ.1.comp hs.contMDiff
  have ho : (Manifold.Orientation.euclidean 2).Preserves
      (Manifold.Orientation.ofOther S.orientation) fun q => φ (k • q) := by
    intro q
    have hdet : 0 < (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => k • x) q).det := by
      have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => k • x)
          (k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) q :=
        (hasFDerivAt_id q).const_smul k
      rw [hd.fderiv, ContinuousLinearMap.det]
      simp [LinearMap.det_smul]
      positivity
    exact Manifold.Orientation.PreservesAt.comp (f := fun x => k • x) (g := φ) (x := q)
      (hφ.preserves (k • q)) (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hdet)
      ((hφ.1 _).mdifferentiableAt (by simp)) (hs.contMDiff.mdifferentiableAt (by simp))
  obtain ⟨hc, hp, hi⟩ := Skein.isOrientedBall_surfaceChart hψ ho
    fun q _ q' _ e => smul_right_injective _ hk.ne' (hφ.2.1 e)
  have hl : ContDiff ℝ ∞ fun t : ℝ => h₀ + δ * t := contDiff_const.add
      (contDiff_const.mul contDiff_id)
  have hL := Skein.thickenedOrientation_preserves_prodMap_id
    (Manifold.Orientation.ofOther S.orientation) (hl.differentiable (by simp)) fun t => by
      have hd : HasDerivAt (fun t : ℝ => h₀ + δ * t) δ t := by
        simpa using ((hasDerivAt_id t).const_mul δ).const_add h₀
      rw [hd.deriv]
      exact hδ
  have hLs : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : S.carrier → S.carrier) fun t : ℝ => h₀ + δ * t) :=
    contMDiff_id.prodMap hl.contMDiff
  refine ⟨hLs.comp hc, fun p => ?_, fun p hp' q hq' e => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hL _) (hp p)
      ((hLs _).mdifferentiableAt (by simp)) ((hc p).mdifferentiableAt (by simp))
  · exact hi hp' hq' (Prod.ext (Prod.ext_iff.1 e).1
      (mul_left_cancel₀ hδ.ne' (add_left_cancel (Prod.ext_iff.1 e).2)))

end Canon.MarkedSurface
