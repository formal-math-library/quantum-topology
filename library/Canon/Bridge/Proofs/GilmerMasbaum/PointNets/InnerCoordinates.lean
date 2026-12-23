/-
Coordinates of the inner piece with positive Jacobian in space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPair.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend

/-!
# Coordinates of the inner piece

Space sees the orientation of the inner piece: a map of space into it whose composite with the
inclusion has positive Jacobian preserves the orientations.

## Main results

* `GilmerMasbaum.preservesOrientationAt_of_det_innerMap`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion openUnitInterval IsBoundaryCollar standardHandlebodyOrientation)

variable {g : ℕ} {S : BordismB.ExtendedSurface}
  {c : S.surface.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation S.surface.toOther.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)
  {p₀ : standardHandlebodyUnion [g]} {w : ℝ}

/-- **Positive Jacobian in space gives positive coordinates** of the inner piece. -/
theorem preservesOrientationAt_of_det_innerMap
    {f : EuclideanSpace ℝ (Fin 3) → (innerPiece hc p₀ w).toBordismB.carrier}
    {q : EuclideanSpace ℝ (Fin 3)} (hf : ContMDiffAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ f q)
    (hd : 0 < LinearMap.det (fderiv ℝ (innerMap hc w ∘ f) q).toLinearMap) :
    Canon.PreservesOrientationAt (Canon.standardOrientation 3)
      (innerPiece hc p₀ w).toBordismB.toOther.orientation
      ((innerPiece hc p₀ w).toBordismB.toOtherDiffeomorph ∘ f) q := by
  let W := Canon.StandardPair.handlebodies (S := S.surface.toOther) (p₀ := p₀)
    (isBoundaryCollar_depthCollar hc w)
  let D := BordismB.ofOtherDiffeomorph (S := S.surface)
    (T := BordismB.ExtendedSurface.empty.surface) W
  have hv := Canon.StandardPair.isOrientationPreserving_val_nearMap (S := S.toOther) (p₀ := p₀)
    (isBoundaryCollar_depthCollar hc w)
  have hf₀ : ContMDiffAt (𝓡 3) (Canon.collarModel 2) ∞ (D.symm ∘ f) q :=
    (D.symm.contMDiff _).comp q hf
  have h₀ : Canon.PreservesOrientationAt (Canon.standardOrientation 3) W.orientation
      (D.symm ∘ f) q :=
    Canon.PreservesOrientationAt.of_comp_left (hv _)
      (Canon.GraphSplitting.preservesOrientationAt_iff_det_pos.2 hd)
      ((contMDiff_subtype_val.comp (Canon.StandardPair.contMDiff_nearMap (S := S.toOther)
        (isBoundaryCollar_depthCollar hc w))).mdifferentiableAt (n := ∞) (by simp))
      (hf₀.mdifferentiableAt (by simp))
  have h := Canon.PreservesOrientationAt.comp (g := BordismB.roundTrip (S := S.surface)
    (T := BordismB.ExtendedSurface.empty.surface) W)
    (BordismB.isOrientationPreserving_roundTrip (S := S.surface)
      (T := BordismB.ExtendedSurface.empty.surface) W _) h₀
    ((BordismB.roundTrip (S := S.surface) (T := BordismB.ExtendedSurface.empty.surface)
      W).mdifferentiable (by simp) _) (hf₀.mdifferentiableAt (by simp))
  refine Canon.PreservesOrientationAt.congr h (Filter.Eventually.of_forall fun v => ?_)
  exact congrArg (innerPiece hc p₀ w).toBordismB.toOtherDiffeomorph (D.apply_symm_apply _).symm

end GilmerMasbaum

end
