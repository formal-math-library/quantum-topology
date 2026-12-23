/-
The frames of a bordism made from the frames of its ends.
-/
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.SliceFrame
import Canon.Lemmas.Manifold.FramePush

/-!
# End frames

A frame of an end of a bordism of surfaces gives a frame of the bordism: the unit vector of the
collar first, inward at the incoming end and outward at the outgoing one, then the vectors of the
frame carried by the collar.

## Main definitions

* `Canon.Bordism.orientationB W`: the orientation of the bordism, on the tangent spaces.
* `Canon.Bordism.inFrame W`, `Canon.Bordism.outFrame W`: the maps of frames.
-/

open scoped Manifold ContDiff
open Module Set Function

noncomputable section

namespace BordismB

/-- The unit vector of the half line, as a basis at its end. -/
def halfLineBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
    (TangentSpace (𝓡∂ 1) (0 : EuclideanHalfSpace 1)) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)

theorem orientation_halfLineBasis : halfLineBasis.orientation = halfLine.toFun 0 :=
  rfl

/-- The unit vector pointing out of the half line, as a basis at its end. -/
def negHalfLineBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
    (TangentSpace (𝓡∂ 1) (0 : EuclideanHalfSpace 1)) :=
  halfLineBasis.unitsSMul (update 1 ⟨0, by simp⟩ (-1))

theorem orientation_negHalfLineBasis : negHalfLineBasis.orientation = (-halfLine).toFun 0 :=
  Basis.orientation_neg_single _ _

end BordismB

namespace Canon.Bordism

open BordismB (halfLine)

variable {S T : BordismB.ClosedOrientedManifold 2}

/-- The orientation of a bordism, on its tangent spaces. -/
abbrev orientationB {X Y : ClosedOrientedManifold 2} (W : Bordism X Y) :
    Manifold.Orientation (collarModel 2) W.carrier :=
  Manifold.Orientation.ofOther W.orientation

theorem isLocalDiffeomorph_comp_swap {X : BordismB.ClosedOrientedManifold 2} {W : Type}
    [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    {c : X.carrier × EuclideanHalfSpace 1 → W}
    (hc : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) ∞ (c ∘ Prod.swap) := fun p =>
  ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 2) (EuclideanHalfSpace 1) X.carrier ∞).isLocalDiffeomorph
    p).comp _ _ (hc _)

/-- The incoming collar, the half line first, preserves the orientation. -/
theorem preserves_inCollar_swap (W : Bordism S.toOther T.toOther) :
    (halfLine.prod S.orientation).Preserves W.orientationB (W.inCollar ∘ Prod.swap) := by
  refine BordismB.preserves_swap_comp S W.isLocalDiffeomorph_inCollar ?_
  rw [← Manifold.Orientation.preserves_toOther_iff, BordismB.toOther_prod_halfLine]
  exact W.isOrientationPreserving_inCollar

/-- The outgoing collar, the half line first and reversed, preserves the orientation. -/
theorem preserves_outCollar_swap (W : Bordism S.toOther T.toOther) :
    ((-halfLine).prod T.orientation).Preserves W.orientationB (W.outCollar ∘ Prod.swap) := by
  rw [Manifold.Orientation.neg_prod, Manifold.Orientation.neg_preserves_iff]
  refine BordismB.preserves_swap_comp T W.isLocalDiffeomorph_outCollar ?_
  rw [← Manifold.Orientation.preserves_toOther_iff, BordismB.toOther_prod_halfLine]
  exact W.isOrientationReversing_outCollar

theorem finrank_collar_eq :
    finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
  simp

/-- The frame of a bordism made from a frame of the incoming end: the inward unit vector of the
collar first. -/
def inFrame (W : Bordism S.toOther T.toOther) :
    C(Manifold.OrientedFrameBundle S.orientation, Manifold.OrientedFrameBundle W.orientationB) :=
  (Manifold.OrientedFrameBundle.pushMap W.preserves_inCollar_swap
      ((isLocalDiffeomorph_comp_swap W.isLocalDiffeomorph_inCollar).contMDiff.of_le (by simp))
      finrank_collar_eq).comp
    (Manifold.OrientedFrameBundle.slice S.orientation 0 BordismB.halfLineBasis
      BordismB.orientation_halfLineBasis)

/-- The frame of a bordism made from a frame of the outgoing end: the outward unit vector of the
collar first. -/
def outFrame (W : Bordism S.toOther T.toOther) :
    C(Manifold.OrientedFrameBundle T.orientation, Manifold.OrientedFrameBundle W.orientationB) :=
  (Manifold.OrientedFrameBundle.pushMap W.preserves_outCollar_swap
      ((isLocalDiffeomorph_comp_swap W.isLocalDiffeomorph_outCollar).contMDiff.of_le (by simp))
      finrank_collar_eq).comp
    (Manifold.OrientedFrameBundle.slice T.orientation 0 BordismB.negHalfLineBasis
      BordismB.orientation_negHalfLineBasis)

@[simp]
theorem proj_inFrame (W : Bordism S.toOther T.toOther)
    (p : Manifold.OrientedFrameBundle S.orientation) :
    Manifold.OrientedFrameBundle.proj (W.inFrame p) = W.inCollar (p.1.1, 0) :=
  rfl

@[simp]
theorem proj_outFrame (W : Bordism S.toOther T.toOther)
    (p : Manifold.OrientedFrameBundle T.orientation) :
    Manifold.OrientedFrameBundle.proj (W.outFrame p) = W.outCollar (p.1.1, 0) :=
  rfl

end Canon.Bordism

end
