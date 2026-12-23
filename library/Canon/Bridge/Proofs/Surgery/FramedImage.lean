import Canon.Bridge.Proofs.SpinModular.Link.Apart

/-!
# The points and the bands of a framed link carried along

An ambient isotopy carries the points of a framed link along, and it carries the bands of two links
that lie apart as those of the one and those of the other.

## Main results

* `Canon.SpatialFramedLink.image_toFramedLink_stage`
* `Canon.SpatialFramedLink.band_toFramedLink_stage_join`
-/

open Set
open scoped Manifold

namespace Canon.SpatialFramedLink

/-- The points of a framed link carried along by an ambient isotopy. -/
theorem image_toFramedLink_stage (F : SpatialFramedLink) (Φ : AmbientIsotopy) :
    (F.stage Φ 1).toFramedLink.image = Φ.toFun 1 '' F.toLink.image := by
  simp only [FramedLink.image, FramedLink.support, Link.image, image_iUnion, ← range_comp]
  rfl

/-- Two framed links carried along together have the bands of the carried links. -/
theorem band_toFramedLink_stage_join {F G : SpatialFramedLink} (h : F.IsApart G)
    (Φ : AmbientIsotopy) (i : Fin (F.join G h).numComponents) :
    ((F.join G h).stage Φ 1).toFramedLink.band i =
      Sum.elim (F.stage Φ 1).toFramedLink.band (G.stage Φ 1).toFramedLink.band
        (finSumFinEquiv.symm i) := by
  have key : ∀ s, ((F.join G h).stage Φ 1).toFramedLink.band i s =
      (⟨Φ.toFun 1 ((F.join G h).curve i s),
        fderiv ℝ (Φ.toFun 1) ((F.join G h).curve i s) ((F.join G h).framing i s)⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := fun s => rfl
  funext s
  rw [key]
  induction i using Fin.addCases with
  | left i =>
    erw [finSumFinEquiv_symm_apply_castAdd]
    rw [join_curve_left, join_framing_left]
    rfl
  | right j =>
    erw [finSumFinEquiv_symm_apply_natAdd]
    rw [join_curve_right, join_framing_right]
    rfl

end Canon.SpatialFramedLink
