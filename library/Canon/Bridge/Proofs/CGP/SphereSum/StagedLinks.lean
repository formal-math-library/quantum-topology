import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands

/-!
# Framed links in space carried by a motion

## Main results

* `Canon.SpatialFramedLink.image_stage_one`: the points of a carried link.
* `Canon.SpatialFramedLink.band_join_stage_one`: the bands of two links carried together.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.SpatialFramedLink

/-- The points of a link carried by a motion. -/
lemma image_stage_one (L : SpatialFramedLink) (Φ : AmbientIsotopy) :
    (L.stage Φ 1).toFramedLink.image = Φ.toFun 1 '' L.toLink.image := by
  simp only [HandleCalculus.image_toFramedLink, Link.image, image_iUnion, ← range_comp]
  rfl

/-- The bands of two links carried together are those of the carried links. -/
lemma band_join_stage_one {L M : SpatialFramedLink} (h : L.IsApart M) (Φ : AmbientIsotopy)
    (i : Fin (L.join M h).numComponents) : ((L.join M h).stage Φ 1).toFramedLink.band i =
      Sum.elim (L.stage Φ 1).toFramedLink.band (M.stage Φ 1).toFramedLink.band
        (finSumFinEquiv.symm i) := by
  have key : ∀ {c c' w w' : ℝ → EuclideanSpace ℝ (Fin 3)}, c = c' → w = w' →
      (fun s => (⟨Φ.toFun 1 (c s), fderiv ℝ (Φ.toFun 1) (c s) (w s)⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) =
      fun s => ⟨Φ.toFun 1 (c' s), fderiv ℝ (Φ.toFun 1) (c' s) (w' s)⟩ := by
    rintro _ _ _ _ rfl rfl
    rfl
  have all : ∀ x, ((L.join M h).stage Φ 1).toFramedLink.band (finSumFinEquiv x) =
      Sum.elim (L.stage Φ 1).toFramedLink.band (M.stage Φ 1).toFramedLink.band x := by
    rintro (i | i)
    exacts [key (join_curve_left h i) (join_framing_left h i),
      key (join_curve_right h i) (join_framing_right h i)]
  exact (congrArg _ (finSumFinEquiv.apply_symm_apply i).symm).trans (all (finSumFinEquiv.symm i))

end Canon.SpatialFramedLink

end
