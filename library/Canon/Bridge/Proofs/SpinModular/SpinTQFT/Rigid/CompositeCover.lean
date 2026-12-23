/-
Composites of bordisms of surfaces as seam covers.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.SpinTQFT.Rigid.Gluing
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.GluingInclusions

/-!
# Composites of bordisms of surfaces as seam covers

The composite of two bordisms of surfaces in the collar model is covered by its two halves, which
meet in the seam of the tube `G.seam`.

## Main results

* `Canon.Bordism.exists_isSeamCover`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable {X Y Z : ClosedOrientedManifold 2} (W : Bordism X Y) (W' : Bordism Y Z)

/-- **A composite of bordisms of surfaces is a seam cover** by its two halves. -/
theorem exists_isSeamCover :
    ∃ oT : _root_.Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Y.carrier),
      _root_.Manifold.IsSeamCover
        (_root_.Manifold.Orientation.ofOther (W.comp W').orientation :
          _root_.Manifold.Orientation (collarModel 2) (W.gluing W').Space)
        (_root_.Manifold.Orientation.ofOther W.orientation)
        (_root_.Manifold.Orientation.ofOther W'.orientation) oT
        (W.gluing W').inl (W.gluing W').inr (fun p => (W.gluing W').seam p.swap) := by
  set G := W.gluing W'
  let β : ℝ × Y.carrier → G.Space := fun p => G.seam p.swap
  have hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) 1 β := by
    intro p
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1
        (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ Y.carrier 1) p :=
      (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ Y.carrier 1).isLocalDiffeomorph p
    obtain ⟨Φ, hp, he⟩ := G.isLocalDiffeomorph_seam p.swap
    exact IsLocalDiffeomorphAt.comp (collarModel 2) G.Space h1 (g := G.seam)
      ⟨⟨Φ.toPartialEquiv, Φ.open_source, Φ.open_target, Φ.contMDiffOn_toFun.of_le (by simp),
        Φ.contMDiffOn_invFun.of_le (by simp)⟩, hp, he⟩
  have hinj : Injective β := G.seam_injective.comp Prod.swap_injective
  obtain ⟨oT, hoT, -⟩ := _root_.Manifold.Orientation.existsUnique_preserves
    (_root_.Manifold.Orientation.ofOther (W.comp W').orientation :
      _root_.Manifold.Orientation (collarModel 2) G.Space) hd.contMDiff
    fun p => ((hd p).mfderivToContinuousLinearEquiv one_ne_zero).bijective
  refine ⟨oT, ⟨?_, ?_, (W.contMDiff_gluing_inl W').of_le (by simp),
    (W.contMDiff_gluing_inr W').of_le (by simp),
    G.continuous_inl.isClosedEmbedding G.inl_injective,
    G.continuous_inr.isClosedEmbedding G.inr_injective, ?_, ?_,
    IsOpenEmbedding.of_continuous_injective_isOpenMap hd.contMDiff.continuous hinj hd.isOpenMap,
    hd, hoT, fun t y ht => ⟨_, (G.seam_of_nonpos (p := (y, t)) ht).symm⟩,
    fun t y ht => ⟨_, (G.seam_of_nonneg (p := (y, t)) ht).symm⟩⟩⟩
  · exact (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (W.isOrientationPreserving_gluing_inl W')
  · exact (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (W.isOrientationPreserving_gluing_inr W')
  · refine eq_univ_of_forall fun p => ?_
    exact (G.exists_inl_or_inr p).imp id id
  · refine Subset.antisymm ?_ (range_subset_iff.2 fun y =>
      ⟨⟨_, (G.seam_of_nonpos (p := (y, 0)) le_rfl).symm⟩,
        ⟨_, (G.seam_of_nonneg (p := (y, 0)) le_rfl).symm⟩⟩)
    rintro _ ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨y, rfl, -⟩ := G.inl_eq_inr_iff.1 hb.symm
    refine ⟨y, ?_⟩
    show G.seam (y, 0) = _
    rw [G.seam_of_nonpos le_rfl, neg_zero, Canon.Manifold.halfLineMk_of_nonpos le_rfl]

end Canon.Bordism

end
