/-
Gluings of decorated cobordisms become composites in the other part of the library.
-/
import Canon.Bridge.Proofs.BHMV.Maslov
import Canon.Bridge.Proofs.CGP.State.Cobordism.ToOtherReading
import Canon.Bridge.Proofs.CGP.State.Gluing.Carried
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.SeamGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Transport

/-!
# Composites

A gluing of decorated cobordisms is, in the other part of the library, a composite of the images.  The images
of the two graphs make up one graph on the glued manifold, the identity carries the image of the
glued graph onto it, and the image of the gluing moved to that graph is glued from the images of
the pieces.

## Main results

* `CGP.DecoratedCobordism.IsGluing.isComposite_toOther`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup UnrolledSl2 Set

noncomputable section

namespace CGP.DecoratedCobordism

private abbrev A2 := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- A map of the complements over `f` gives one of the complements of the images over any map
over `f`. -/
def complMap {S T S' T' : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism S' T') {K : Set M.toBordismB.toOther.carrier}
    (hK : K = M.toBordismB.toOtherDiffeomorph '' M.graph.support)
    {L : Set N.toBordismB.toOther.carrier}
    (hL : L = N.toBordismB.toOtherDiffeomorph '' N.graph.support)
    (j : C(↥(M.graph.support)ᶜ, ↥(N.graph.support)ᶜ)) : C(↥Kᶜ, ↥Lᶜ) :=
  ⟨fun v => ⟨N.toBordismB.toOtherDiffeomorph (j (M.imageCompl hK v)).1, fun h => by
      obtain ⟨x, hx, e⟩ := hL.subset h
      exact (j (M.imageCompl hK v)).2 (N.toBordismB.toOtherDiffeomorph.injective e ▸ hx)⟩,
    (N.toBordismB.toOtherDiffeomorph.continuous.comp (continuous_subtype_val.comp
      (j.continuous.comp (M.imageCompl hK).continuous))).subtype_mk _⟩

variable {S S' S'' : DecoratedSurface r} {M₁ : DecoratedCobordism S S'}
  {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''}

/-- **Gluings become composites.** -/
theorem IsGluing.isComposite_toOther (hX : M₁.IsGluing M₂ X) :
    M₁.toOther.IsComposite M₂.toOther X.toOther := by
  obtain ⟨j₁, j₂, hg, hsupp, hpts, hsq, ⟨c, hc₁, hc₂, hcX⟩, β, hβ, hw⟩ := hX
  have P := hg.otherPieces
  set i₁ := BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁
  set i₂ := BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := hg.exists_otherSeam
  have hd₁ : ∀ x, Function.Injective
      (Canon.differential (Canon.collarModel 2) (Canon.collarModel 2) i₁ x) := fun x =>
    (Canon.PreservesOrientation.bijective (P.orientation_left x)).injective
  have hd₂ : ∀ x, Function.Injective
      (Canon.differential (Canon.collarModel 2) (Canon.collarModel 2) i₂ x) := fun x =>
    (Canon.PreservesOrientation.bijective (P.orientation_right x)).injective
  obtain ⟨G, hGi, hGc, hGs, hGm⟩ := Canon.DecoratedCobordism.exists_seamGraph
    M₁.toOther M₂.toOther M₁.graph.isOtherGraph_toOther.endsAlongLines_out
    M₂.graph.isOtherGraph_toOther.endsAlongLines_in P.smooth_left P.injective_left hd₁
    P.smooth_right P.injective_right hd₂ P.meet hσ hσ₁ hσ₂
  have hGG : GluedGraphs M₁ M₂ X j₁ j₂ M₁.toOther.graph M₂.toOther.graph X.toOther.graph G :=
    { gluing := hg
      support := hsupp
      points := hpts
      squares := hsq
      follows₁ := M₁.isFollowedBy_toOther
      follows₂ := M₂.isFollowedBy_toOther
      follows := X.isFollowedBy_toOther
      marked₁ := ⟨_, M₁.toOther.isMarkedEnd⟩
      marked₂ := ⟨_, M₂.toOther.isMarkedEnd⟩
      marked := ⟨_, X.toOther.isMarkedEnd⟩
      markedGlued := hGm
      image₁ := M₁.image_graph_toOther
      image₂ := M₂.image_graph_toOther
      image := X.image_graph_toOther
      imageGlued := hGi
      coupons := hGc
      strands := hGs }
  have hcar := hGG.isCarriedBy
  let φ := Diffeomorph.refl (Canon.collarModel 2) X.toBordismB.toOther.carrier ∞
  have ho : Canon.IsOrientationPreserving X.toOther.bordism.orientation
      X.toBordismB.toOther.orientation φ := Canon.isOrientationPreserving_id _
  let N := X.toOther.transport (B := X.toBordismB.toOther) (φ := φ) ho (fun _ => rfl)
    (fun _ => rfl) hcar
  refine ⟨M₁.toOther, M₂.toOther, N, Canon.DecoratedCobordism.isDiffeomorphic_refl _,
    Canon.DecoratedCobordism.isDiffeomorphic_refl _,
    Canon.DecoratedCobordism.isDiffeomorphic_transport _ _ _ _ _, ?_,
    i₁, i₂, ⟨P.smooth_left, P.injective_left, hd₁, P.orientation_left⟩,
    ⟨P.smooth_right, P.injective_right, hd₂, P.orientation_right⟩, P.cover, P.meet, P.middle,
    P.inFace, P.outFace, hGi, hGc, hGs, ?_⟩
  · show X.weight = M₁.weight + M₂.weight - _
    rw [hw, S'.surface.maslovIndex_other hβ, BordismB.map_pushLagrangian_other,
      BordismB.map_pullLagrangian_other]
  -- the class
  have hL : G.image = X.toBordismB.toOtherDiffeomorph '' X.graph.support :=
    hGG.image_eq.symm.trans X.image_graph_toOther
  obtain ⟨f₁, hf₁m, hf₁v, -⟩ :=
    (relativeCohomology.isPullbackOn_iff_equivOther j₁ _ _).1 hc₁
  obtain ⟨f₂, hf₂m, hf₂v, -⟩ :=
    (relativeCohomology.isPullbackOn_iff_equivOther j₂ _ _).1 hc₂
  let ι : C(↥G.imageᶜ, ↥(X.graph.support)ᶜ) := X.imageCompl hL
  have hι : MapsTo ι
      (Subtype.val ⁻¹' (N.basePoints ∪
        i₁ '' (M₁.toOther.bordism.outFace '' range S'.toOther.basePoint)))
      (X.graph.basePoints ∪
        Subtype.val ⁻¹' ((j₁ ∘ M₁.toBordismB.outEnd) '' range S'.base)) := by
    rintro v (hv | ⟨_, ⟨y, hy, rfl⟩, e⟩)
    · exact Or.inl (X.mapsTo_imageCompl hL hv)
    · refine Or.inr ⟨y, hy, ?_⟩
      show _ = X.toBordismB.toOtherDiffeomorph.symm v.1
      rw [← e, M₁.toOther_outFace]
      exact ((congrArg _ (otherLeft_apply _)).trans
        (X.toBordismB.toOtherDiffeomorph.symm_apply_apply _)).symm
  refine ⟨-Canon.RelativeCohomologyOne.map ι hι (relativeCohomology.equivOther (A := A2) _ c),
    ⟨complMap M₁ X M₁.image_graph_toOther hL f₁, ?_, fun v => ?_, ?_⟩,
    ⟨complMap M₂ X M₂.image_graph_toOther hL f₂, ?_, fun v => ?_, ?_⟩, ?_⟩
  rotate_left 1
  · show X.toBordismB.toOtherDiffeomorph (f₁ _).1 = i₁ v.1
    rw [hf₁v]
    exact (otherLeft_apply _).symm.trans
      (congrArg i₁ (M₁.toBordismB.toOtherDiffeomorph.apply_symm_apply _))
  · refine relativeCohomology.map_neg_equivOther_of_isPullbackOn hc₁
      (M₁.imageCompl M₁.image_graph_toOther) (M₁.mapsTo_imageCompl M₁.image_graph_toOther) ι hι
      _ _ fun v => ?_
    exact (X.toBordismB.toOtherDiffeomorph.symm_apply_apply _).trans (hf₁v _)
  rotate_left 1
  · show X.toBordismB.toOtherDiffeomorph (f₂ _).1 = i₂ v.1
    rw [hf₂v]
    exact (otherRight_apply _).symm.trans
      (congrArg i₂ (M₂.toBordismB.toOtherDiffeomorph.apply_symm_apply _))
  · refine relativeCohomology.map_neg_equivOther_of_isPullbackOn hc₂
      (M₂.imageCompl M₂.image_graph_toOther) (M₂.mapsTo_imageCompl M₂.image_graph_toOther) ι hι
      _ _ fun v => ?_
    exact (X.toBordismB.toOtherDiffeomorph.symm_apply_apply _).trans (hf₂v _)
  rotate_left 1
  · intro v hv
    rcases hv with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    · refine Or.inl (Or.inl ⟨x, hx, ?_⟩)
      show _ = X.toBordismB.toOtherDiffeomorph (f₁ _).1
      rw [hf₁v]
      refine (P.inFace x).symm.trans ((congrArg i₁ e).trans ?_)
      exact (congrArg i₁ (M₁.toBordismB.toOtherDiffeomorph.apply_symm_apply _)).symm.trans
        (otherLeft_apply _)
    · refine Or.inr ⟨_, ⟨x, hx, e⟩, ?_⟩
      show _ = X.toBordismB.toOtherDiffeomorph (f₁ _).1
      rw [hf₁v]
      exact (congrArg i₁ (M₁.toBordismB.toOtherDiffeomorph.apply_symm_apply _)).symm.trans
        (otherLeft_apply _)
  · intro v hv
    rcases hv with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    · refine Or.inr ⟨M₁.toOther.bordism.outFace x, ⟨x, hx, rfl⟩, ?_⟩
      show _ = X.toBordismB.toOtherDiffeomorph (f₂ _).1
      rw [hf₂v]
      refine (P.middle x).trans ((congrArg i₂ e).trans ?_)
      exact (congrArg i₂ (M₂.toBordismB.toOtherDiffeomorph.apply_symm_apply _)).symm.trans
        (otherRight_apply _)
    · refine Or.inl (Or.inr ⟨x, hx, ?_⟩)
      show _ = X.toBordismB.toOtherDiffeomorph (f₂ _).1
      rw [hf₂v]
      refine (P.outFace x).symm.trans ((congrArg i₂ e).trans ?_)
      exact (congrArg i₂ (M₂.toBordismB.toOtherDiffeomorph.apply_symm_apply _)).symm.trans
        (otherRight_apply _)
  · let g₀ : C(N.Complement, X.toOther.Complement) :=
      ⟨fun v => ⟨v.1, fun h => v.2 (hGG.image_eq.le h)⟩, continuous_subtype_val.subtype_mk _⟩
    have hg₀ : MapsTo g₀ (Subtype.val ⁻¹' N.basePoints)
        (Subtype.val ⁻¹' X.toOther.basePoints) := fun v hv => hv
    rw [X.toOther.omega_transport ho (fun _ => rfl) (fun _ => rfl) hcar g₀ hg₀ fun _ => rfl]
    show _ = Canon.RelativeCohomologyOne.map g₀ hg₀
      (-Canon.RelativeCohomologyOne.map (X.imageCompl X.image_graph_toOther)
        (X.mapsTo_imageCompl X.image_graph_toOther)
        (relativeCohomology.equivOther (A := A2) _ X.cohomologyClass))
    have hneg : ∀ y, Canon.RelativeCohomologyOne.map g₀ hg₀ (-y) =
        -Canon.RelativeCohomologyOne.map g₀ hg₀ y := fun y =>
      map_neg (Canon.RelativeCohomologyOne.map (A := A2) g₀ hg₀) y
    refine Eq.trans ?_ ((hneg _).trans
      (congrArg Neg.neg (Canon.RelativeCohomologyOne.map_map _ _ _ _ _))).symm
    exact relativeCohomology.map_neg_equivOther_of_isPullbackOn hcX
      ((X.imageCompl X.image_graph_toOther).comp g₀)
      ((X.mapsTo_imageCompl X.image_graph_toOther).comp hg₀) ι hι _ _ fun _ => rfl

end CGP.DecoratedCobordism

end
