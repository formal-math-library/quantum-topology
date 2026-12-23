/-
The tori of the exterior of a graph knot, in the complement of the knot.
-/
import Canon.Bridge.Proofs.JSJ.Convert
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Orientation
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Filling
import Canon.Bridge.Proofs.Surface.Saturation
import Canon.Lemmas.Knot.ExteriorDouble
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.SeifertBoundary
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.ToriTree
import Canon.FurtherTheorems.GraphKnot
import Canon.FurtherTheorems.GraphKnot.Proofs.TorusCut

/-!
# The tori of a graph knot in its complement

The exterior of a graph knot is a manifold with boundary that tori cut into Seifert fibred pieces.
The complement of the knot is the interior of the exterior, so tori cut it into Seifert fibred
pieces as well.

## Main results

* `FurtherTheorems.GraphKnot.nonempty_seifertFibration_interior`: the interior points of a Seifert
  fibred piece.
* `FurtherTheorems.GraphKnot.exists_isTorusCut_of_isGraphKnot`
-/

noncomputable section

open Set Topology Metric Function
open Canon Manifold3
open scoped Manifold

namespace FurtherTheorems.GraphKnot

section

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]

/-- An open embedding onto the interior carries the components of the complement of a closed set
to the interior points of the components. -/
theorem image_connectedComponentIn_interior (hX : TopManifold.IsTopologicalManifold 3 X)
    {ψ : N → X} (hψ : IsOpenEmbedding ψ) (hr : range ψ = (TopManifold.boundary 3 X)ᶜ) {A : Set X}
    (hA : IsClosed A) {x : N} (hx : ψ x ∉ A) :
    ψ '' connectedComponentIn (ψ ⁻¹' A)ᶜ x =
      connectedComponentIn Aᶜ (ψ x) \ TopManifold.boundary 3 X := by
  have := hX.locallyPathConnectedSpace
  have hP : IsPreconnected (connectedComponentIn Aᶜ (ψ x) \ TopManifold.boundary 3 X) := by
    convert KneserMilnor.isPreconnected_inter_manifoldInterior hX
      (hA.isOpen_compl.connectedComponentIn (x := ψ x)) isPreconnected_connectedComponentIn using 1
    ext y
    exact and_congr_right fun _ => KneserMilnor.mem_manifoldInterior_iff.symm
  refine Subset.antisymm (subset_sdiff.2 ⟨?_, ?_⟩) fun y hy => ?_
  · refine (isPreconnected_connectedComponentIn.image ψ hψ.continuous.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem ψ (mem_connectedComponentIn hx)) ?_
    exact image_subset_iff.2 (connectedComponentIn_subset _ _)
  · exact disjoint_left.2 fun y ⟨z, _, hz⟩ hy => hr.subset ⟨z, hz⟩ hy
  · obtain ⟨z, rfl⟩ := hr.superset hy.2
    refine mem_image_of_mem ψ ((hP.preimage_of_isOpenMap hψ.injective hψ.isOpenMap
      fun w hw => hr.superset hw.2).subset_connectedComponentIn
        (⟨mem_connectedComponentIn hx, hr.subset (mem_range_self x)⟩) ?_ hy)
    exact fun w hw => connectedComponentIn_subset Aᶜ _ hw.1

/-- The interior points of a Seifert fibred piece are Seifert fibred. -/
theorem nonempty_seifertFibration_interior (hX : TopManifold.IsTopologicalManifold 3 X)
    {ψ : N → X} (hψ : IsOpenEmbedding ψ) (hr : range ψ = (TopManifold.boundary 3 X)ᶜ) {A : Set X}
    (hA : IsClosed A) {x : N} (hx : ψ x ∉ A)
    (S : SeifertFibration ↥(connectedComponentIn Aᶜ (ψ x))) :
    Nonempty (SeifertFibration ↥(connectedComponentIn (ψ ⁻¹' A)ᶜ x)) := by
  have := hX.locallyPathConnectedSpace
  have hb := TopManifold.boundary_subtype_of_isOpen (n := 3)
    (hA.isOpen_compl.connectedComponentIn (x := ψ x))
  have hcl : IsClosed (TopManifold.boundary 3 ↥(connectedComponentIn Aᶜ (ψ x))) := by
    rw [hb, ← compl_compl (TopManifold.boundary 3 X), ← hr]
    exact hψ.isOpen_range.isClosed_compl.preimage continuous_subtype_val
  let e : ↥(TopManifold.boundary 3 ↥(connectedComponentIn Aᶜ (ψ x)))ᶜ ≃ₜ
      ↥(connectedComponentIn (ψ ⁻¹' A)ᶜ x) :=
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr (by
      rw [image_connectedComponentIn_interior hX hψ hr hA hx, hb, ← preimage_compl,
        Subtype.image_preimage_coe]
      rfl))).trans (hψ.isEmbedding.homeomorphImage _).symm
  exact ⟨(S.restrictCompl _ hcl fun a ha b hab =>
    S.mem_boundary_of_rel ha (S.fibres.symm hab)).map e⟩

end

/-- The complement of a knot, as the interior of the exterior. -/
theorem exists_isOpenEmbedding_exterior {K : Knot.Link (𝓡 3) SphereThree 1} (T : Knot.Tube K) :
    ∃ ψ : ↥K.carrierᶜ → ↥T.exterior, IsOpenEmbedding ψ ∧
      range ψ = (TopManifold.boundary 3 ↥T.exterior)ᶜ := by
  obtain ⟨h⟩ : Nonempty (↥K.carrierᶜ ≃ₜ ↥(interior T.exterior)) :=
    T.nonempty_complement_homeomorph_interior_exterior
  have hr : range (inclusion (interior_subset (s := T.exterior))) =
      (TopManifold.boundary 3 ↥T.exterior)ᶜ := by
    rw [range_inclusion, T.interior_exterior, ← T.range_interior_exterior]
    ext y
    exact ⟨fun ⟨z, hz⟩ => Subtype.ext hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  refine ⟨inclusion interior_subset ∘ h, ⟨(IsEmbedding.inclusion _).comp h.isEmbedding, ?_⟩, ?_⟩
  · rw [h.surjective.range_comp, range_inclusion]
    exact isOpen_interior.preimage continuous_subtype_val
  · rw [h.surjective.range_comp, hr]

/-- **The tori of a graph knot.**  Tori cut the complement of a graph knot into Seifert fibred
pieces. -/
theorem exists_isTorusCut_of_isGraphKnot {K : Knot.Link (𝓡 3) SphereThree 1} (hK : IsGraphKnot K) :
    ∃ (n : ℕ) (e : Fin n → Torus × ℝ → SphereThree), IsTorusCut K.carrierᶜ e := by
  obtain ⟨T, hX, -, 𝒯, ⟨h𝒯, -⟩, hS⟩ := hK
  obtain ⟨ψ, hψ, hr⟩ := exists_isOpenEmbedding_exterior T
  have := h𝒯.1.to_subtype
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin 𝒯
  obtain ⟨d, hd, hdd, hd0⟩ := FurtherProofs.GraphManifold.exists_collars h𝒯.1 h𝒯.2.1
    fun S hS => ⟨(h𝒯.2.2.1 S hS).1, (h𝒯.2.2.1 S hS).2.1⟩
  choose g hg using fun (S : 𝒯) p => hr.superset fun h =>
    disjoint_left.1 (TorusBoundary.disjoint_range_boundary (hd S)) (mem_range_self p) h
  have hgo : ∀ S, IsOpenEmbedding (g S) := fun S => .of_comp (g S) hψ (by
    rw [show ψ ∘ g S = d S from funext (hg S)]
    exact hd S)
  have hv : IsOpenEmbedding (Subtype.val : ↥K.carrierᶜ → SphereThree) :=
    K.isClosed_carrier.isOpen_compl.isOpenEmbedding_subtypeVal
  have hA : IsClosed (⋃₀ 𝒯) :=
    have := hX.2.1
    (isCompact_sUnion_tori h𝒯.1 fun S hS => (h𝒯.2.2.1 S hS).1).isClosed
  let e : Fin n → Torus × ℝ → SphereThree := fun i p => g (σ.symm i) p
  have hU : Subtype.val ⁻¹' tori e = ψ ⁻¹' ⋃₀ 𝒯 := by
    ext x
    simp only [tori, mem_preimage, mem_iUnion, mem_sUnion]
    constructor
    · rintro ⟨i, p, hp⟩
      refine ⟨_, (σ.symm i).2, ?_⟩
      rw [← hd0, ← Subtype.ext hp, hg]
      exact ⟨p, rfl⟩
    · rintro ⟨S, hS, hx⟩
      obtain ⟨p, hp⟩ := (hd0 ⟨S, hS⟩).superset hx
      refine ⟨σ ⟨S, hS⟩, p, congrArg Subtype.val (hψ.injective ?_)⟩
      rw [σ.symm_apply_apply, hg]
      exact hp
  refine ⟨n, e, fun i => hv.comp (hgo _), fun i p => (g (σ.symm i) p).2, fun i j hij => ?_,
    fun i γ c hc hn => ?_, fun x hxK hx => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    refine disjoint_left.1 (hdd (σ.symm.injective.ne hij)) (mem_range_self p) ⟨q, ?_⟩
    rw [← hg, ← hg, Subtype.ext hq]
  · -- the torus is injective on fundamental groups in the exterior
    set S := σ.symm i
    have ht : IsEmbedding fun p => d S (p, 0) := (hd S).isEmbedding.comp (isEmbedding_prodMkLeft 0)
    let φ : Torus ≃ₜ (S : Set ↥T.exterior) := ht.toHomeomorph.trans (Homeomorph.setCongr (hd0 S))
    have h1 : ((φ : C(Torus, (S : Set ↥T.exterior))).comp γ).Nullhomotopic := by
      refine (TopManifold.injective_fundamentalGroup_map_iff_nullhomotopic
        ⟨Subtype.val, continuous_subtype_val⟩).1 (h𝒯.forall_torus S S.2).2.2 _ ?_
      convert hn.comp_right ⟨ψ, hψ.continuous⟩ using 1
      refine ContinuousMap.ext fun z => ?_
      show d S (γ z, 0) = ψ (c z)
      rw [← hg, Subtype.ext (hc z)]
    convert h1.comp_right (φ.symm : C((S : Set ↥T.exterior), Torus)) using 1
    exact ContinuousMap.ext fun z => (φ.symm_apply_apply _).symm
  · have hxA : ψ ⟨x, hxK⟩ ∉ ⋃₀ 𝒯 := fun h => hx ((Set.ext_iff.1 hU ⟨x, hxK⟩).2 h)
    obtain ⟨F⟩ := hS _ hxA
    obtain ⟨G⟩ := nonempty_seifertFibration_interior hX hψ hr hA hxA F
    have him : Subtype.val '' connectedComponentIn (ψ ⁻¹' ⋃₀ 𝒯)ᶜ ⟨x, hxK⟩ =
        connectedComponentIn (K.carrierᶜ \ tori e) x := by
      rw [image_connectedComponentIn_of_isEmbedding hv.isEmbedding hxA, ← hU, ← preimage_compl,
        Subtype.image_preimage_coe]
      rfl
    refine ⟨connectedComponentIn (K.carrierᶜ \ tori e) x, ⟨?_, isPreconnected_connectedComponentIn,
      connectedComponentIn_subset _ _, ?_, ?_⟩, mem_connectedComponentIn ⟨hxK, hx⟩⟩
    · have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
      refine (K.isClosed_carrier.isOpen_compl.sdiff (isClosed_iUnion_of_finite fun i => ?_)
        ).connectedComponentIn
      have hc := (hv.comp (hgo (σ.symm i))).continuous
      exact (isCompact_range (hc.comp (Continuous.prodMk_left 0))).isClosed
    · rintro y ⟨hy, hyK⟩
      by_contra h
      rw [mem_union, not_or] at h
      refine h.1 ((isPreconnected_connectedComponentIn.subset_closure (subset_insert y _)
        (insert_subset hy subset_closure)).subset_connectedComponentIn (mem_insert_of_mem _
          (mem_connectedComponentIn ⟨hxK, hx⟩)) ?_ (mem_insert y _))
      exact insert_subset ⟨hyK, h.2⟩ (connectedComponentIn_subset _ _)
    · exact ⟨G.map ((hv.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr him))⟩

end FurtherTheorems.GraphKnot
