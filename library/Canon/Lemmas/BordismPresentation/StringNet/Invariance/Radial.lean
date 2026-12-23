import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Agree
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.SmallMove
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.ValueMove

/-!
# A radial copy of a graph

A graph with a value in a disc has a copy that is radial near the sides, agrees with it outside
the disc and has the same value, and every function invariant under small moves takes the same
value on both.

## Main results

* `BordismPresentation.StringNets.exists_radial`: the copy.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S} {h : ℂ → S}
  {M : Type w}

/-- **A radial copy.** -/
theorem exists_radial (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite)
    (hrim : ∀ z ∈ unitSquare, h z ∈ P → z ∈ openUnitSquare) {f : ColouredGraph C σ Pᶜ → M}
    (hinv : IsMoveInvariant σ P h f) (G : ColouredGraph C σ Pᶜ) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c) :
    ∃ G' : ColouredGraph C σ Pᶜ, G.AgreeOutside G'.toGraphData (h '' unitSquare) ∧
      HasValue G'.toGraphData h unitSquare L c ∧ f G = f G' ∧
      ∃ η > (0 : ℝ), IsRadial G'.toGraphData h L η := by
  obtain ⟨F, hF, hl, hav, η, hη, hvert, hseg, hsupp⟩ :=
    exists_linked_radial hd hP (hinv.prod (isMoveInvariant_hasValue hC hd hP)) G hrim
      (hasLegs_of_hasValue G hd hv isPiece_unitSquare)
  obtain ⟨G', hG'⟩ := exists_moved hd hP G hF hav
  have heq := Linked.eq hd hP hrim (hinv.prod (isMoveInvariant_hasValue hC hd hP))
    IsPlaneAut.refl hF hl G G' (by rw [discMap_refl hd]; rfl) hG'
  have hval : ({x : Σ L : List (Leg C), (𝟙_ C ⟶ legsObj L) |
      HasValue G.toGraphData h unitSquare x.1 x.2}) = {x : Σ L : List (Leg C), (𝟙_ C ⟶ legsObj L) |
        HasValue G'.toGraphData h unitSquare x.1 x.2} := congrArg Prod.snd heq
  have hfix : ∀ x ∉ h '' unitSquare, discMap h F x = x := fun x hx => discMap_of_notMem hx
  have hkeep : ∀ x, discMap h F x ∈ h '' unitSquare ↔ x ∈ h '' unitSquare := fun x => by
    by_cases hx : x ∈ h '' unitSquare
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [discMap_apply hd _ hz]
      exact iff_of_true (mem_image_of_mem h (hF.mapsTo_unitSquare hz)) (mem_image_of_mem h hz)
    · rw [hfix x hx]
  refine ⟨G', hG'.symm ▸ agreeOutside_mapData G
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed hfix hkeep,
    (Set.ext_iff.1 hval ⟨L, c⟩).1 hv, congrArg Prod.fst heq, η, hη, ?_⟩
  -- the graph read in the disc
  have hpre : ∀ y ∈ unitSquare, (h y ∈ G'.support ↔ h (F.symm y) ∈ G.support) := by
    intro y hy
    show h y ∈ G'.toGraphData.support ↔ _
    rw [hG', support_mapData]
    constructor
    · rintro ⟨x, hx, hxy⟩
      by_cases hxq : x ∈ h '' unitSquare
      · obtain ⟨z, hz, rfl⟩ := hxq
        rw [discMap_apply hd _ hz] at hxy
        rwa [← hd.injOn (hF.mapsTo_unitSquare hz) hy hxy, F.symm_apply_apply]
      · rw [hfix x hxq] at hxy
        exact absurd (hxy ▸ mem_image_of_mem h hy) hxq
    · exact fun hx => ⟨_, hx, by
        rw [discMap_apply hd _ (hF.symm.mapsTo_unitSquare hy), F.apply_symm_apply]⟩
  refine ⟨?_, fun y hy hyη hys => hseg y hy hyη ((hpre y hy).1 hys),
    fun x hx y hy hyη => (hpre y ?_).2 (hsupp x hx y hy hyη)⟩
  · show ∀ v : Fin G'.toGraphData.numVertices, _
    rw [hG']
    exact hvert
  · have hxf := (hasLegs_of_hasValue G hd hv isPiece_unitSquare).mem_frontier x hx
    exact isPiece_unitSquare.convex.segment_subset (isPiece_unitSquare.frontier_subset hxf)
      (openUnitSquare_subset (interior_unitSquare ▸ squareCentre_mem_interior)) hy

end BordismPresentation.StringNets
