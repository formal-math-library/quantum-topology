/-
Regions of two diagrams with the same surface outside an interior set.
-/
import Canon.Lemmas.Sutured.Decomposition.CountedDomains
import Canon.Lemmas.Sutured.Moves.StabilisationAdmissible
import Canon.Lemmas.Sutured.OuterRegions

/-!
# Regions and compact parts of the surface

The points that are not outer form a compact set, and an outer region leaves every compact set
of the surface.  When two surfaces agree, with their circles, off a closed interior set that cuts
no region of the first, outer points of the one are those of the other there.

## Main results

* `FarFloer.Sutured.isCompact_preimage_of_subset_interior`: compact parts of the surface.
* `FarFloer.Sutured.isCompact_compl_outerRegions`: the points that are not outer.
* `FarFloer.Sutured.inter_compl_compact_nonempty`: outer regions leave compact sets.
* `FarFloer.Sutured.mem_outerRegions_overlap_iff`: outer points correspond.
-/

open scoped Manifold ContDiff Topology
open Set Sutured Sutured.BalancedDiagram
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A closed set of interior points of the manifold meets the surface in a compact set. -/
theorem isCompact_preimage_of_subset_interior (D : BalancedDiagram γ) {C : Set M}
    (hC : IsClosed C) (hCi : C ⊆ (𝓡∂ 3).interior M) : IsCompact (D.inclusion ⁻¹' C) := by
  rw [D.isEmbedding.toIsInducing.isCompact_iff, image_preimage_eq_inter_range]
  have h : C ∩ range D.inclusion = C ∩ {q | D.height q = 0} :=
    Subset.antisymm (fun q hq => ⟨hq.1, (D.range_inclusion.subset hq.2).2⟩)
      fun q hq => ⟨hq.1, D.range_inclusion.symm.subset ⟨hCi hq.1, hq.2⟩⟩
  rw [h]
  exact (hC.inter ((isClosed_singleton (x := (0 : ℝ))).preimage
    D.isGradientLike.2.1.continuous)).isCompact

/-- An outer region has points outside every compact set of the surface. -/
theorem inter_compl_compact_nonempty (D : BalancedDiagram γ) {p : D.Surface}
    (hp : p ∈ D.outerRegions) {C : Set D.Surface} (hC : IsCompact C) :
    (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ p ∩ Cᶜ).Nonempty := by
  have : T2Space D.Surface := D.t2Space_surface
  by_contra h
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty, disjoint_compl_right_iff_subset]
    at h
  exact (D.mem_outerRegions_iff_not_isCompact hp.1).1 hp (hC.closure_of_subset h)

/-- The points that are not outer form a compact set. -/
theorem isCompact_compl_outerRegions (D : BalancedDiagram γ) :
    IsCompact D.outerRegionsᶜ := by
  classical
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set A := circleSet D.lower ∪ circleSet D.upper
  have hA : IsCompact A := (isCompact_iUnion fun i =>
    isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous).union
      (isCompact_iUnion fun i =>
        isCompact_range (D.upper_isSmoothEmbedding i).isEmbedding.continuous)
  choose U hU P hP hcov using fun p : D.Surface => FloerAnalysis.Diag.exists_preconnected_cover
    D.isCurveFamily_lower D.isCurveFamily_upper D.transverse p
  obtain ⟨K, hK, hAK⟩ := exists_compact_superset hA
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover U fun p _ => hU p
  -- finitely many pieces meet every region of an inner point
  set pick : D.Surface × (Bool × Bool) → Set D.Surface := fun q =>
    if h : (P q.1 q.2).Nonempty then
      if h.some ∈ D.outerRegions then ∅ else closure (connectedComponentIn Aᶜ h.some) else ∅
  have hpick : ∀ q, IsCompact (pick q) := fun q => by
    simp only [pick]
    split_ifs with h hz
    · exact isCompact_empty
    · have hoff : h.some ∉ A := (hP q.1 q.2).2 h.some_mem
      exact of_not_not fun hn => hz ((D.mem_outerRegions_iff_not_isCompact hoff).2 hn)
    · exact isCompact_empty
  refine (hA.union (s.isCompact_biUnion fun p _ =>
    isCompact_iUnion fun σ => hpick (p, σ))).of_isClosed_subset
      D.isOpen_outerRegions.isClosed_compl fun x hx => ?_
  by_cases hxA : x ∈ A
  · exact Or.inl hxA
  set R := connectedComponentIn Aᶜ x
  have hcl : IsCompact (closure R) :=
    of_not_not fun hn => hx ((D.mem_outerRegions_iff_not_isCompact hxA).2 hn)
  -- its region meets the compact neighbourhood of the circles
  obtain ⟨y, hyR, hyK⟩ : (R ∩ K).Nonempty := by
    by_contra hRK
    have hclR : closure R = R := by
      refine Subset.antisymm (fun z hz => ?_) subset_closure
      have hzA : z ∉ A := fun hzA => by
        obtain ⟨w, hw, hwR⟩ := mem_closure_iff.1 hz _ isOpen_interior (hAK hzA)
        exact hRK ⟨w, hwR, interior_subset hw⟩
      exact ((isPreconnected_connectedComponentIn (x := x) (F := Aᶜ)).subset_closure
        (subset_insert z R) (insert_subset hz subset_closure)).subset_connectedComponentIn
          (mem_insert_of_mem _ (mem_connectedComponentIn hxA))
          (insert_subset hzA (connectedComponentIn_subset _ _)) (mem_insert _ _)
    obtain ⟨z, hz, hzB⟩ := D.not_component_subset
      (B := D.inclusion '' R) ((hclR ▸ hcl).image D.isEmbedding.continuous).isClosed
      (fun q ⟨z, _, hzq⟩ => hzq ▸ (D.range_inclusion.subset (mem_range_self z)).1)
      hA.isClosed.isOpen_compl
      (fun z ⟨w, hw, hwz⟩ => D.isEmbedding.injective hwz ▸ connectedComponentIn_subset _ _ hw) hxA
    exact hzB (mem_image_of_mem _ hz)
  obtain ⟨p, hp, hyU⟩ := mem_iUnion₂.1 (hs hyK)
  have hyA : y ∉ A := connectedComponentIn_subset _ _ hyR
  obtain ⟨σ, hyσ⟩ := mem_iUnion.1 (hcov p ⟨hyU, hyA⟩)
  have hne : (P p σ).Nonempty := ⟨y, hyσ⟩
  have hzR : hne.some ∈ R := (connectedComponentIn_eq hyR).symm.subset
    ((hP p σ).1.subset_connectedComponentIn hyσ (hP p σ).2 hne.some_mem)
  have hzout : hne.some ∉ D.outerRegions := fun hz =>
    (D.mem_outerRegions_iff_not_isCompact hz.1).1 hz (connectedComponentIn_eq hzR ▸ hcl)
  refine Or.inr (mem_iUnion₂.2 ⟨p, hp, mem_iUnion.2 ⟨σ, ?_⟩⟩)
  simp only [pick, dif_pos hne, if_neg hzout]
  exact subset_closure ((connectedComponentIn_eq hzR).subset (mem_connectedComponentIn hxA))

/-- **Outer points correspond along an overlap.**  Two surfaces agree, with their circles, outside
a closed set of interior points that separates no region of the first; points of the overlap are
outer together. -/
theorem mem_outerRegions_overlap_iff {D D' : BalancedDiagram γ} {B : Set M} (hB : IsClosed B)
    (hBi : B ⊆ (𝓡∂ 3).interior M) {j : OpenPartialHomeomorph D.Surface D'.Surface}
    (hjs : j.source = D.inclusion ⁻¹' Bᶜ) (hjι : ∀ x ∈ j.source, D'.inclusion (j x) = D.inclusion x)
    (hcirc : ∀ x ∈ j.source, j x ∈ circleSet D'.lower ∪ circleSet D'.upper ↔
      x ∈ circleSet D.lower ∪ circleSet D.upper)
    (hA : circleSet D.lower ∪ circleSet D.upper ⊆ j.source)
    (hsep : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, IsPreconnected
      (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x ∩ j.source))
    (hinner : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, x ∉ D.outerRegions →
      connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x ⊆ j.source)
    {x : D.Surface} (hx : x ∈ j.source) : j x ∈ D'.outerRegions ↔ x ∈ D.outerRegions := by
  have : T2Space D.Surface := D.t2Space_surface
  have : T2Space D'.Surface := D'.t2Space_surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set A := circleSet D.lower ∪ circleSet D.upper
  set A' := circleSet D'.lower ∪ circleSet D'.upper
  have hAc : IsCompact A := (isCompact_iUnion fun i =>
    isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous).union
      (isCompact_iUnion fun i =>
        isCompact_range (D.upper_isSmoothEmbedding i).isEmbedding.continuous)
  by_cases hxA : x ∈ A
  · exact ⟨fun h => absurd ((hcirc x hx).2 hxA) h.1, fun h => absurd hxA h.1⟩
  have hjxA : j x ∉ A' := fun h => hxA ((hcirc x hx).1 h)
  set R := connectedComponentIn Aᶜ x
  have hoff : j '' (R ∩ j.source) ⊆ A'ᶜ := by
    rintro _ ⟨v, hv, rfl⟩
    exact fun h => connectedComponentIn_subset _ _ hv.1 ((hcirc v hv.2).1 h)
  constructor
  · intro hjx
    by_contra hout
    have hcl : IsCompact (closure R) :=
      of_not_not fun hn => hout ((D.mem_outerRegions_iff_not_isCompact hxA).2 hn)
    have hRs : R ⊆ j.source := hinner x hxA hout
    have hclR : closure R ⊆ R ∪ A := by
      intro z hz
      by_cases hzA : z ∈ A
      · exact Or.inr hzA
      exact Or.inl (((isPreconnected_connectedComponentIn (x := x) (F := Aᶜ)).subset_closure
        (subset_insert z R) (insert_subset hz subset_closure)).subset_connectedComponentIn
          (mem_insert_of_mem _ (mem_connectedComponentIn hxA))
          (insert_subset hzA (connectedComponentIn_subset _ _)) (mem_insert _ _))
    have hcls : closure R ⊆ j.source := hclR.trans (union_subset hRs hA)
    have himg : IsCompact (j '' closure R) := hcl.image_of_continuousOn (j.continuousOn.mono hcls)
    have hopen : IsOpen (j '' R) := j.isOpen_image_of_subset_source
      ((hAc.isClosed.isOpen_compl).connectedComponentIn) hRs
    have hsub : connectedComponentIn A'ᶜ (j x) ⊆ j '' R := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
        ⟨j x, mem_connectedComponentIn hjxA, x, mem_connectedComponentIn hxA, rfl⟩ ?_
      rintro z ⟨hz, hzC⟩
      obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono subset_closure) himg.isClosed hz
      rcases hclR hw with h | h
      · exact mem_image_of_mem _ h
      · exact absurd ((hcirc w (hA h)).2 h) (connectedComponentIn_subset _ _ hzC)
    exact (D'.mem_outerRegions_iff_not_isCompact hjxA).1 hjx
      (himg.closure_of_subset (hsub.trans (image_mono subset_closure)))
  · rintro ⟨-, r, hr, hrb⟩
    have hrB : r ∉ B := fun h' =>
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint r).1 (hBi h') hrb
    refine ⟨hjxA, r, mem_closure_iff.2 fun U hU hrU => ?_, hrb⟩
    obtain ⟨_, ⟨hyU, hyB⟩, y, hy, rfl⟩ := mem_closure_iff.1 hr _
      (hU.inter hB.isOpen_compl) ⟨hrU, hrB⟩
    have hys : y ∈ j.source := by rw [hjs]; exact hyB
    refine ⟨_, hyU, j y, ?_, hjι y hys⟩
    exact ((hsep x hxA).image j
      (j.continuousOn.mono inter_subset_right)).subset_connectedComponentIn
      ⟨x, ⟨mem_connectedComponentIn hxA, hx⟩, rfl⟩ hoff ⟨y, ⟨hy, hys⟩, rfl⟩

end FarFloer.Sutured

end
