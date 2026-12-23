/-
Two circles of a balanced diagram crossing once bound nothing.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.Cross
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularChart
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.Moves.StabilisationAdmissible

/-!
# A crossing pair of circles bounds nothing compact

A lower and an upper circle of a balanced diagram that cross once, as the axes of a coordinate,
are cuts.  So an open set bounded by them, or its closure, is open and closed; and no part of a
balanced diagram that is compact, open and closed has a point.

## Main results

* `FarFloer.Sutured.inter_eq_singleton_of_meetOnceInside`: the circles meet in the crossing only.
* `FarFloer.Sutured.not_bounded_of_crossingCoord`: they bound no set with compact closure.
-/

open scoped Manifold ContDiff Topology
open Set Sutured Sutured.BalancedDiagram

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ) {i j : Fin D.size} {c : D.Surface}
  {φ : OpenPartialHomeomorph D.Surface ℂ}

/-- Circles that meet once inside a ball meet only in the centre of a crossing coordinate. -/
theorem inter_eq_singleton_of_meetOnceInside {B : Set M}
    (h : MeetOnceInside B (range (D.lowerInM i)) (range (D.upperInM j))) {W : Set D.Surface}
    (hφ : FloerAnalysis.Stab.IsCrossingCoord φ W (range (D.lower i)) (range (D.upper j)) c) :
    range (D.lower i) ∩ range (D.upper j) = {c} := by
  obtain ⟨p, hp⟩ := h.2.2
  have hc1 := (hφ.mem_left_iff c hφ.mem_source).2 (by simp [hφ.apply_self])
  have hc2 := (hφ.mem_right_iff c hφ.mem_source).2 (by simp [hφ.apply_self])
  have key : ∀ q, q ∈ range (D.lower i) ∩ range (D.upper j) → D.inclusion q = p := fun q hq =>
    mem_singleton_iff.1 (hp.subset ⟨(range_comp _ _).symm.subset (mem_image_of_mem _ hq.1),
      (range_comp _ _).symm.subset (mem_image_of_mem _ hq.2)⟩)
  exact Subset.antisymm (fun q hq => D.isEmbedding.injective
    ((key q hq).trans (key c ⟨hc1, hc2⟩).symm)) (singleton_subset_iff.2 ⟨hc1, hc2⟩)

/-- No nonempty compact part of a balanced diagram is open and closed. -/
theorem eq_empty_of_isClopen_isCompact {K : Set D.Surface} (hK : IsClopen K)
    (hKc : IsCompact K) : K = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨y, hy, hyK⟩ := D.not_component_subset (B := D.inclusion '' K)
    (hKc.image D.isEmbedding.continuous).isClosed
    (fun _ ⟨w, _, hw⟩ => hw ▸ (D.range_inclusion.subset (mem_range_self w)).1) isOpen_univ
    (subset_univ _) (mem_univ x)
  rw [connectedComponentIn_univ] at hy
  exact hyK (mem_image_of_mem _ (hK.connectedComponent_subset hx hy))

/-- **A crossing pair bounds nothing compact.**  No nonempty open set with compact closure has its
boundary in two circles of a balanced diagram crossing once. -/
theorem not_bounded_of_crossingCoord
    (hφ : FloerAnalysis.Stab.IsCrossingCoord φ univ (range (D.lower i)) (range (D.upper j)) c)
    (hc : range (D.lower i) ∩ range (D.upper j) = {c}) (C : Set D.Surface) (hC : IsOpen C)
    (hne : C.Nonempty) (hcl : IsCompact (closure C))
    (hdis : Disjoint C (range (D.lower i) ∪ range (D.upper j)))
    (hfr : frontier C ⊆ range (D.lower i) ∪ range (D.upper j)) : False := by
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨F, hF⟩ := FloerAnalysis.Isotopy.exists_cutFamily_of_circles D.lower_isSmoothEmbedding
    D.isCurveFamily_lower.disjoint
  obtain ⟨G, hG⟩ := FloerAnalysis.Isotopy.exists_cutFamily_of_circles D.upper_isSmoothEmbedding
    D.isCurveFamily_upper.disjoint
  obtain ⟨u, hu⟩ := (hc.symm.subset rfl : c ∈ range (D.lower i) ∩ range (D.upper j)).1
  obtain ⟨v, hv⟩ := (hc.symm.subset rfl : c ∈ range (D.lower i) ∩ range (D.upper j)).2
  have hA : IsPreconnected (range (D.lower i) \ {c}) := hu ▸
    (isPathConnected_range_sdiff_singleton
      (D.lower_isSmoothEmbedding i).isEmbedding u).isConnected.isPreconnected
  have hB : IsPreconnected (range (D.upper j) \ {c}) := hv ▸
    (isPathConnected_range_sdiff_singleton
      (D.upper_isSmoothEmbedding j).isEmbedding v).isConnected.isPreconnected
  rcases isClopen_or_isClopen_closure_of_cross (hF i ▸ F.isCut i) (hG j ▸ G.isCut j) φ
    hφ.mem_source hφ.apply_self hφ.mem_left_iff hφ.mem_right_iff hc hA hB hC hdis hfr with h | h
  · exact hne.ne_empty (eq_empty_of_isClopen_isCompact D h
      (hcl.of_isClosed_subset h.1 subset_closure))
  · exact hne.closure.ne_empty (eq_empty_of_isClopen_isCompact D h hcl)

end FarFloer.Sutured

end
