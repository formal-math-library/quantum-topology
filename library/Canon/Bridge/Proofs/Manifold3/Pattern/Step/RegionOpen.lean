/-
Regions of a stage are open in the lifted boundary off the web.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.WebFinite
import Canon.Lemmas.TopManifold.Double

/-!
# Regions of a stage

A component of what a closed set leaves of a locally connected closed set is open there and has
its frontier in the closed set.  As the web is closed and the lifted boundary is a manifold, a
region is open in the lifted boundary off the web, and its closure lies in the lifted boundary with
its frontier in the web.

## Main results

* `Manifold3.Pattern.Stage.mem_of_mem_closure_region`: the faces of a cell are read off in the
  closure of its region.
* `Manifold3.Pattern.Stage.regions_nhds`: regions are relatively open.
* `Manifold3.Pattern.Stage.regions_frontier`: their frontiers lie in the web.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold
open scoped Pointwise

/-- A component of what a closed set leaves of a locally connected set is open in that set. -/
theorem exists_nhds_inter_subset_connectedComponentIn_diff {α : Type*} [TopologicalSpace α]
    {B Z : Set α} [LocallyConnectedSpace B] (hZ : IsClosed Z) {w z : α}
    (hz : z ∈ connectedComponentIn (B \ Z) w) :
    ∃ N ∈ 𝓝 z, N ∩ B ⊆ connectedComponentIn (B \ Z) w := by
  have hzA : z ∈ B \ Z := connectedComponentIn_subset _ _ hz
  let z' : B := ⟨z, hzA.1⟩
  have hnear : (Subtype.val ⁻¹' Zᶜ : Set B) ∈ 𝓝 z' :=
    (hZ.isOpen_compl.preimage continuous_subtype_val).mem_nhds hzA.2
  obtain ⟨N, hN, hNsub⟩ := mem_nhds_subtype B z' (connectedComponentIn (Subtype.val ⁻¹' Zᶜ) z')
    |>.1 (connectedComponentIn_mem_nhds hnear)
  refine ⟨N, hN, fun y ⟨hyN, hyB⟩ => ?_⟩
  rw [connectedComponentIn_eq hz]
  refine (isPreconnected_connectedComponentIn.image _
    continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨z', mem_connectedComponentIn (F := Subtype.val ⁻¹' Zᶜ) hzA.2, rfl⟩ ?_
      ⟨⟨y, hyB⟩, hNsub (show (⟨y, hyB⟩ : B).val ∈ N from hyN), rfl⟩
  exact image_subset_iff.2 fun t ht => ⟨t.2, connectedComponentIn_subset _ _ ht⟩

/-- The closure of a component of what is left of a closed set adds only removed points. -/
theorem closure_connectedComponentIn_diff_subset {α : Type*} [TopologicalSpace α] {B : Set α}
    (hB : IsClosed B) (Z : Set α) (w : α) :
    closure (connectedComponentIn (B \ Z) w) ⊆ B ∧
      closure (connectedComponentIn (B \ Z) w) \ connectedComponentIn (B \ Z) w ⊆ Z := by
  set P := connectedComponentIn (B \ Z) w
  have hbd : closure P ⊆ B :=
    closure_minimal ((connectedComponentIn_subset _ _).trans sdiff_subset) hB
  refine ⟨hbd, fun z ⟨hz, hzP⟩ => by_contra fun hzZ => hzP ?_⟩
  by_cases hw : w ∈ B \ Z
  · refine (isPreconnected_connectedComponentIn.subset_closure (subset_insert z P)
      (insert_subset hz subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem z (mem_connectedComponentIn hw)) ?_ (mem_insert z P)
    exact insert_subset ⟨hbd hz, hzZ⟩ (connectedComponentIn_subset _ _)
  · rw [show P = ∅ from connectedComponentIn_eq_empty hw, closure_empty] at hz
    exact hz.elim

namespace Manifold3.Pattern.Stage

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G F : Type} [Group G]
  [MulAction G F] {D : SimpleGraph F} {m : Marking X} (st : Stage m p G D)

/-- The web lies in the patterned part. -/
theorem web_subset (s : Set F) : web D st.place st.link s ⊆ p ⁻¹' m.patterned := by
  rintro z (hz | hz)
  · obtain ⟨u, -, hu⟩ := mem_iUnion₂.1 hz
    exact st.place_subset u hu
  · simp only [mem_iUnion] at hz
    obtain ⟨u, -, v, -, h, hl⟩ := hz
    exact st.link_subset u v h hl

/-- A place meets the web of a set of faces only if its face is among them. -/
theorem mem_of_mem_web {s : Set F} {w : F} {z : W} (hw : z ∈ st.place w)
    (hz : z ∈ web D st.place st.link s) : w ∈ s := by
  have eq : ∀ {u}, z ∈ st.place u → w = u := fun hu =>
    by_contra fun h => (st.disjoint_place _ _ h).notMem_of_mem_left hw hu
  rcases hz with hz | hz
  · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 hz
    exact eq hzu ▸ hu
  · simp only [mem_iUnion] at hz
    obtain ⟨u, hu, v, hv, h, hl⟩ := hz
    by_cases hzu : z ∈ st.place u
    · exact eq hzu ▸ hu
    by_cases hzv : z ∈ st.place v
    · exact eq hzv ▸ hv
    exact absurd hw ((st.disjoint_link_place u v w h).notMem_of_mem_left
      ⟨hl, fun hn => hn.elim hzu hzv⟩)

/-- A region is off the web, in the lifted boundary. -/
theorem subset_of_mem_regions {c : Set W} (hc : c ∈ regions p D st.place st.link) :
    c ⊆ p ⁻¹' boundary 3 X \ web D st.place st.link univ := by
  obtain ⟨w, -, rfl⟩ := hc
  exact connectedComponentIn_subset _ _

/-- A place at the closure of a region of a cell is that of a face of the cell. -/
theorem mem_of_mem_closure_region {s : Set F} {c : Set W} (hc : c ∈ regions p D st.place st.link)
    (hs : IsCellRegion D st.place st.link s c) {w : F} {z : W} (hw : z ∈ st.place w)
    (hz : z ∈ closure c) : w ∈ s :=
  st.mem_of_mem_web hw (hs.frontier_subset ⟨hz, fun hzc => (st.subset_of_mem_regions hc hzc).2
    (.inl (mem_iUnion₂.2 ⟨w, mem_univ w, hw⟩))⟩)

variable (hp : Canon.IsUniversalCover p) [T2Space X] [LocallyPathConnectedSpace W] [T2Space W]
  [LocallyCompactSpace W] (hsides : IsClosed m.sides) [LocallyConnectedSpace m.sides]

include hp hsides

/-- **A region is open in the lifted boundary off the web.** -/
theorem regions_nhds (hX : IsTopologicalManifold 3 X) {c : Set W}
    (hc : c ∈ regions p D st.place st.link) {z : W} (hz : z ∈ c) :
    ∃ N ∈ 𝓝 z, N ∩ (p ⁻¹' boundary 3 X \ web D st.place st.link univ) ⊆ c := by
  have := hX.isTopologicalManifold_boundary.locallyPathConnectedSpace
  have := (hp.isCoveringMap.restrictPreimage (boundary 3 X)).isLocalHomeomorph.locallyConnectedSpace
  obtain ⟨w, -, rfl⟩ := hc
  obtain ⟨N, hN, hsub⟩ :=
    exists_nhds_inter_subset_connectedComponentIn_diff (st.isClosed_web hp hsides) hz
  exact ⟨N, hN, fun y hy => hsub ⟨hy.1, hy.2.1⟩⟩

omit hsides [LocallyConnectedSpace m.sides] [LocallyCompactSpace W]
  [LocallyPathConnectedSpace W] [T2Space W] [T2Space X] in
/-- **The frontier of a region is in the web**, and its closure in the lifted boundary. -/
theorem regions_frontier (hX : IsTopologicalManifold 3 X) {c : Set W}
    (hc : c ∈ regions p D st.place st.link) :
    closure c ⊆ p ⁻¹' boundary 3 X ∧ closure c \ c ⊆ web D st.place st.link univ := by
  obtain ⟨w, -, rfl⟩ := hc
  exact closure_connectedComponentIn_diff_subset
    ((isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).preimage
      hp.isCoveringMap.continuous) _ w

end Manifold3.Pattern.Stage

end
