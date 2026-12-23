/-
The tree of a cut of a compact space is cocompact.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Vertices

/-!
# Finiteness in the tree of a cut

A compact set of the universal cover meets finitely many closed regions.  Over a compact space a
compact set meets every orbit, so there are finitely many vertices and finitely many edges up to
the fundamental group.

## Main results

* `Canon.TwoSidedCut.finite_vertexSet_of_isCompact`
* `Canon.TwoSidedCut.exists_finset_vertices`, `Canon.TwoSidedCut.exists_finset_edges`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter

namespace Canon.TwoSidedCut

universe u v

variable {M : Type v} {W : Type u} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W] [T2Space M]

omit [LocallyPathConnectedSpace W] [T2Space M] in
/-- A point lies in finitely many regions. -/
theorem finite_setOf_mem_region (w : W) : {v | w ∈ C.region hp w₀ v}.Finite := by
  by_cases hS : p w ∈ C.surface
  · refine (Set.toFinite {C.minus (hp.pieceAt w₀ C.surface w hS),
      C.plus (hp.pieceAt w₀ C.surface w hS)}).subset ?_
    rintro v (⟨h, -⟩ | ⟨h, hv | hv⟩)
    · exact absurd hS h
    · exact .inl hv.symm
    · exact .inr hv.symm
  · refine (finite_singleton (hp.pieceAt w₀ C.surfaceᶜ w hS)).subset ?_
    rintro v (⟨h, hv⟩ | ⟨h, -⟩)
    · exact hv.symm
    · exact absurd h hS

/-- **A compact set meets finitely many regions.** -/
theorem finite_vertexSet_of_isCompact {K : Set W} (hK : IsCompact K) :
    (C.vertexSet hp w₀ K).Finite := by
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x _ => {z | ∀ v, z ∈ C.region hp w₀ v →
    x ∈ C.region hp w₀ v}) fun x _ => C.eventually_mem_region hp w₀ x
  refine (Finite.biUnion t.finite_toSet fun x _ => C.finite_setOf_mem_region hp w₀ x).subset ?_
  rintro v ⟨z, hzK, hzv⟩
  obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.1 (ht hzK)
  exact mem_iUnion₂.2 ⟨x, hx, hxz v hzv⟩

variable [CompactSpace M] [LocallyCompactSpace W]

omit [LocallyPathConnectedSpace W] [T2Space M] in
include hp in
/-- Some compact set lies over the whole space. -/
theorem exists_isCompact_image_eq : ∃ K : Set W, IsCompact K ∧ p '' K = univ := by
  choose L hL hLmem using fun w : W => exists_compact_mem_nhds w
  choose s hs using hp.surjective
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x : M => p '' L (s x))
    fun x _ => by
      have h := hp.isCoveringMap.isOpenMap.image_mem_nhds (hLmem (s x))
      rwa [hs] at h
  refine ⟨⋃ x ∈ t, L (s x), t.isCompact_biUnion fun x _ => hL _, ?_⟩
  rw [image_iUnion₂]
  exact univ_subset_iff.1 ht.2

/-- Every point is moved into a compact set by a loop, with its regions. -/
theorem exists_finite_transversal :
    ∃ E : Set (Piece (p w₀) C.surfaceᶜ), E.Finite ∧ ∀ w, ∃ g : FundamentalGroup M (p w₀),
      ∀ v, w ∈ C.region hp w₀ v → g • v ∈ E := by
  have := hp.simplyConnectedSpace
  obtain ⟨K, hK, hKim⟩ := exists_isCompact_image_eq hp
  refine ⟨C.vertexSet hp w₀ K, C.finite_vertexSet_of_isCompact hp w₀ hK, fun w => ?_⟩
  obtain ⟨k, hk, hkw⟩ := hKim.ge (mem_univ (p w))
  obtain ⟨δ, rfl⟩ := exists_deckTransformation_apply_eq hp.isCoveringMap hkw
  exact ⟨hp.deckLoop w₀ δ, fun v hv => ⟨_, hk, (C.smul_mem_smul_region_iff hp w₀ δ).2 hv⟩⟩

include hp in
/-- **There are finitely many vertices up to the group.** -/
theorem exists_finset_vertices : ∃ E : Finset (Piece (p w₀) C.surfaceᶜ),
    ∀ v, ∃ g : FundamentalGroup M (p w₀), g • v ∈ E := by
  obtain ⟨E, hE, h⟩ := C.exists_finite_transversal hp w₀
  refine ⟨hE.toFinset, fun v => ?_⟩
  obtain ⟨w, hw, hv⟩ := hp.exists_pieceAt_eq w₀ v
  obtain ⟨g, hg⟩ := h w
  exact ⟨g, hE.mem_toFinset.2 (hg v (.inl ⟨hw, hv⟩))⟩

include hp in
/-- **There are finitely many edges up to the group.** -/
theorem exists_finset_edges :
    ∃ E : Finset (Piece (p w₀) C.surfaceᶜ × Piece (p w₀) C.surfaceᶜ),
      ∀ x y, (C.graph (p w₀)).Adj x y →
        ∃ g : FundamentalGroup M (p w₀), (g • x, g • y) ∈ E := by
  obtain ⟨E, hE, h⟩ := C.exists_finite_transversal hp w₀
  refine ⟨(hE.prod hE).toFinset, fun x y hxy => ?_⟩
  rw [graph, SimpleGraph.fromRel_adj] at hxy
  obtain ⟨w, hx, hy⟩ : ∃ w, w ∈ C.region hp w₀ x ∧ w ∈ C.region hp w₀ y := by
    rcases hxy.2 with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ <;>
      obtain ⟨w, hw⟩ := (hp.isPathConnected_pieceSet w₀ e).nonempty
    · exact ⟨w, C.pieceSet_subset_region hp w₀ (.inl h1) hw,
        C.pieceSet_subset_region hp w₀ (.inr h2) hw⟩
    · exact ⟨w, C.pieceSet_subset_region hp w₀ (.inr h2) hw,
        C.pieceSet_subset_region hp w₀ (.inl h1) hw⟩
  obtain ⟨g, hg⟩ := h w
  exact ⟨g, (Set.Finite.mem_toFinset _).2 ⟨hg x hx, hg y hy⟩⟩

end Canon.TwoSidedCut

end
