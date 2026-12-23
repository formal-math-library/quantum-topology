import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents

/-!
# Boundary arcs are edges of every ideal triangulation

The boundary arcs of a triangulated surface are the connected components of its boundary.  Each of
them is one edge of the triangulation, as a set of points, and every other edge runs through the
interior of the surface.

## Main results

* `Checks.IdealTriangulation.existsUnique_edgeSet_eq_connectedComponentIn`: the boundary arc
  through a point of the boundary is one edge.
* `Checks.IdealTriangulation.isBoundaryEdge_iff_subset_boundary`,
  `Checks.IdealTriangulation.not_isBoundaryEdge_iff_disjoint_boundary`: an edge is a boundary arc
  or does not meet the boundary.
-/

open Set Surface

namespace Checks.IdealTriangulation

variable {S F E : Type*} [TopologicalSpace S] (T : Surface.IdealTriangulation S F E)

/-- An edge lies in the boundary of the surface exactly when it is a boundary edge. -/
theorem isBoundaryEdge_iff_subset_boundary (e : E) :
    T.IsBoundaryEdge e ↔ T.edgeSet e ⊆ TopManifold.boundary 2 S := by
  rw [T.topBoundary_eq_iUnion_edgeSet]
  refine ⟨fun he => subset_iUnion (fun e : {e : E // T.IsBoundaryEdge e} => T.edgeSet e) ⟨e, he⟩,
    fun h => ?_⟩
  obtain ⟨s, hs⟩ := T.edgeSet_nonempty e
  obtain ⟨e', he'⟩ := mem_iUnion.1 (h hs)
  by_contra hne
  exact disjoint_left.1 (T.edgeSet_disjoint fun h : e = e' => hne (h ▸ e'.2)) hs he'

/-- The inner edges are the edges that do not meet the boundary of the surface. -/
theorem not_isBoundaryEdge_iff_disjoint_boundary (e : E) :
    ¬ T.IsBoundaryEdge e ↔ Disjoint (T.edgeSet e) (TopManifold.boundary 2 S) := by
  constructor
  · intro he
    rw [T.topBoundary_eq_iUnion_edgeSet, disjoint_iUnion_right]
    exact fun e' => T.edgeSet_disjoint fun h : e = e' => he (h ▸ e'.2)
  · intro h he
    obtain ⟨s, hs⟩ := T.edgeSet_nonempty e
    exact disjoint_left.1 h hs ((isBoundaryEdge_iff_subset_boundary T e).1 he hs)

/-- A boundary edge is the connected component of the boundary through each of its points. -/
theorem connectedComponentIn_boundary_eq_edgeSet {e : E} (he : T.IsBoundaryEdge e) {s : S}
    (hs : s ∈ T.edgeSet e) :
    connectedComponentIn (TopManifold.boundary 2 S) s = T.edgeSet e := by
  have hsub := (isBoundaryEdge_iff_subset_boundary T e).1 he
  refine Subset.antisymm ?_
    ((T.isConnected_edgeSet e).isPreconnected.subset_connectedComponentIn hs hsub)
  have := T.finite_edges
  let R : Set S := ⋃ e' : {e' : E // T.IsBoundaryEdge e' ∧ e' ≠ e}, T.edgeSet e'
  have hR : IsClosed R := isClosed_iUnion_of_finite fun e' => T.isClosed_edgeSet e'
  have hcover : connectedComponentIn (TopManifold.boundary 2 S) s ⊆ T.edgeSet e ∪ R := by
    intro x hx
    have hx' := connectedComponentIn_subset _ _ hx
    rw [T.topBoundary_eq_iUnion_edgeSet] at hx'
    obtain ⟨e', he'⟩ := mem_iUnion.1 hx'
    by_cases h : e'.1 = e
    · exact Or.inl (h ▸ he')
    · exact Or.inr (mem_iUnion.2 ⟨⟨e'.1, e'.2, h⟩, he'⟩)
  have hdisj : Disjoint (T.edgeSet e) R :=
    disjoint_iUnion_right.2 fun e' => T.edgeSet_disjoint fun h => e'.2.2 h.symm
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    (T.edgeSet e) R (T.isClosed_edgeSet e) hR hcover
    (by rw [hdisj.inter_eq, inter_empty])).resolve_right fun h => ?_
  exact disjoint_left.1 hdisj hs (h (mem_connectedComponentIn (hsub hs)))

/-- **Each boundary arc is an edge.**  The connected component of the boundary through a point of
the boundary is the set of points of exactly one edge, a boundary edge. -/
theorem existsUnique_edgeSet_eq_connectedComponentIn {s : S} (hs : s ∈ TopManifold.boundary 2 S) :
    ∃! e : E, T.edgeSet e = connectedComponentIn (TopManifold.boundary 2 S) s := by
  have hs' := hs
  rw [T.topBoundary_eq_iUnion_edgeSet] at hs'
  obtain ⟨e, he⟩ := mem_iUnion.1 hs'
  have h := connectedComponentIn_boundary_eq_edgeSet T e.2 he
  refine ⟨e, h.symm, fun e' he' => ?_⟩
  by_contra hne
  have hmem : s ∈ T.edgeSet e' := he' ▸ mem_connectedComponentIn hs
  exact disjoint_left.1 (T.edgeSet_disjoint hne) hmem he

end Checks.IdealTriangulation
