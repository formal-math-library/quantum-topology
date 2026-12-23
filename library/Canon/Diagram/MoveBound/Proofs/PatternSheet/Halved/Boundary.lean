/-
The boundary of the exterior of a grid diagram, as the pieces of a sheet need it.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinManifold
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinSphere
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Rim
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface

/-!
# Triangles and boundary of the exterior

With at least three columns the exterior is a triangulated manifold, so its triangles are its faces
with three vertices, the boundary triangles are those over the arcs, and an edge over the arcs is
on the boundary.

## Main results

* `LowDimensionalTopology.GridJoin.mem_triangles_exterior`, `isBoundaryTriangle_exterior_iff_arcs`,
  `isBoundaryEdge_exterior`.

This file contains auxiliary lemmas only.
-/

open Canon Canon.TetraComplex Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n}

/-- The triangles of the exterior are its faces with three vertices. -/
theorem mem_triangles_exterior (hn : 3 ≤ n) (F : Finset (Fin (exterior G).numVertices)) :
    F ∈ (exterior G).tetraComplex.triangles ↔ F ∈ (exterior G).complex.faces ∧ F.card = 3 := by
  obtain ⟨e⟩ := nonempty_homeomorph_joinSpace (n := n) hn
  exact Triangulation.mem_triangles_iff (isPLManifoldSet_exterior G e.symm)

/-- The boundary triangles of the exterior are those over the arcs. -/
theorem isBoundaryTriangle_exterior_iff_arcs (hn : 3 ≤ n)
    (F : Finset (Fin (exterior G).numVertices)) :
    (exterior G).tetraComplex.IsBoundaryTriangle F ↔
      F ∈ (exterior G).tetraComplex.triangles ∧ ∀ v ∈ F, (vertexPair G v).1.Nonempty := by
  obtain ⟨e⟩ := nonempty_homeomorph_joinSpace (n := n) hn
  exact isBoundaryTriangle_exterior_iff G e.symm

/-- An edge over the arcs is on the boundary. -/
theorem isBoundaryEdge_exterior (hn : 3 ≤ n) {s : Finset (Fin (exterior G).numVertices)}
    (hs : s ∈ (exterior G).tetraComplex.edges) (ha : ∀ v ∈ s, (vertexPair G v).1.Nonempty) :
    (exterior G).tetraComplex.IsBoundaryEdge s := by
  obtain ⟨e⟩ := nonempty_homeomorph_joinSpace (n := n) hn
  have hX := isPLManifoldSet_exterior G e.symm
  obtain ⟨t, ht, hst, h2⟩ := (exterior G).tetraComplex.mem_edges.1 hs
  have hsf := Triangulation.mem_faces_of_subset_tet ht hst (card_pos.1 (by omega))
  obtain ⟨x, hx⟩ := openFace_nonempty (s := s.map unitVertex)
    (((exterior G).complex.isRelLowerSet_faces hsf).1.map)
  have hxs : x ∈ closedSimplex s := convexHull_map_unitVertex s ▸ openFace_subset_convexHull _ hx
  have hxb : x ∈ plBoundary 3 (exterior G).geometricComplex.space :=
    (mem_plBoundary_exterior G e.symm).2 ⟨Set.mem_biUnion hsf hxs,
      fun v hv => ha v (by_contra fun h => hv (hxs.2 v h))⟩
  obtain ⟨F, hF, hsF⟩ := Triangulation.exists_isBoundaryTriangle_superset hX hsf hx hxb
  exact ⟨F, mem_filter.2 ⟨hF.1, hsF⟩, hF⟩

end LowDimensionalTopology.GridJoin
