/-
The triangulation of the boundary by the truncation triangles of an ideal triangulation.
-/
import Canon.Surface.PuncturedTriangulation
import Canon.ThreeDIndex.CuspTriangulation
import Canon.TopManifold.Boundary

/-!
# The cusp triangulation

An ideal triangulation of a 3-manifold with boundary is made of truncated tetrahedra.  The triangles
at which the tetrahedra are cut off lie in the boundary, and their sides are glued as the faces of
the tetrahedra are, so that they triangulate the boundary.

## Main definitions

* `ComparisonTheorems.OneCusped.CuspTriangulation T S`: the cusp triangulation of the ideal triangulation
  `T`, with its sides named by `S`.
-/

open TuraevViro

namespace ComparisonTheorems.OneCusped

/-- The **cusp triangulation** of an ideal triangulation `T` of a 3-manifold `M` with boundary, with
its sides named by `S`: the triangulation of the boundary of `M` whose triangles are the truncation
triangles of `T`, one at each vertex of each tetrahedron.  Its vertices are the ends of the edges of
`T`.

See more: purcell-hyperbolic-knot-theory p.86
Convention: the boundary tori are triangulated together; the triangles lie linearly in the truncated tetrahedra; as in `Surface.PuncturedIdealTriangulation` glued sides run in opposite directions, so the boundary is oriented. -/
structure CuspTriangulation {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (S : Type*) where
  /-- The point of the boundary at each end of an edge of `T`. -/
  vertex : T.CuspVertex → TopManifold.boundary 3 M
  /-- The triangulation of the boundary, with a triangle for each vertex of each tetrahedron. -/
  triangulation : Surface.PuncturedIdealTriangulation (TopManifold.boundary 3 M) (Set.range vertex)
    (T.Tet × Fin 4) S
  /-- The triangle of the vertex `π 0` of a tetrahedron is the one at which this vertex is cut off,
  and its corners are the ends of the edges from there to `π 1`, `π 2` and `π 3`. -/
  truncation : ∀ q : T.Tet × Fin 4, ∃ π : Equiv.Perm (Fin 4), π 0 = q.2 ∧
    (∀ x : stdSimplex ℝ (Fin 3), ∃ p : truncatedTetrahedron (T.ideal q.1),
      p.1 ∘ π = ![2 / 3, x.1 0 / 3, x.1 1 / 3, x.1 2 / 3] ∧
      triangulation.toHomeomorph (.mk triangulation.side q x) = T.homeo (Quot.mk _ ⟨q.1, p⟩)) ∧
    ∀ k : Fin 3, triangulation.toHomeomorph (.mk triangulation.side q (Surface.triangleCorner k)) =
      vertex (T.vertexAt ⟨(q.1, π 0, π k.succ), π.injective.ne k.succ_ne_zero.symm⟩)
  /-- `T` is an ideal triangulation: every vertex of every tetrahedron is cut off. -/
  isIdeal : T.IsIdeal

end ComparisonTheorems.OneCusped
