/-
Every tetrahedron of the boundary of the 5-simplex lies on two 4-simplices.
-/
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation

/-!
# Tetrahedra of the triangulated 4-sphere

In the boundary of the 5-simplex a tetrahedron, with four of the six vertices, lies on the
two 4-simplices that omit one of the other two vertices.

* `CraneYetter.natCard_cofaces_simplexBoundary`, `CraneYetter.natCard_cofaces_sphereTriangulation`:
  the count, for the boundary of the 5-simplex and for the triangulation of the 4-sphere by it.
-/

namespace CraneYetter

/-- A set of vertices lies in the 4-simplex of the boundary of the 5-simplex that omits the
vertex `a` exactly when `a` is not one of them. -/
private theorem subset_facet_iff (u : Finset (Fin 6)) (a : Fin 6) :
    a ∉ u ↔ u ⊆ (TriangulationB.simplexBoundaryB.facetEquiv 4 a).1 := by
  change a ∉ u ↔ u ⊆ Finset.univ.erase a
  constructor
  · intro ha x hx
    exact Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hx), Finset.mem_univ x⟩
  · intro h ha
    exact Finset.notMem_erase a Finset.univ (h ha)

/-- Four of the six vertices lie together on exactly two 4-simplices of the boundary of the
5-simplex: those omitting one of the other two vertices. -/
private theorem natCard_facets_of_card_eq (u : Finset (Fin 6)) (hu : u.card = 4) :
    Nat.card {s : (TriangulationB.simplexBoundaryB 4).Simplex 4 // u ⊆ s.1} = 2 := by
  rw [← Nat.card_congr ((TriangulationB.simplexBoundaryB.facetEquiv 4).subtypeEquiv
    (subset_facet_iff u))]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hu]

/-- A tetrahedron of the boundary of the 5-simplex lies on exactly two 4-simplices. -/
theorem natCard_cofaces_simplexBoundary (t : (TriangulationB.simplexBoundaryB 4).Simplex 3) :
    Nat.card {s : (TriangulationB.simplexBoundaryB 4).Simplex 4 // t.1 ⊆ s.1} = 2 :=
  natCard_facets_of_card_eq t.1 t.2.2

/-- A tetrahedron of the triangulation of the 4-sphere by the boundary of the 5-simplex lies
on exactly two 4-simplices. -/
theorem natCard_cofaces_sphereTriangulation (t : (Manifold.sphereTriangulation 4).Simplex 3) :
    Nat.card {s : (Manifold.sphereTriangulation 4).Simplex 4 // t.1 ⊆ s.1} = 2 :=
  natCard_cofaces_simplexBoundary t

end CraneYetter
