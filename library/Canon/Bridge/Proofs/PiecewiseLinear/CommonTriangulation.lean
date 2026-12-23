/-
Triangulations in which given polyhedra are full subcomplexes.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Canon.TopManifold.Boundary

/-!
# Common triangulations of polyhedra

Finitely many compact polyhedra inside a compact polyhedron are full subcomplexes of one
triangulation of it. A full subcomplex is given by its carrier: the faces all of whose vertices lie
in the set cover it and no more. The boundary points of a polyhedron that is a 3-manifold form a
compact polyhedron.

## Main results

* `Canon.CommonTriangulation.exists_triangulation`.
* `Canon.CommonTriangulation.isCompactPolyhedron_boundary`.
-/

open Set Geometry Geometry.SimplicialComplex

namespace Canon.CommonTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact polyhedron has a triangulation in which each of finitely many compact polyhedra in it
is the union of the faces with all vertices in it. -/
theorem exists_triangulation {A : Set E} (hA : IsCompactPolyhedron A) {ι : Type*} [Finite ι]
    {B : ι → Set E} (hB : ∀ i, IsCompactPolyhedron (B i)) (hBA : ∀ i, B i ⊆ A) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = A ∧
      ∀ i, ⋃ s ∈ {s ∈ K.faces | ↑s ⊆ B i}, convexHull ℝ (s : Set E) = B i := by
  obtain ⟨K₀, hK₀, rfl⟩ := hA
  choose T hT hTB using hB
  obtain ⟨K, hK, hsub, -, hfull⟩ := Canon.exists_subdivision hK₀ ∅
    (S := ⋃ i, (T i).faces) (finite_iUnion hT)
  refine ⟨K, hK, hsub.space_eq, fun i => ?_⟩
  have hU : ⋃ t ∈ (T i).faces, convexHull ℝ (t : Set E) = B i := hTB i
  have hclosed : ∀ s ∈ K.faces, (↑s ⊆ B i ∨ (openFace s ∩ B i).Nonempty) →
      convexHull ℝ (s : Set E) ⊆ B i := by
    intro s hs h
    rw [← hU] at h ⊢
    exact hfull _ (subset_iUnion (fun j => (T j).faces) i) s hs h
  refine Subset.antisymm (iUnion₂_subset fun s hs => hclosed s hs.1 (.inl hs.2)) fun x hx => ?_
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (hsub.space_eq.symm ▸ hBA i hx)
  have hsB := hclosed s hs (.inr ⟨x, hxs, hx⟩)
  exact mem_biUnion (x := s) ⟨hs, (subset_convexHull ℝ _).trans hsB⟩
    (openFace_subset_convexHull s hxs)

/-- The boundary points of a polyhedron that is a 3-manifold form a compact polyhedron. -/
theorem isCompactPolyhedron_boundary {A : Set E} (hA : IsCompactPolyhedron A)
    (hM : TopManifold.IsTopologicalManifold 3 A) :
    IsCompactPolyhedron (Subtype.val '' TopManifold.boundary 3 A) := by
  obtain ⟨K, hK, rfl⟩ := hA
  have hX := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hM.toOther
  have : Subtype.val '' TopManifold.boundary 3 K.space = plBoundary 3 K.space := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mem_plBoundary_iff_mem_manifoldBoundary hX y).2 (TopManifold.boundary_subset_other hy)
    · intro hx
      have h := (mem_plBoundary_iff_mem_manifoldBoundary hX ⟨x, hx.1⟩).1 hx
      exact ⟨⟨x, hx.1⟩, hM.boundary_eq_other ▸ h, rfl⟩
  rw [this, ← biUnion_faces_plBoundary hK hX]
  exact GluingSpines.isCompactPolyhedron_biUnion_convexHull (hK.subset (Set.sep_subset _ _))

end Canon.CommonTriangulation
