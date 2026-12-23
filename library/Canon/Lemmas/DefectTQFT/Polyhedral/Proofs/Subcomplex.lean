/-
Triangulations of a polyhedron in which given polyhedra are subcomplexes.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.CommonTriangulation
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Pullback

/-!
# Triangulations with given subcomplexes

A space that is homeomorphic to a polyhedron has a triangulation, affine on simplices, in which the
parts that go to given polyhedra are subcomplexes.

## Main results

* `Canon.exists_triangulation_of_polyhedra`
-/

open Set Topology AbstractSimplicialComplex Geometry.SimplicialComplex

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A space `X` that is homeomorphic to a compact polyhedron has a triangulation that is affine on
simplices, in which each of finitely many given compact polyhedra is a subcomplex. -/
theorem exists_triangulation_of_polyhedra {A : Set E} (hA : IsCompactPolyhedron A) {ι : Type*}
    [Finite ι] {B : ι → Set E} (hB : ∀ i, IsCompactPolyhedron (B i)) (hBA : ∀ i, B i ⊆ A)
    {X : Type*} [TopologicalSpace X] (e : X ≃ₜ A) :
    ∃ (T : TriangulationB X) (p : Fin T.numVertices → E),
      (∀ y : T.complex.stdRealization,
        (e (T.toHomeomorph y) : E) = Fintype.linearCombination ℝ p y.1) ∧
      ∀ i, ∀ s ∈ T.faces, ∀ y ∈ openSimplex s, Fintype.linearCombination ℝ p y ∈ B i →
        ∀ z ∈ closedFace s, Fintype.linearCombination ℝ p z ∈ B i := by
  classical
  obtain ⟨K, hK, rfl, hKB⟩ := CommonTriangulation.exists_triangulation hA hB hBA
  obtain ⟨T, p, hp, hface, hT⟩ :=
    FurtherTheory.SmoothTriangulation.exists_triangulation_of_complex K hK e.symm
  refine ⟨T, p, fun y => ?_, fun i s hs y hy hyB z hz => ?_⟩
  · obtain ⟨h, hy⟩ := hT y
    rw [hy, e.apply_symm_apply]
  -- the simplex is a face of one with vertices in the given polyhedron
  obtain ⟨t', ⟨ht', htB⟩, hyt'⟩ := mem_iUnion₂.1 ((hKB i).ge hyB)
  obtain ⟨t, ht, hst⟩ := hface s hs
  have hmem {u : Finset (Fin T.numVertices)} {y : Fin T.numVertices → ℝ} (hy : y ∈ closedFace u) :
      Fintype.linearCombination ℝ p y ∈ convexHull ℝ (p '' (u : Set (Fin T.numVertices))) := by
    rw [← TriangulationB.linearCombination_image_closedFace]
    exact mem_image_of_mem _ hy
  have hys := openSimplex_subset_closedFace s hy
  have hsub : (t : Set E) ∩ t' ⊆ p '' (s.filter fun j => p j ∈ t') := by
    rw [← hst]
    rintro _ ⟨⟨j, hj, rfl⟩, hjt⟩
    exact ⟨j, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hj, hjt⟩), rfl⟩
  have hint := convexHull_mono hsub (K.inter_subset_convexHull ht ht' ⟨hst ▸ hmem hys, hyt'⟩)
  rw [← TriangulationB.linearCombination_image_closedFace] at hint
  obtain ⟨y', hy', hyy⟩ := hint
  have hyy' := TriangulationB.injOn_linearCombination_closedFace p s (hp s hs)
    (closedFace_mono (Finset.filter_subset _ s) hy') hys hyy
  have hst' : p '' s ⊆ t' := by
    rintro _ ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.1 (mem_of_mem_closedFace_of_ne_zero (hyy' ▸ hy')
      (hy.2.1 j hj).ne')).2
  exact (hKB i).le (mem_biUnion (x := t') ⟨ht', htB⟩ (convexHull_mono hst' (hmem hz)))

end Canon
