import Canon.Bridge.Proofs.Export.Manifold.TriangulatedLinks
import Canon.Export.Manifold.SingularManifoldOfTriangulation.Statements
import Canon.Lemmas.SimplicialComplex.OnFinsupp

/-!
# Triangulated 3-manifolds without boundary are singular manifolds: proof

The other part of the library's theorem, with purity, the count at triangles and the spherical vertex links.
-/

open scoped Classical

universe u

namespace Export

/-- The polyhedron of a standard realisation, read in coordinates, is the union of the closed
faces of the standard simplex on the faces of the complex. -/
theorem coe_image_space_realization {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    (fun x : Fin n →₀ ℝ => (x : Fin n → ℝ)) '' K.realization.space =
      ⋃ t ∈ K.faces, AbstractSimplicialComplex.closedFace t := by
  ext x
  simp only [Set.mem_image, Set.mem_iUnion, exists_prop,
    Geometry.SimplicialComplex.mem_space_onFinsupp]
  constructor
  · rintro ⟨y, ⟨s, hs, h0, h1, hz⟩, rfl⟩
    exact ⟨s, hs, ⟨h0, (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hz i hi).symm.trans
      h1⟩, hz⟩
  · rintro ⟨s, hs, ⟨h0, h1⟩, hz⟩
    exact ⟨Finsupp.equivFunOnFinite.symm x, ⟨s, hs, h0,
      (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hz i hi).trans h1, hz⟩, rfl⟩

/-- Let `M` be a topological 3-manifold without boundary and `T` a triangulation of `M`: its
complex is a singular manifold, pure, with two tetrahedra at each triangle and connected closed
surfaces as vertex links.

Route: `Canon.Triangulation.isSingularManifold` of the other part of the library for the edge and triangle
links, read through `AbstractSimplicialComplex.isSingularManifold_iff_other`; purity from
`Canon.Triangulation.exists_tet_superset`, the count from `Canon.Triangulation.card_tetsAt_eq_two`,
and the vertex links from `Canon.Triangulation.exists_bijOn_sphere`, which makes each a 2-sphere. -/
theorem isSingularManifold_of_triangulation_proved {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (T : TriangulationB M) :
    T.complex.toPreAbstractSimplicialComplex.IsSingularManifold ∧
      (∀ s ∈ T.faces, ∃ t ∈ T.faces, s ⊆ t ∧ t.card = 4) ∧
      (∀ s ∈ T.faces, s.card = 3 → {t | t ∈ T.faces ∧ s ⊆ t ∧ t.card = 4}.ncard = 2) ∧
      ∀ v : Fin T.numVertices,
        ConnectedSpace ↥((fun x : Fin T.numVertices →₀ ℝ => (x : Fin T.numVertices → ℝ)) ''
          ((T.complex.toPreAbstractSimplicialComplex.link {v}).realization).space) ∧
        TopManifold.IsClosedManifold 2
          ↥((fun x : Fin T.numVertices →₀ ℝ => (x : Fin T.numVertices → ℝ)) ''
            ((T.complex.toPreAbstractSimplicialComplex.link {v}).realization).space) := by
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      Canon.manifoldInterior_eq_univ_of_chartedSpace
  have hb : Canon.manifoldBoundary 3 M = ∅ :=
    Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace
  refine ⟨isSingularManifold_complex_of_manifold T hM hb, fun s hs => ?_, fun s hs hc => ?_,
    fun v => ?_⟩
  · obtain ⟨t, ht, htc, hst⟩ := exists_tetrahedron_of_triangulation T hM hs
    exact ⟨t, ht, hst, htc⟩
  · rw [← ncard_tetrahedra_of_triangulation T hM hb hs hc]
    exact congrArg Set.ncard (Set.ext fun t => and_congr_right fun _ => and_comm)
  · rw [coe_image_space_realization]
    convert connected_closed_link_of_triangulation T hM hb v using 0

end Export
