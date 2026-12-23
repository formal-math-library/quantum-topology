import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.StateSum.SingularManifold
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.SingularManifold
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.VertexLink
import Canon.SimplicialComplex.SingularManifold
import Canon.Triangulation.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Triangulated three-manifolds without boundary, simplex by simplex

The complex of such a triangulation is a singular manifold, pure of dimension three, with two
tetrahedra at each triangle, and the realised link of each vertex is a two-sphere.

## Main results

* `Export.isSingularManifold_complex_of_manifold`
* `Export.exists_tetrahedron_of_triangulation`
* `Export.ncard_tetrahedra_of_triangulation`
* `Export.nonempty_linkHomeomorphSphere`
* `Export.connected_closed_link_of_triangulation`
-/

open Set Metric AbstractSimplicialComplex

noncomputable section

namespace Export

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M)
  (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) (hb : Canon.manifoldBoundary 3 M = ∅)

/-- A triangulation as a triangulation of the other part of the library. -/
abbrev otherTriangulation : Canon.Triangulation M :=
  ⟨T.numVertices, T.complex, T.toHomeomorph⟩

include hM hb in
/-- The complex is a singular manifold. -/
theorem isSingularManifold_complex_of_manifold :
    T.complex.toPreAbstractSimplicialComplex.IsSingularManifold :=
  T.complex.isSingularManifold_iff_other.2 ((otherTriangulation T).isSingularManifold hM hb)

include hM in
/-- Every simplex is a face of a tetrahedron. -/
theorem exists_tetrahedron_of_triangulation {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) : ∃ t ∈ T.complex.faces, t.card = 4 ∧ s ⊆ t := by
  obtain ⟨t, ht, hst⟩ := Canon.Triangulation.exists_tet_superset (T := otherTriangulation T)
    ((otherTriangulation T).isPLManifoldSet_geometricComplex hM) hs
  obtain ⟨htf, htc⟩ := (otherTriangulation T).mem_tets.1 ht
  exact ⟨t, htf, htc, hst⟩

include hM hb in
/-- A triangle is a face of exactly two tetrahedra. -/
theorem ncard_tetrahedra_of_triangulation {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) (hc : s.card = 3) :
    {t | t ∈ T.complex.faces ∧ t.card = 4 ∧ s ⊆ t}.ncard = 2 := by
  classical
  let T' := otherTriangulation T
  rw [← T'.card_tetsAt_eq_two hM hb hs hc, ← Set.ncard_coe_finset]
  refine congrArg Set.ncard (Set.ext fun t => ?_)
  simp [Canon.TetraComplex.tetsAt, T'.mem_tets, T', otherTriangulation, and_assoc]

/-- The realised link of a vertex is the set of points opposite it in the simplices at it. -/
theorem linkSpace_eq_vertexLink (v : Fin T.numVertices) :
    (⋃ t ∈ (T.complex.toPreAbstractSimplicialComplex.link {v}).faces, closedFace t) =
      Canon.PLSmoothing.vertexLink T.complex v := by
  ext y
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ⟨htne, htd, htf⟩, hy, hy0⟩
    have hvt : v ∉ t := Finset.disjoint_singleton_right.1 htd
    have ht : t ∈ T.complex.faces :=
      (T.complex.isRelLowerSet_faces htf).2 Finset.subset_union_left htne
    refine ⟨Canon.PLSmoothing.mem_geometricRealization ht hy.1 hy.2 hy0, hy0 v hvt,
      (T.complex.isRelLowerSet_faces htf).2 (fun u hu => ?_) (Finset.insert_nonempty _ _)⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · simp
    · by_contra hut
      exact (Canon.PLSmoothing.mem_positiveSupport.1 hu).ne'
        (hy0 u fun h => hut (Finset.mem_union_left _ h))
  · rintro ⟨hy, hyv, hyf⟩
    have hvp : v ∉ Canon.PLSmoothing.positiveSupport y := fun h =>
      (Canon.PLSmoothing.mem_positiveSupport.1 h).ne' hyv
    refine ⟨Canon.PLSmoothing.positiveSupport y,
      ⟨(T.complex.isRelLowerSet_faces (Canon.PLSmoothing.positiveSupport_mem_faces hy)).1,
        Finset.disjoint_singleton_right.2 hvp, ?_⟩,
      ⟨Canon.PLSmoothing.nonneg_of_mem hy, Canon.PLSmoothing.sum_eq_one_of_mem hy⟩,
      fun u hu => Canon.PLSmoothing.eq_zero_of_notMem_positiveSupport hy hu⟩
    rwa [Finset.union_comm, ← Finset.insert_eq]

include hM hb in
/-- The realised link of a vertex is a two-sphere. -/
theorem nonempty_linkHomeomorphSphere (v : Fin T.numVertices) :
    Nonempty (↥(⋃ t ∈ (T.complex.toPreAbstractSimplicialComplex.link {v}).faces, closedFace t) ≃ₜ
      ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨θ, hc, hθ⟩ := (otherTriangulation T).exists_bijOn_sphere hM hb v
  rw [← linkSpace_eq_vertexLink T v] at hc hθ
  set S := ⋃ t ∈ (T.complex.toPreAbstractSimplicialComplex.link {v}).faces, closedFace t
  have hS : IsCompact S := (Set.toFinite _).isCompact_biUnion fun t _ => by
    have h : closedFace t = stdSimplex ℝ (Fin T.numVertices) ∩ ⋂ i ∈ (↑t : Set _)ᶜ,
        {x | x i = (0 : ℝ)} := by
      ext x
      simp [closedFace]
    rw [h]
    exact (isCompact_stdSimplex ℝ (Fin T.numVertices)).inter_right
      (isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := hθ.equiv θ)
    (hc.mapsToRestrict hθ.mapsTo)⟩

include hM hb in
/-- The realised link of a vertex is a connected closed surface. -/
theorem connected_closed_link_of_triangulation (v : Fin T.numVertices) :
    ConnectedSpace
        ↥(⋃ t ∈ (T.complex.toPreAbstractSimplicialComplex.link {v}).faces, closedFace t) ∧
      TopManifold.IsClosedManifold 2
        ↥(⋃ t ∈ (T.complex.toPreAbstractSimplicialComplex.link {v}).faces, closedFace t) := by
  obtain ⟨e⟩ := nonempty_linkHomeomorphSphere T hM hb v
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  refine ⟨e.symm.surjective.connectedSpace e.symm.continuous,
    TopManifold.isClosedManifold_iff_forall_exists_chart.2
      ⟨e.symm.compactSpace, e.isEmbedding.t2Space, inferInstance, fun x => ?_⟩⟩
  exact ⟨e.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 2)) (e x)),
    mem_univ _, mem_chart_source (EuclideanSpace ℝ (Fin 2)) (e x)⟩

end Export
