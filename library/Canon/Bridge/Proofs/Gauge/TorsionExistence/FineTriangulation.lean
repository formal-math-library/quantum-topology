/-
Triangulations of closed three-manifolds with small vertex stars.
-/
import Canon.Gauge.ReidemeisterTorsion
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.SmoothSubdivision
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Fine triangulations

A finite triangulation of a metric space has a subdivision whose vertex stars lie in balls of any
given radius, by subdividing its complex into cells of small mesh.  As a closed smooth
three-manifold has a triangulation, it has triangulations with vertex stars as small as wished.

## Main results

* `Gauge.exists_fine_subdivision`: subdivisions with small vertex stars.
* `Gauge.exists_triangulationB_openStar_subset_ball`: such triangulations exist on a closed
  three-manifold.
-/

namespace Gauge

open Set Metric IsReidemeisterTorsion

open scoped Manifold ContDiff

/-- A finite triangulation of a metric space has a subdivision each of whose vertex stars lies
in a ball of a given radius. -/
theorem exists_fine_subdivision {M : Type*} [MetricSpace M] (T : Canon.Triangulation M) {δ : ℝ}
    (hδ : 0 < δ) : ∃ T' : TriangulationB M, ∀ v, ∃ x, openStarB T' {v} ⊆ ball x δ := by
  classical
  set K := T.geometricComplex
  have hK : K.faces.Finite := T.finite_faces_geometricComplex
  have hcpt : CompactSpace K.space := isCompact_iff_compactSpace.1
    (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous T.spaceHomeo.continuous) δ hδ
  obtain ⟨L₁, hL₁⟩ := Canon.exists_dist_le_of_isSignFace (Canon.isBounded_space hK)
    (show 0 < η / 3 by positivity)
  obtain ⟨L₂, hL₂⟩ := Canon.exists_isSignClosed_convexHull hK
  have hsub : Canon.IsSubdivision (Canon.signComplex (L₁ ∪ L₂) K.space) K :=
    Canon.isSubdivision_signComplex (fun t ht => (hL₂ t ht).mono Finset.subset_union_right)
      (Canon.isBounded_space hK)
  set K' := Canon.signComplex (L₁ ∪ L₂) K.space with hK'
  obtain ⟨N, C, ι, e, hC, he⟩ :=
    Canon.exists_realization_homeomorph (Canon.finite_faces_signComplex (L₁ ∪ L₂) K.space)
  set h : K'.space ≃ₜ M := (Homeomorph.setCongr hsub.space_eq).trans T.spaceHomeo with hh
  have hvs : ∀ v, ι v ∈ K'.space := fun v => by
    refine K'.vertices_subset_space ?_
    have h1 := (hC {v}).1 (C.singleton_mem v)
    rwa [Finset.map_singleton] at h1
  have key : ∀ (v : Fin N) (x : Canon.geometricRealization C), x.1 v ≠ 0 →
      dist (h (e x)) (h ⟨ι v, hvs v⟩) < δ := by
    intro v x hxv
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
    have hvmem : v ∈ s := by
      by_contra hvn
      exact hxv (hxs.2 v hvn)
    have hhull : (e x : Fin T.numVertices → ℝ) ∈ convexHull ℝ (s.map ι : Set _) := by
      rw [he, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
        rw [hxs.2 i hi, zero_smul]]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => hxs.1.1 i) ?_ fun i hi =>
        subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem ι hi))
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hxs.2 i hi).trans hxs.1.2
    refine hη' ?_
    show dist (e x : Fin T.numVertices → ℝ) (ι v) < η
    have h2 := Canon.dist_le_of_mem_signComplex (ε := η / 3)
      (fun a ha z hz => hL₁ a ha z (hz.anti Finset.subset_union_left)) ((hC s).1 hs) hhull
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem ι hvmem)))
    linarith
  refine ⟨TriangulationB.ofHomeomorph C (e.trans h), fun v => ⟨h ⟨ι v, hvs v⟩, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact mem_ball.2 (key v y (hy v (Finset.mem_singleton_self v)))

/-- **Fine triangulations.**  A closed smooth three-manifold has triangulations whose vertex
stars lie in balls of any given radius. -/
theorem exists_triangulationB_openStar_subset_ball {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {δ : ℝ}
    (hδ : 0 < δ) : ∃ T : TriangulationB M, ∀ v, ∃ x, openStarB T {v} ⊆ ball x δ := by
  obtain ⟨_, _, _, T, -, -, -, -⟩ := Canon.exists_smooth_triangulation (M := M)
  exact exists_fine_subdivision T hδ

end Gauge
