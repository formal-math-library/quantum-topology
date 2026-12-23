import Canon.Geometry.Manifold.Topological
import Mathlib.Geometry.Manifold.ChartedSpace

namespace Topology

open Set

/-- A space `M` admits a `ChartedSpace` structure over `ℝⁿ = EuclideanSpace ℝ (Fin n)` iff it is
locally modelled on `ℝⁿ`: every point `x` has an open neighbourhood `U` homeomorphic to an open
subset `V` of `ℝⁿ`.

Widths and choices. Mathlib's `ChartedSpace` is data (an atlas and a chosen chart at each point),
so the agreement is stated for its mere existence, `Nonempty (ChartedSpace …)`. Neither side asks
for the Hausdorff property, a countable basis or paracompactness: a manifold in the sense of
`IsTopologicalManifold` (Hausdorff, charts onto all of `ℝⁿ`) also carries such a structure, but
the converse needs the Hausdorff property. No compatibility of the charts is asked (that is
`HasGroupoid`). For `n = 0`, `ℝ⁰` is a point and the condition says that `M` is discrete.
Catalogue: qt-def-manifold. -/
theorem nonempty_chartedSpace_euclidean_iff {M : Type*} [TopologicalSpace M] (n : ℕ) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M) ↔
      ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  constructor
  · rintro ⟨_⟩ x
    exact ⟨(chartAt _ x).source, (chartAt _ x).open_source, mem_chart_source _ x,
      (chartAt _ x).target, (chartAt _ x).open_target, ⟨(chartAt _ x).toHomeomorphSourceTarget⟩⟩
  · intro h
    choose U hU hxU V hV f using h
    have hUn : ∀ x, Nonempty (U x) := fun x => ⟨⟨x, hxU x⟩⟩
    have hVn : ∀ x, Nonempty (V x) := fun x => ⟨(f x).some ⟨x, hxU x⟩⟩
    let c : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) := fun x => by
      haveI := hUn x
      haveI := hVn x
      exact ((IsOpenEmbedding.toOpenPartialHomeomorph _
        (hU x).isOpenEmbedding_subtypeVal).symm.transHomeomorph (f x).some).trans
          (IsOpenEmbedding.toOpenPartialHomeomorph _ (hV x).isOpenEmbedding_subtypeVal)
    refine ⟨{ atlas := range c
              chartAt := c
              mem_chart_source := fun x => ?_
              chart_mem_atlas := fun x => mem_range_self x }⟩
    simp [c, hxU x]

end Topology
