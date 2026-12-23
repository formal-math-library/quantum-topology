import Canon.Geometry.Manifold.GeometricStructure.Pseudogroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

open Set

namespace Canon.Geometry.Manifold.GeometricStructure.Pseudogroup.FurtherChecks

/-- Agreement (`ChartedSpace`, forward): in a space `M` charted over `ℝⁿ`
(`EuclideanSpace ℝ (Fin n)`), every point has an open neighbourhood homeomorphic to an open
subset of `ℝⁿ`: the open pieces of `ℝⁿ` that Thurston's G-manifold is pieced together from.
The neighbourhood is the source of the preferred chart `chartAt _ x`, the open piece its target.
Width: the base library's `ChartedSpace` takes any model space `H`; here `H = ℝⁿ` as printed.
Its atlas is a chosen one, not a maximal one; no Hausdorff or countability clause is asked
(none is printed). This file re-uses `ChartedSpace` and declares nothing new for it.
Catalogue: qt-def-g-manifold. -/
theorem chartedSpace_locally_euclidean (n : ℕ) (M) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧
      Nonempty (U ≃ₜ V) :=
  ⟨(chartAt (EuclideanSpace ℝ (Fin n)) x).source,
    (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source,
    mem_chart_source (EuclideanSpace ℝ (Fin n)) x,
    (chartAt (EuclideanSpace ℝ (Fin n)) x).target,
    (chartAt (EuclideanSpace ℝ (Fin n)) x).open_target,
    ⟨(chartAt (EuclideanSpace ℝ (Fin n)) x).toHomeomorphSourceTarget⟩⟩

/-- Agreement (`ChartedSpace`, both ways): a space `M` carries a `ChartedSpace` structure over
`ℝⁿ` exactly when every point has an open neighbourhood homeomorphic to an open subset of `ℝⁿ`:
the charts of a `ChartedSpace` over `ℝⁿ` are exactly Thurston's open pieces of `ℝⁿ` being glued.
For the converse the charts are built from the given homeomorphisms, one at each point, and
the atlas is the set of these charts.
Width: as in `chartedSpace_locally_euclidean`; `M` lives in any universe.
Catalogue: qt-def-g-manifold. -/
theorem nonempty_chartedSpace_euclidean_iff (n : ℕ) (M : Type*) [TopologicalSpace M] :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M) ↔ ∀ x : M, ∃ U : Set M, IsOpen U ∧
      x ∈ U ∧ ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  constructor
  · rintro ⟨_⟩ x
    exact chartedSpace_locally_euclidean n M x
  · intro h
    choose U hU hxU V hV f using h
    have hUn : ∀ x, Nonempty (U x) := fun x => ⟨⟨x, hxU x⟩⟩
    have hVn : ∀ x, Nonempty (V x) := fun x => ⟨(f x).some ⟨x, hxU x⟩⟩
    let c : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) := fun x => by
      haveI := hUn x
      haveI := hVn x
      exact ((Topology.IsOpenEmbedding.toOpenPartialHomeomorph _
        (hU x).isOpenEmbedding_subtypeVal).symm.transHomeomorph (f x).some).trans
          (Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ (hV x).isOpenEmbedding_subtypeVal)
    refine ⟨{ atlas := range c
              chartAt := c
              mem_chart_source := fun x => ?_
              chart_mem_atlas := fun x => mem_range_self x }⟩
    simp [c, hxU x]

end Canon.Geometry.Manifold.GeometricStructure.Pseudogroup.FurtherChecks
