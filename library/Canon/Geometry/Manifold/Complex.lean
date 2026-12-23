import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs


open scoped Manifold ContDiff

class ComplexManifold (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] : Prop
    extends IsManifold 𝓘(ℂ, E) ω M, T2Space M

namespace ComplexManifold

structure HolomorphicAtlas (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (M : Type*)
    [TopologicalSpace M] where
  charts : Set (OpenPartialHomeomorph M E)
  exists_mem_source : ∀ x : M, ∃ e ∈ charts, x ∈ e.source
  differentiableOn_trans : ∀ e ∈ charts, ∀ e' ∈ charts,
    DifferentiableOn ℂ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]

@[instance_reducible]
noncomputable def HolomorphicAtlas.toChartedSpace (A : HolomorphicAtlas E M) : ChartedSpace E M
    where
  atlas := A.charts
  chartAt x := Classical.choose (A.exists_mem_source x)
  mem_chart_source x := (Classical.choose_spec (A.exists_mem_source x)).2
  chart_mem_atlas x := (Classical.choose_spec (A.exists_mem_source x)).1

end ComplexManifold
