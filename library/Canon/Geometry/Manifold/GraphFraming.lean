/-
Regular neighbourhoods of graphs in surfaces.
-/
import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Framings of a graph in a surface

A graph `Γ` embedded in a surface has a framing `ν(Γ)`, its regular neighbourhood: the
`ε`-neighbourhood of `Γ` for any `ε` below a bound `ε₀`, under which all these neighbourhoods
are diffeomorphic to each other.  `ManifoldGraph.IsRegularNeighborhood Γ N` says that `N` is
such a neighbourhood of the graph `Γ`.
-/

open scoped Manifold ContDiff
open Bundle Set Metric TopologicalSpace

namespace ManifoldGraph

/-- The set `N` is a framing of the graph `Γ` in the surface `F`, that is, a regular
neighbourhood of `Γ`: `F` has dimension two, there is `ε₀ > 0` such that the `ε`-neighbourhoods
of `Γ` with `0 < ε < ε₀` are all diffeomorphic to each other, as open submanifolds of `F`, and
`N` is one of these neighbourhoods.  The `ε`-neighbourhood of `Γ` is the set of the points of
`F` at distance less than `ε` from the points of `Γ`.

Convention: the source leaves the distance unnamed; here `F` carries a Riemannian metric and the `ε`-neighbourhood is the open one for its distance. In a manifold that is no surface nothing is a framing. Graphs are finite, as `ManifoldGraph` is.

See more: sikora-westbury-confluence p.15
See more: sikora-westbury-confluence p.15 -/
def IsRegularNeighborhood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [EMetricSpace F]
    [ChartedSpace H F] [IsManifold I ∞ F] [RiemannianBundle (fun x : F => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : F => TangentSpace I x)]
    [IsRiemannianManifold I F] (Γ : ManifoldGraph I F) (N : Set F) : Prop :=
  Module.finrank ℝ E = 2 ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
    (∀ ε ∈ Ioo 0 ε₀, ∀ ε' ∈ Ioo 0 ε₀,
      Nonempty ((⟨thickening ε Γ.support, isOpen_thickening⟩ : Opens F) ≃ₘ^∞⟮I, I⟯
        (⟨thickening ε' Γ.support, isOpen_thickening⟩ : Opens F))) ∧
    ∃ ε ∈ Ioo 0 ε₀, N = thickening ε Γ.support

end ManifoldGraph
