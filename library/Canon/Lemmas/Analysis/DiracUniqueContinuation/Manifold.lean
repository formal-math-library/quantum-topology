/-
Propagation of zeros on a manifold from unique continuation in coordinates.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Continuation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Unique continuation on manifolds

On a connected manifold, a condition which in coordinates around every point is the vanishing of a
solution of a first order system of Dirac type holds everywhere once it holds near one point.

## Main result

* `DiracUniqueContinuation.eventually_of_preconnected`.
-/

open Set Filter Metric Module
open scoped Topology

namespace DiracUniqueContinuation

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- If around every point of a connected manifold the condition `Z` is, in a ball in the chart,
the vanishing of a solution of a system of Dirac type, and `Z` holds near one point, then it
holds everywhere. -/
theorem eventually_of_preconnected [PreconnectedSpace M] {e : ι → E}
    (he : Submodule.span ℝ (Set.range e) = ⊤) {Z : M → Prop}
    (hloc : ∀ p : M, ∃ r > 0, ∃ (γ : ι → E → V →L[ℝ] V) (u : E → V) (f : E → ℝ),
      ball (chartAt E p p) r ⊆ (chartAt E p).target ∧
      IsDiracType γ (ball (chartAt E p p) r) ∧
      ContDiffOn ℝ 2 u (ball (chartAt E p p) r) ∧
      ContinuousOn f (ball (chartAt E p p) r) ∧
      (∀ y ∈ ball (chartAt E p p) r, ‖∑ i, γ i y (dirDeriv e u i y)‖ ≤ f y * ‖u y‖) ∧
      ∀ y ∈ ball (chartAt E p p) r, (u y = 0 ↔ Z ((chartAt E p).symm y)))
    {x₀ : M} (h0 : ∀ᶠ x in 𝓝 x₀, Z x) : ∀ x, Z x := by
  set U : Set M := {x | ∀ᶠ y in 𝓝 x, Z y}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  suffices hcl : IsClosed U by
    have huniv := IsClopen.eq_univ ⟨hcl, hU⟩ ⟨x₀, h0⟩
    exact fun x => (huniv.symm ▸ mem_univ x : x ∈ U).self_of_nhds
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨r, hr, γ, u, f, hsub, hγ, hu, hf, hle, hZ⟩ := hloc p
  set φ := chartAt E p
  set B := ball (φ p) r
  have hN : φ.source ∩ φ ⁻¹' B ∈ 𝓝 p :=
    inter_mem (φ.open_source.mem_nhds (mem_chart_source E p))
      ((φ.continuousAt (mem_chart_source E p)).preimage_mem_nhds (ball_mem_nhds _ hr))
  obtain ⟨q, ⟨hqs, hqB⟩, hqU⟩ := mem_closure_iff_nhds.1 hp _ hN
  have hq0 : ∀ᶠ y in 𝓝 (φ q), u y = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hqB,
      (φ.continuousAt_symm (φ.map_source hqs)).eventually
        (show ∀ᶠ x in 𝓝 (φ.symm (φ q)), Z x by rw [φ.left_inv hqs]; exact hqU)] with y hy hyZ
    exact (hZ y hy).2 hyZ
  have hzero := eqOn_zero hγ he isOpen_ball (convex_ball _ _).isPreconnected hu hf hle hqB hq0
  filter_upwards [hN] with x hx
  have := (hZ _ hx.2).1 (hzero hx.2)
  rwa [φ.left_inv hx.1] at this

end DiracUniqueContinuation
