/-
Isolated points of a continuous curve are removable.
-/
import Canon.Lemmas.FloerAnalysis.REG.Removal.Plane
import Canon.Lemmas.BareCurves.EquationCharts

/-!
# Removable points

A continuous map of a surface that is holomorphic at all but finitely many interior points is
holomorphic at each interior point, for a structure that depends on the point of the surface.  No
bound of the energy is needed.

## Main results

* `BareCurves.isHolomorphicAt_of_forall_notMem`.
-/

open Filter FloerAnalysis Manifold Metric Set Topology
open scoped ContDiff

namespace BareCurves

/-- **Isolated points are removable.**  See the description of the file. -/
theorem isHolomorphicAt_of_forall_notMem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
    {J' : S → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {v : S → X}
    (hv : Continuous v)
    (hJ : ∀ p x, (J' p x).comp (J' p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hJ' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : S × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2))
    {P : Finset S} (h : ∀ p ∈ (𝓡∂ 2).interior S, p ∉ P → IsHolomorphicAt v J' p) {p : S}
    (hp : p ∈ (𝓡∂ 2).interior S) : IsHolomorphicAt v J' p := by
  have hc := chart_mem_atlas (EuclideanHalfSpace 2) p
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (v p)
  set c := chartAt (EuclideanHalfSpace 2) p
  set e := chartAt E (v p)
  obtain ⟨z₀, hz₀, hpz⟩ := exists_edgePoint_eq (mem_chart_source (EuclideanHalfSpace 2) p)
  have h0 : 0 < z₀.1 := (edgePoint_mem_interior_iff hc hz₀).1 (hpz ▸ hp)
  have hes : v (edgePoint c z₀) ∈ e.source := hpz ▸ mem_chart_source E (v p)
  -- a small disc
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, ∀ z ∈ closedBall z₀ r, z ∈ edgeDomain c ∧ 0 < z.1 ∧
      v (edgePoint c z) ∈ e.source ∧ (z ≠ z₀ → edgePoint c z ∉ P) := by
    refine nhds_basis_closedBall.eventually_iff.1 ?_
    have hcont := continuousAt_edgePoint hz₀
    have hP : ∀ᶠ q in 𝓝 (edgePoint c z₀), q ∉ (P : Set S) \ {edgePoint c z₀} :=
      (P.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [edgeDomain_mem_nhds hz₀ h0, continuous_fst.continuousAt.eventually_const_lt h0,
      (hv.continuousAt.comp hcont).preimage_mem_nhds (e.open_source.mem_nhds hes),
      hcont.eventually hP] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, fun hne hz => h4 ⟨hz, fun h => hne (injOn_edgePoint h1 hz₀ h)⟩⟩
  rw [← hpz, isHolomorphicAt_edgePoint_iff hc he hv hJ hz₀ h0 hes]
  refine contDiffAt_of_forall_ne hr e.open_target
    ((contDiffOn_chartCoeff hc he hJ').mono (prod_mono_left fun z hz => (hrs z hz).1))
    (fun x hx w => chartCoeff_sq he hx.2 (fun w => ?_) w) (fun z hz => ?_)
    (fun z hz => e.map_source (hrs z hz).2.2.1) fun z hz hne => ?_
  · exact congrArg (fun T => T w) (hJ _ _)
  · obtain ⟨h1, -, h3, -⟩ := hrs z hz
    exact (ContinuousAt.comp (f := fun z => v (edgePoint c z)) (e.continuousAt h3)
      (hv.continuousAt.comp (continuousAt_edgePoint h1))).continuousWithinAt
  · obtain ⟨h1, h2, h3, h4⟩ := hrs z hz
    exact (isHolomorphicAt_edgePoint_iff hc he hv hJ h1 h2 h3).1
      (h _ ((edgePoint_mem_interior_iff hc h1).2 h2) (h4 hne))

end BareCurves
