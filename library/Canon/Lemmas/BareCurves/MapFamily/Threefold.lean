/-
Embedded threefolds are flat in charts.
-/
import Canon.Lemmas.BareCurves.MapFamily.Basic
import Canon.Lemmas.BareCurves.Persistence.FlatCharts

/-!
# Embedded threefolds are flat in charts

## Main result

* `BareCurves.isFlatSet_range`: **an embedded threefold is flat in charts**, with its tangent
  vectors.
-/

open Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- **Embedded threefolds are flat in charts.** -/
theorem isFlatSet_range {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {i : M → X} (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) :
    IsFlatSet (range i) fun x => {e : E | ∃ m, i m = x ∧ ∃ v, threefoldDeriv i m v = e} := by
  rintro _ ⟨m₀, rfl⟩
  let h := hi.isImmersion.isImmersionAt m₀
  obtain ⟨O, hO, hOφ⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
  have hc := FloerAnalysis.mdifferentiable_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
  have hd := FloerAnalysis.mdifferentiable_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
  have hP : Continuous fun e => (h.equiv.symm e).1 := continuous_fst.comp h.equiv.symm.continuous
  refine ⟨h.codChart, h.codChart_mem_maximalAtlas, h.mem_codChart_source, LinearMap.range
    (h.equiv.toContinuousLinearMap.comp (.inl ℝ (EuclideanSpace ℝ (Fin 3)) _)).toLinearMap, ?_⟩
  have hp₀ : (h.equiv.symm (h.codChart (i m₀))).1 ∈ h.domChart.target := by
    rw [codChart_apply h h.mem_domChart_source, h.equiv.symm_apply_apply]
    exact h.domChart.map_source h.mem_domChart_source
  filter_upwards [h.codChart.open_source.mem_nhds h.mem_codChart_source,
    hO.mem_nhds (hOφ.ge h.mem_domChart_source),
    (hP.continuousAt.comp (h.codChart.continuousAt h.mem_codChart_source)).preimage_mem_nhds
      (h.domChart.open_target.mem_nhds hp₀)] with y hy hyO hyt
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨m, rfl⟩
    refine ⟨h.domChart m - h.domChart m₀, ?_⟩
    rw [codChart_apply h (hOφ.le hyO), codChart_apply h h.mem_domChart_source, ← map_sub]
    simp
  · rintro ⟨w, hw⟩
    have h1 : h.codChart y = h.equiv (h.domChart m₀ + w, 0) := by
      rw [← sub_add_cancel (h.codChart y) (h.codChart (i m₀)), ← hw,
        codChart_apply h h.mem_domChart_source]
      exact (map_add h.equiv (w, 0) (h.domChart m₀, 0)).symm.trans (by simp [add_comm])
    have h2 : h.domChart m₀ + w ∈ h.domChart.target := by
      have h3 : (h.equiv.symm (h.codChart y)).1 ∈ h.domChart.target := hyt
      rwa [h1, h.equiv.symm_apply_apply] at h3
    have h4 := codChart_apply h (h.domChart.map_target h2)
    rw [h.domChart.right_inv h2, ← h1] at h4
    exact ⟨_, h.codChart.injOn (h.source_subset_preimage_source (h.domChart.map_target h2)) hy h4⟩
  · rintro ⟨m, rfl⟩ e
    have hm : m ∈ h.domChart.source := hOφ.le hyO
    constructor
    · rintro ⟨m', hm', v, rfl⟩
      obtain rfl := hi.isEmbedding.injective hm'
      rw [threefoldDeriv_eq_chartField h hm, mfderiv_chartField h.codChart_mem_maximalAtlas hy]
      exact ⟨_, rfl⟩
    · rintro ⟨w, hw⟩
      obtain ⟨v, rfl⟩ := hd.mfderiv_surjective hm w
      refine ⟨m, rfl, v, hc.mfderiv_injective hy ?_⟩
      exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h.codChart (i m))
        (threefoldDeriv_eq_chartField h hm v)).trans
          ((mfderiv_chartField h.codChart_mem_maximalAtlas hy _).trans hw)

end BareCurves
