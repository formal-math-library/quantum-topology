/-
Charts in which an embedded threefold is flat.
-/
import Canon.Lemmas.BareCurves.Persistence.MotionAlong

/-!
# Embedded threefolds are flat in charts

## Main result

* `BareCurves.exists_isFlatChartAt`: charts in which an embedded threefold is flat, near the points
  of a map.
-/

open Function Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {G H S : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
  [TopologicalSpace S] [ChartedSpace H S] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u : S → X} {b : S → V →L[ℝ] E} {L : Set X} {A : Set S} {K : Set V}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coordinates of the fields with constant coordinates. -/
theorem mfderiv_chartField {c : OpenPartialHomeomorph X E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {x : X} (hx : x ∈ c.source) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x (chartField (E := E) c v x) = v := by
  have h1 := (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas hc).comp_symm_deriv
    (c.map_source hx)
  rw [c.left_inv hx] at h1
  refine (congrArg (fun T : E →L[ℝ] E => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x (T v))
    (mfderivWithin_of_mem_nhds (c.open_target.mem_nhds (c.map_source hx)))).trans ?_
  exact congrArg (fun T : E →L[ℝ] E => T v) h1

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coordinates of the points of an immersed threefold. -/
theorem codChart_apply {m₀ m : M} (h : Manifold.IsImmersionAt (𝓡 3) 𝓘(ℝ, E) ∞ i m₀)
    (hm : m ∈ h.domChart.source) : h.codChart (i m) = h.equiv (h.domChart m, 0) := by
  have h2 := h.writtenInCharts (show h.domChart m ∈ (h.domChart.extend (𝓡 3)).target by
    simpa using h.domChart.map_source hm)
  simp only [comp_apply, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, h.domChart.left_inv hm] at h2
  exact h2

/-- Every chart will do away from the closed set that is mapped to the threefold. -/
theorem exists_isFlatChartAt_of_notMem (hu : Continuous u) (hA : IsClosed A) {p : S} (hp : p ∉ A) :
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, ∃ T, ∀ᶠ q in 𝓝 p, IsFlatChartAt u b L A K c T q := by
  refine ⟨chartAt E (u p), IsManifold.chart_mem_maximalAtlas _, ⊥, ?_⟩
  filter_upwards [hA.isOpen_compl.eventually_mem hp, hu.continuousAt.preimage_mem_nhds
    ((chartAt E (u p)).open_source.mem_nhds (mem_chart_source E (u p)))] with q hqA hq
  refine ⟨hq, ?_, (hA.isOpen_compl.eventually_mem hqA).mono fun p hp hpA => absurd hpA hp⟩
  filter_upwards [(continuous_fst.tendsto (u q, (0 : E))).eventually
    ((chartAt E (u p)).open_source.mem_nhds hq)] with x hx hxL hxT
  rw [(Submodule.mem_bot ℝ).1 hxT, add_zero, (chartAt E (u p)).left_inv hx]
  exact hxL

/-- An embedded threefold is flat in charts. -/
theorem exists_isFlatChartAt (hu : Continuous u) (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hA : IsClosed A) (hAi : MapsTo u A (range i))
    (hb : ∀ p ∈ A, ∀ m, i m = u p → ∀ v ∈ K, ∃ w, b p v = threefoldDeriv i m w) (p : S) :
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, ∃ T,
      ∀ᶠ q in 𝓝 p, IsFlatChartAt u b (range i) A K c T q := by
  by_cases hp : p ∈ A
  · obtain ⟨m₀, hm₀⟩ := hAi hp
    let h := hi.isImmersion.isImmersionAt m₀
    obtain ⟨O, hO, hOφ⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
    have hm₀O : i m₀ ∈ O := hOφ.ge h.mem_domChart_source
    let T : Submodule ℝ E := LinearMap.range
      (h.equiv.toContinuousLinearMap.comp (.inl ℝ (EuclideanSpace ℝ (Fin 3)) _)).toLinearMap
    refine ⟨h.codChart, h.codChart_mem_maximalAtlas, T, ?_⟩
    have hP : Continuous fun e => (h.equiv.symm e).1 := continuous_fst.comp h.equiv.symm.continuous
    have hp₀ : (h.equiv.symm (h.codChart (u p))).1 ∈ h.domChart.target := by
      rw [← hm₀, codChart_apply h h.mem_domChart_source, h.equiv.symm_apply_apply]
      exact h.domChart.map_source h.mem_domChart_source
    have hcu := h.codChart.continuousAt (hm₀ ▸ h.mem_codChart_source)
    filter_upwards [eventually_eventually_nhds.2 (hu.continuousAt.preimage_mem_nhds
      ((h.codChart.open_source.inter hO).mem_nhds (hm₀ ▸ ⟨h.mem_codChart_source, hm₀O⟩))),
      (hP.continuousAt.comp (hcu.comp hu.continuousAt)).preimage_mem_nhds
        (h.domChart.open_target.mem_nhds hp₀)] with q hq hqt
    refine ⟨hq.self_of_nhds.1, ?_, hq.mono fun p hp hpA v hv => ?_⟩
    · have h1 : ContinuousAt (fun x : X × E => h.codChart x.1 + x.2) (u q, 0) :=
        (ContinuousAt.comp (x := (u q, (0 : E))) (h.codChart.continuousAt hq.self_of_nhds.1)
          continuousAt_fst).add continuousAt_snd
      filter_upwards [(hP.continuousAt.comp h1).preimage_mem_nhds (h.domChart.open_target.mem_nhds
        (by simpa using hqt)), (continuous_fst.tendsto (u q, (0 : E))).eventually
          (hO.mem_nhds hq.self_of_nhds.2)] with ⟨x, e⟩ hx hxO hxi ⟨w, hw⟩
      obtain ⟨m, rfl⟩ := hxi
      have hm : m ∈ h.domChart.source := hOφ.le hxO
      obtain rfl : h.equiv (w, 0) = e := hw
      have h2 : h.codChart (i m) + h.equiv (w, 0) = h.equiv (h.domChart m + w, 0) := by
        rw [codChart_apply h hm, ← map_add, Prod.mk_add_mk, add_zero]
      have h3 : h.domChart m + w ∈ h.domChart.target := by
        have h4 : (h.equiv.symm (h.codChart (i m) + h.equiv (w, 0))).1 ∈ h.domChart.target := hx
        rwa [h2, h.equiv.symm_apply_apply] at h4
      have h5 := codChart_apply h (h.domChart.map_target h3)
      rw [h.domChart.right_inv h3, ← h2] at h5
      exact ⟨_, ((h.codChart.left_inv (h.source_subset_preimage_source
        (h.domChart.map_target h3))).symm.trans (congrArg _ h5))⟩
    · obtain ⟨m, hm⟩ := hAi hpA
      obtain ⟨w, hw⟩ := hb p hpA m hm v hv
      have hmφ : m ∈ h.domChart.source := hOφ.le (show i m ∈ O from hm ▸ hp.2)
      rw [hw, threefoldDeriv_eq_chartField h hmφ, hm, mfderiv_chartField h.codChart_mem_maximalAtlas
        hp.1]
      exact ⟨_, rfl⟩
  · exact exists_isFlatChartAt_of_notMem hu hA hp

end BareCurves
