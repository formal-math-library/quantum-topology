/-
Unique continuation for the kernels of operators of Dirac type on sections.
-/
import Canon.Lemmas.Analysis.DiracSystem.SectionReadings
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Continuation

/-!
# Unique continuation on sections

On a connected closed manifold a smooth section killed by an operator of Dirac type vanishes
identically if it vanishes near one point.

## Main result

* `DiracSystem.SectionCharts.eq_zero_of_eventually_eq_zero`.
-/

open MeasureTheory Module Set Filter
open scoped RealInnerProductSpace ContDiff Manifold Topology

noncomputable section

namespace DiracSystem.SectionCharts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (X : SectionCharts I M W F) (μ : Measure E) [μ.IsAddHaarMeasure]
  {ι : Type*} [Fintype ι] {bas : Basis ι ℝ E}

/-- **Unique continuation.**  A section killed by an operator of Dirac type on a connected closed
manifold vanishes if it vanishes near one point. -/
theorem eq_zero_of_eventually_eq_zero [PreconnectedSpace M] :
    letI := X.normedAddCommGroup μ
    letI := X.innerProductSpace μ
    ∀ {T : End ℝ X.SmoothSection} {a : chartIndex I M → ι → E → F →L[ℝ] F}
      {a₀ : chartIndex I M → E → F →L[ℝ] F} (_ : (X.readings μ).IsDirac bas T a a₀)
      {w : X.SmoothSection}, T w = 0 → ∀ {x₀ : M}, (∀ᶠ x in 𝓝 x₀, w.1 x = 0) → w = 0 := by
  intro T a a₀ h w hw x₀ h0
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  set U : Set M := {x | ∀ᶠ y in 𝓝 x, w.1 y = 0}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  suffices hcl : IsClosed U by
    have huniv := IsClopen.eq_univ ⟨hcl, hU⟩ ⟨x₀, h0⟩
    exact Subtype.ext (funext fun x => (huniv.symm ▸ mem_univ x : x ∈ U).self_of_nhds)
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨c, hc, hcp⟩ : ∃ c ∈ chartIndex I M, (Manifold.chartPartition I M).1 c p ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [sum_chartPartition p]; exact one_ne_zero)
  have hps : p ∈ (extChartAt I c).source := tsupport_chartPartition c (subset_tsupport _ hcp)
  set φ := extChartAt I c
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    ((isOpen_extChartAt_target (I := I) c).mem_nhds (φ.map_source hps))
  set B := Metric.ball (φ p) r
  have hN : φ.source ∩ φ ⁻¹' B ∈ 𝓝 p :=
    inter_mem ((isOpen_extChartAt_source (I := I) c).mem_nhds hps)
      ((continuousAt_extChartAt' (I := I) hps).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  obtain ⟨q, ⟨hqs, hqB⟩, hqU⟩ := mem_closure_iff_nhds.1 hp _ hN
  set u : E → F := X.reading c w.1
  have hu : ContDiffOn ℝ ∞ u B := (w.2.2 c).mono hsub
  have hq0 : ∀ᶠ y in 𝓝 (φ q), u y = 0 := by
    have hφ : φ.symm (φ q) = q := φ.left_inv hqs
    have hev : ∀ᶠ z in 𝓝 (φ q), w.1 (φ.symm z) = 0 :=
      (continuousAt_extChartAt_symm'' (I := I) (φ.map_source hqs)).eventually
        (show ∀ᶠ x in 𝓝 (φ.symm (φ q)), w.1 x = 0 by rw [hφ]; exact hqU)
    filter_upwards [hev] with y hy
    show X.coord c _ (w.1 (φ.symm y)) = 0
    rw [hy, map_zero]
  obtain ⟨g, -, hag, hpos⟩ := h.exists_gram ⟨c, hc⟩
  have hγ : DiracUniqueContinuation.IsDiracType (a ⟨c, hc⟩) B := by
    refine ⟨fun i => ((h.contDiffOn_symbol ⟨c, hc⟩ i).mono hsub).of_le (by simp),
      fun y hy ξ hξ => ?_⟩
    rcases subsingleton_or_nontrivial F with hF | hF
    · exact ⟨1, one_pos, fun v => by simp [Subsingleton.elim v 0]⟩
    set σ := ∑ i, ∑ j, ξ i * ξ j * g i j y
    have hn : ∀ v, ‖DiracUniqueContinuation.symbol (a ⟨c, hc⟩) ξ y v‖ ^ 2 = σ * ‖v‖ ^ 2 := by
      intro v
      have h2 : ∀ i j, ⟪a ⟨c, hc⟩ i y v, a ⟨c, hc⟩ j y v⟫ = g i j y * ‖v‖ ^ 2 := fun i j => by
        have h1 := hag i j y (hsub hy) v v
        rw [real_inner_comm (a ⟨c, hc⟩ i y v), real_inner_self_eq_norm_sq] at h1
        linarith
      rw [← real_inner_self_eq_norm_sq, DiracUniqueContinuation.symbol_apply]
      simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right, h2, σ,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    obtain ⟨v₀, hv₀⟩ := exists_norm_eq F zero_le_one
    have hσ : 0 < σ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
      have hp := hpos y (hsub hy) (fun k => ξ k • v₀) fun hz => hi (by
        have hz' : ξ i • v₀ = 0 := congrFun hz i
        exact (smul_eq_zero.1 hz').resolve_right fun h0 => by simp [h0] at hv₀)
      simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv₀,
        one_pow, mul_one] at hp
      refine hp.trans_eq ?_
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine ⟨Real.sqrt σ, Real.sqrt_pos.2 hσ, fun v => ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg (DiracUniqueContinuation.symbol _ ξ y v)), hn,
      Real.sqrt_mul hσ.le, Real.sqrt_sq (norm_nonneg v)]
  have hle : ∀ y ∈ B,
      ‖∑ i, a ⟨c, hc⟩ i y (DiracUniqueContinuation.dirDeriv (fun i => bas i) u i y)‖ ≤
        ‖a₀ ⟨c, hc⟩ y‖ * ‖u y‖ := fun y hy => by
    have h1 := h.read_apply ⟨c, hc⟩ w y (hsub hy)
    rw [hw, map_zero, Pi.zero_apply] at h1
    have h2 : ∑ i, a ⟨c, hc⟩ i y (DiracUniqueContinuation.dirDeriv (fun i => bas i) u i y) =
        -(a₀ ⟨c, hc⟩ y (u y)) := eq_neg_of_add_eq_zero_left h1.symm
    rw [h2, norm_neg]
    exact ContinuousLinearMap.le_opNorm _ _
  have hzero := DiracUniqueContinuation.eqOn_zero hγ bas.span_eq Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (hu.of_le (WithTop.coe_le_coe.2 le_top))
    ((h.contDiffOn_zeroOrder ⟨c, hc⟩).continuousOn.norm.mono hsub) hle hqB hq0
  filter_upwards [hN] with x hx
  have h1 : X.coord c x (w.1 x) = 0 := by
    have := hzero hx.2
    simp only [u, reading, Pi.zero_apply] at this
    rwa [φ.left_inv hx.1] at this
  rw [← X.vector_coord c x hx.1 _ (w.2.1 x), h1, map_zero]

end DiracSystem.SectionCharts
