/-
Means over the slices of maps of the strip.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Concentration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Means over slices

The mean of a map of the strip over the slice at the time `t` is a continuous path.  It keeps the
ends, and along a punctured limit of uniformly bounded maps it converges locally uniformly, as
finitely many small intervals of a slice contribute little.  So the paths of means break into
chains where the paths of slices need not converge.

## Main results

* `FloerAnalysis.continuous_sliceMean`, `FloerAnalysis.tendsto_sliceMean`.
* `FloerAnalysis.IsPuncturedLimit.tendstoLocallyUniformly_sliceMean`.
-/

open Filter Set Metric MeasureTheory
open scoped Topology

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The mean of a map of the strip over the slice at the time `t`. -/
noncomputable def sliceMean (f : ℝ × ℝ → W) (t : ℝ) : W :=
  ∫ s in (0 : ℝ)..1, f (s, t)

/-- The means of maps continuous on the strip form continuous paths. -/
theorem continuous_sliceMean {f : ℝ × ℝ → W} (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ)) :
    Continuous (sliceMean f) := by
  have hg : Continuous (Function.uncurry fun t s : ℝ =>
      f ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ), t)) :=
    hf.comp_continuous (by fun_prop) fun p => ⟨(projIcc (0 : ℝ) 1 zero_le_one p.2).2, mem_univ _⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hg 0 1).congr fun t => intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  simp [projIcc_of_mem zero_le_one hs]

/-- If a slice is within `ε` of a point, so is its mean. -/
theorem dist_sliceMean_le [CompleteSpace W] {f : ℝ × ℝ → W}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ)) {t : ℝ} {p : W} {ε : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, dist (f (s, t)) p ≤ ε) : dist (sliceMean f t) p ≤ ε := by
  have hi : IntervalIntegrable (fun s => f (s, t)) volume 0 1 := by
    refine (hf.comp (by fun_prop : Continuous fun s : ℝ => (s, t)).continuousOn
      fun s hs => ⟨hs, mem_univ _⟩).intervalIntegrable_of_Icc zero_le_one
  have h1 : sliceMean f t - p = ∫ s in (0 : ℝ)..1, (f (s, t) - p) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, one_smul]
    rfl
  rw [dist_eq_norm, h1]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_).trans_eq
    (by simp : ε * |(1 : ℝ) - 0| = ε)
  rw [uIoc_of_le zero_le_one] at hs
  rw [← dist_eq_norm]
  exact h s (Ioc_subset_Icc_self hs)

/-- A uniform limit of slices is the limit of their means. -/
theorem tendsto_sliceMean [CompleteSpace W] {f : ℝ × ℝ → W}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ)) {p : W} {l : Filter ℝ}
    (h : ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, dist (f (s, t)) p < ε) :
    Tendsto (sliceMean f) l (𝓝 p) :=
  Metric.tendsto_nhds.2 fun ε hε => (h (ε / 2) (half_pos hε)).mono fun _ ht =>
    (dist_sliceMean_le hf fun s hs => (ht s hs).le).trans_lt (half_lt_self hε)

variable {f : ℕ → ℝ × ℝ → W} {q : ℝ} {B : Set (ℝ × ℝ)} {w : ℝ × ℝ → W}

/-- A punctured limit does not see the values of the limit at the points of concentration. -/
theorem IsPuncturedLimit.congr_off (h : IsPuncturedLimit f q B w) {w' : ℝ × ℝ → W}
    (heq : EqOn w w' (Icc (0 : ℝ) 1 ×ˢ univ \ B)) : IsPuncturedLimit f q B w' where
  finite := h.finite
  subset := h.subset
  tendsto := h.tendsto.congr_right heq
  tendsto_fderiv := h.tendsto_fderiv.congr_right fun _ hz =>
    Filter.EventuallyEq.fderivWithin_eq
      (eventually_of_mem (inter_mem_nhdsWithin _ (h.finite.isClosed.isOpen_compl.mem_nhds hz.2))
        fun _ hy => heq ⟨hy.1, hy.2⟩) (heq hz)
  concentrates := h.concentrates

/-- Along a punctured limit of maps with values in a ball, to a map continuous on the strip, the
means over the slices converge locally uniformly. -/
theorem IsPuncturedLimit.tendstoLocallyUniformly_sliceMean [CompleteSpace W]
    (h : IsPuncturedLimit f q B w) (hf : ∀ n, ContinuousOn (f n) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1 ×ˢ univ)) {M : ℝ}
    (hfM : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖f n z‖ ≤ M) :
    TendstoLocallyUniformly (fun n => sliceMean (f n)) (sliceMean w) atTop := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK => ?_
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨D, hD0, hD⟩ : ∃ D, 0 ≤ D ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ K, ‖w z‖ ≤ D := by
    obtain ⟨D, hD⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      (hw.mono (prod_mono subset_rfl (subset_univ _)))
    exact ⟨max D 0, le_max_right _ _, fun z hz => (hD z hz).trans (le_max_left _ _)⟩
  set s := h.finite.toFinset with hs
  set M' := max M 0 + D with hM'
  have hM'0 : 0 ≤ M' := add_nonneg (le_max_right _ _) hD0
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, 2 * δ * s.card * M' < ε / 4 := by
    refine ⟨ε / (8 * (s.card * M' + 1)), by positivity, ?_⟩
    rw [show 2 * (ε / (8 * (s.card * M' + 1))) * s.card * M' =
      ε / 4 * ((s.card * M') / (s.card * M' + 1)) by field_simp; ring]
    exact mul_lt_of_lt_one_right (by positivity)
      ((div_lt_one (by positivity)).2 (lt_add_one _))
  -- away from the intervals about the concentration the convergence is uniform
  set L : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ K \ ⋃ b ∈ s, Ioo (b.1 - δ) (b.1 + δ) ×ˢ univ with hL
  have hLc : IsCompact L := (isCompact_Icc.prod hK).diff
    (isOpen_biUnion fun b _ => isOpen_Ioo.prod isOpen_univ)
  have hLB : L ⊆ S \ B := fun z hz => ⟨⟨hz.1.1, mem_univ _⟩, fun hzB => hz.2
    (mem_iUnion₂.2 ⟨z, h.finite.mem_toFinset.2 hzB, ⟨by linarith, by linarith⟩, mem_univ _⟩)⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hLc).1 (h.tendsto.mono hLB))
    (ε / 4) (by positivity)] with n hn t ht
  set U : Set ℝ := ⋃ b ∈ s, Ioo (b.1 - δ) (b.1 + δ) with hU
  have hUm : MeasurableSet U := (isOpen_biUnion fun b _ => isOpen_Ioo).measurableSet
  have hUv : volume.real U ≤ 2 * δ * s.card := by
    refine (measureReal_biUnion_finset_le s _).trans_eq ?_
    have h2 : ∀ b ∈ s, volume.real (Ioo (b.1 - δ) (b.1 + δ)) = 2 * δ := fun b _ => by
      rw [Real.volume_real_Ioo_of_le (by linarith)]; ring
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcont : ∀ g : ℝ × ℝ → W, ContinuousOn g S →
      IntervalIntegrable (fun r => g (r, t)) volume 0 1 := fun g hg =>
    (hg.comp (by fun_prop : Continuous fun r : ℝ => (r, t)).continuousOn
      fun r hr => ⟨hr, mem_univ _⟩).intervalIntegrable_of_Icc zero_le_one
  have hUfin : volume (U ∩ Ioc (0 : ℝ) 1) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have hbound : ∀ r ∈ Ioc (0 : ℝ) 1,
      ‖w (r, t) - f n (r, t)‖ ≤ ε / 4 + U.indicator (fun _ => M') r := by
    intro r hr
    by_cases hrU : r ∈ U
    · rw [indicator_of_mem hrU]
      have h1 := hD (r, t) ⟨Ioc_subset_Icc_self hr, ht⟩
      have h2 := hfM n (r, t) ⟨Ioc_subset_Icc_self hr, mem_univ _⟩
      linarith [norm_sub_le (w (r, t)) (f n (r, t)), le_max_left M 0]
    · rw [indicator_of_notMem hrU, add_zero, ← dist_eq_norm]
      refine (hn (r, t) ⟨⟨Ioc_subset_Icc_self hr, ht⟩, fun hrt => hrU ?_⟩).le
      obtain ⟨b, hb, hb', -⟩ := mem_iUnion₂.1 hrt
      exact mem_iUnion₂.2 ⟨b, hb, hb'⟩
  have hint : IntervalIntegrable (fun r => ε / 4 + U.indicator (fun _ => M') r) volume 0 1 :=
    intervalIntegrable_const.add ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((integrableOn_const measure_Ioc_lt_top.ne).indicator hUm))
  rw [dist_eq_norm, sliceMean, sliceMean, ← intervalIntegral.integral_sub (hcont w hw)
    (hcont _ (hf n))]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ hbound) hint) ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_add
    (integrableOn_const (μ := volume) (s := Ioc (0 : ℝ) 1) (C := ε / 4) measure_Ioc_lt_top.ne)
    ((integrableOn_const (μ := volume) (s := Ioc (0 : ℝ) 1) (C := M')
      measure_Ioc_lt_top.ne).indicator hUm),
    setIntegral_const, setIntegral_indicator hUm, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Real.volume_real_Ioc_of_le zero_le_one]
  have h1 : volume.real (Ioc (0 : ℝ) 1 ∩ U) * M' ≤ 2 * δ * s.card * M' := by
    refine mul_le_mul_of_nonneg_right ((measureReal_mono inter_subset_right ?_).trans hUv) hM'0
    refine ((measure_biUnion_finset_le s _).trans_lt ?_).ne
    exact ENNReal.sum_lt_top.2 fun b _ => measure_Ioo_lt_top
  linarith

end FloerAnalysis
