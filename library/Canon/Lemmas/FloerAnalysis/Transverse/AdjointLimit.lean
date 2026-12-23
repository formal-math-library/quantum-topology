/-
Solutions of a linear equation inside the strip are weak solutions up to the edges.
-/
import Canon.Lemmas.FloerAnalysis.TR.Augmented
import Canon.Lemmas.FloerAnalysis.Transverse.AdjointTest

/-!
# Solutions inside the strip

A square-integrable solution of a linear equation inside the strip that is real on the edges in the
weak sense is orthogonal to the values of the adjoint operator.

## Main result

* `FloerAnalysis.Transverse.IsAdjointTest.integral_eq_zero`
-/

open Filter HeegaardFloer MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Transverse

/-- Cut-offs near the edges of the strip. -/
private theorem exists_cutoff : ∃ M : ℝ, 0 ≤ M ∧ ∀ δ ∈ Ioc (0 : ℝ) (1 / 4), ∃ χ : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ s, |χ s| ≤ 1) ∧ (∀ s ∉ Ioo δ (1 - δ), χ s = 0) ∧
    (∀ s ∈ Icc (2 * δ) (1 - 2 * δ), χ s = 1) ∧ (∀ s, |deriv χ s| ≤ M / δ) ∧
    ∀ s ∉ Icc δ (2 * δ) ∪ Icc (1 - 2 * δ) (1 - δ), deriv χ s = 0 := by
  have h1 (x : ℝ) (hx : x ∉ Icc 0 1) : deriv Real.smoothTransition x = 0 := by
    obtain h1 | h1 := not_and_or.1 hx
    · have h2 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (not_le.1 h1)] with y hy
          using Real.smoothTransition.zero_of_nonpos hy.le
      rw [h2.deriv_eq, deriv_const]
    · have h2 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [lt_mem_nhds (not_le.1 h1)] with y hy
          using Real.smoothTransition.one_of_one_le hy.le
      rw [h2.deriv_eq, deriv_const]
  obtain ⟨M, hM⟩ := (Real.smoothTransition.contDiff.continuous_deriv_one
    ).bounded_above_of_compact_support (.intro isCompact_Icc h1)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨2 * M, by positivity, fun δ hδ => ⟨fun s => Real.smoothTransition (s / δ - 1) -
    Real.smoothTransition ((s - 1) / δ + 2), ?_, fun s => ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const δ).sub contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp
        (((contDiff_id.sub contDiff_const).div_const δ).add contDiff_const))
  · have h2 := Real.smoothTransition.nonneg (s / δ - 1)
    have h3 := Real.smoothTransition.le_one (s / δ - 1)
    have h4 := Real.smoothTransition.nonneg ((s - 1) / δ + 2)
    have h5 := Real.smoothTransition.le_one ((s - 1) / δ + 2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · beta_reduce
    obtain h2 | h2 := not_and_or.1 hs
    · rw [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos, sub_zero]
      · rw [← le_neg_iff_add_nonpos_right, div_le_iff₀ hδ.1]
        linarith [hδ.2]
      · rw [sub_nonpos, div_le_one hδ.1]
        linarith
    · rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, sub_self]
      · rw [← sub_le_iff_le_add, le_div_iff₀ hδ.1]
        linarith
      · rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
        linarith [hδ.2]
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos, sub_zero]
    · rw [← le_neg_iff_add_nonpos_right, div_le_iff₀ hδ.1]
      linarith [hs.2]
    · rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
      linarith [hs.1]
  · have h2 (x : ℝ) := (Real.smoothTransition.contDiffAt (x := x) (n := 1)).differentiableAt
      (by simp) |>.hasDerivAt
    have h3 (s : ℝ) := ((h2 (s / δ - 1)).comp s (((hasDerivAt_id s).div_const δ).sub_const 1)).sub
      ((h2 ((s - 1) / δ + 2)).comp s ((((hasDerivAt_id s).sub_const 1).div_const δ).add_const 2))
    have h4 (s : ℝ) : deriv (fun s => Real.smoothTransition (s / δ - 1) -
        Real.smoothTransition ((s - 1) / δ + 2)) s = (deriv Real.smoothTransition (s / δ - 1) -
          deriv Real.smoothTransition ((s - 1) / δ + 2)) / δ :=
      (h3 s).deriv.trans (by ring)
    refine ⟨fun s => ?_, fun s hs => ?_⟩
    · rw [h4, abs_div, abs_of_pos hδ.1]
      refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hδ.1.le
      linarith [hM (s / δ - 1), hM ((s - 1) / δ + 2), Real.norm_eq_abs (deriv
        Real.smoothTransition (s / δ - 1)), Real.norm_eq_abs (deriv Real.smoothTransition
          ((s - 1) / δ + 2))]
    · rw [h4, h1, h1, sub_zero, zero_div]
      · refine fun h => hs (.inr ⟨?_, ?_⟩)
        · linarith [(le_div_iff₀ hδ.1).1 (neg_le_iff_add_nonneg.2 h.1)]
        · linarith [(div_le_iff₀ hδ.1).1 (le_sub_iff_add_le.2 h.2)]
      · refine fun h => hs (.inl ⟨?_, ?_⟩)
        · exact (one_le_div₀ hδ.1).1 (sub_nonneg.1 h.1)
        · linarith [(div_le_iff₀ hδ.1).1 (sub_le_iff_le_add.1 h.2)]

/-- **Solutions inside the strip are weak solutions** up to the edges, if they are real on the edges
in the weak sense. -/
theorem IsAdjointTest.integral_eq_zero {d : ℕ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} (hD : ∀ η, ∀ q ∈ openStrip,
      D η q = fderiv ℝ η q (1, 0) + A q (fderiv ℝ η q (0, 1)) + B q (η q))
    {w g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ} (hw : IsAdjointTest D w g) {η : ℝ × ℝ → Fin d → ℂ}
    (hη : ContDiffOn ℝ ∞ η openStrip) (hη2 : MemLp η 2 (volume.restrict strip))
    (h0 : ∀ q ∈ openStrip, D η q = 0)
    (h1 : Tendsto (fun s => ∫ t, w (s, t) (η (s, t))) (𝓝[>] 0) (𝓝 0))
    (h2 : Tendsto (fun s => ∫ t, w (s, t) (η (s, t))) (𝓝[<] 1) (𝓝 0)) :
    ∫ q in strip, g q (η q) = 0 := by
  obtain ⟨T, hT, hwT⟩ : ∃ T : ℝ, 0 < T ∧ ∀ q ∈ tsupport w, |q.2| ≤ T := by
    obtain ⟨T, hT, h3⟩ := hw.hasCompactSupport.isCompact.isBounded.subset_closedBall_lt 0 0
    exact ⟨T, hT, fun q hq => (norm_snd_le q).trans (mem_closedBall_zero_iff.1 (h3 hq))⟩
  have hwT' {s t : ℝ} (ht : T < |t|) : w (s, t) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht.not_ge (hwT _ h)
  have hres : volume.restrict openStrip = volume.restrict strip :=
    FloerAnalysis.restrict_openStrip
  set m : ℝ → ℝ := fun s => ∫ t, w (s, t) (η (s, t)) with hm
  obtain ⟨M, hM, hχ⟩ := exists_cutoff
  -- the equation for the field, cut off near the edges
  have key (δ : ℝ) (hδ : δ ∈ Ioc 0 (1 / 4)) : ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀ s, |χ s| ≤ 1) ∧
      (∀ s ∈ Icc (2 * δ) (1 - 2 * δ), χ s = 1) ∧ ∀ ε, (∀ s ∈ Icc δ (2 * δ), |m s| ≤ ε) →
      (∀ s ∈ Icc (1 - 2 * δ) (1 - δ), |m s| ≤ ε) →
        |∫ q in strip, χ q.1 * g q (η q)| ≤ 2 * M * ε := by
    obtain ⟨χ, hχs, hχ1, hχ0, hχe, hχd, hχd0⟩ := hχ δ hδ
    refine ⟨χ, hχs.continuous, hχ1, hχe, fun ε h3 h4 => ?_⟩
    set K' : Set ℝ := Icc δ (2 * δ) ∪ Icc (1 - 2 * δ) (1 - δ)
    have hK'c : IsClosed K' := isClosed_Icc.union isClosed_Icc
    have hK's {q : ℝ × ℝ} (hq : q ∉ openStrip) : q.1 ∉ K' := fun h => hq ⟨h.elim
      (fun h => ⟨hδ.1.trans_le h.1, by linarith [h.2, hδ.2]⟩)
        fun h => ⟨by linarith [h.1, hδ.2], by linarith [h.2, hδ.1]⟩, mem_univ _⟩
    set ψ : ContDiffBump (0 : ℝ) := ⟨T + 1, T + 2, by positivity, by linarith⟩
    set ζ : ℝ × ℝ → Fin d → ℂ := fun q => (χ q.1 * ψ q.2) • η q with hζ
    set K : Set (ℝ × ℝ) := Icc δ (1 - δ) ×ˢ Icc (-(T + 2)) (T + 2)
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hKs : K ⊆ openStrip := prod_mono (Icc_subset_Ioo hδ.1 (by linarith [hδ.1])) (subset_univ _)
    have hζ0 (q) (hq : q ∉ K) : ζ q = 0 := by
      obtain h5 | h5 := not_and_or.1 hq
      · simp [hζ, hχ0 q.1 fun h => h5 (Ioo_subset_Icc_self h)]
      · have h6 : ψ q.2 = 0 := ψ.zero_of_le_dist (by
          rw [Real.dist_0_eq_abs]
          exact (not_le.1 fun h => h5 (abs_le.1 h)).le)
        simp [hζ, h6]
    have hζs : ContDiff ℝ ∞ ζ := contDiff_iff_contDiffAt.2 fun q => by
      by_cases hq : q ∈ openStrip
      · exact ((hχs.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)).contDiffAt.smul
          (hη.contDiffAt (isOpen_openStrip.mem_nhds hq))
      · exact contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) (eventually_of_mem
          (hK.isClosed.isOpen_compl.mem_nhds fun h => hq (hKs h)) hζ0)
    have h5 := hw.integral_eq ζ hζs (.intro hK hζ0) ((closure_minimal (fun q (hq : ζ q ≠ 0) =>
      by_contra fun h => hq (hζ0 q h)) hK.isClosed).trans hKs)
    have h6 : ∫ q in strip, w q (D ζ q) = ∫ s, deriv χ s * m s := by
      have h7 (q) (hq : q ∈ openStrip) : w q (D ζ q) = deriv χ q.1 * w q (η q) := by
        by_cases hT : |q.2| ≤ T
        · have h8 : ζ =ᶠ[𝓝 q] fun q => χ q.1 • η q := by
            filter_upwards [continuousAt_snd.eventually (isOpen_Ioo.mem_nhds
              (show q.2 ∈ Ioo (-(T + 1)) (T + 1) from abs_lt.1 (by linarith)))] with q hq
            have h9 : ψ q.2 = 1 := ψ.one_of_mem_closedBall (by
              rw [mem_closedBall_zero_iff]
              exact (abs_lt.2 hq).le)
            simp only [hζ, h9, mul_one]
          have h9 := ((hχs.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q
            (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).smul ((hη.contDiffAt
              (isOpen_openStrip.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
          have h10 := (h8.fderiv_eq.trans h9.fderiv)
          have h11 := h0 q hq
          rw [hD _ q hq] at h11 ⊢
          rw [h10, h8.eq_of_nhds]
          simp
          have h12 := congrArg (w q) h11
          simp only [map_add, map_zero] at h12
          linear_combination χ q.1 * h12
        · simp [hwT' (s := q.1) (not_le.1 hT)]
      rw [← hres, setIntegral_congr_fun isOpen_openStrip.measurableSet h7,
        setIntegral_eq_integral_of_forall_compl_eq_zero, Measure.volume_eq_prod, integral_prod]
      · simp [hm, integral_const_mul]
      · refine (continuous_iff_continuousAt.2 fun q => ?_).integrable_of_hasCompactSupport
          (.intro hw.hasCompactSupport.isCompact fun q hq => ?_)
        · by_cases hq : q ∈ openStrip
          · exact ((hχs.continuous_deriv (by simp)).comp continuous_fst).continuousAt.mul
              (hw.contDiff.continuous.continuousAt.clm_apply
                (hη.continuousOn.continuousAt (isOpen_openStrip.mem_nhds hq)))
          · refine continuousAt_const.congr (f := fun _ => 0) ?_
            filter_upwards [continuousAt_fst.eventually (hK'c.isOpen_compl.mem_nhds (hK's hq))]
              with q hq
            rw [hχd0 q.1 hq, zero_mul]
        · simp [image_eq_zero_of_notMem_tsupport hq]
      · intro q hq
        rw [hχd0 q.1 (hK's hq), zero_mul]
    have h7 : ∫ q in strip, g q (ζ q) = ∫ q in strip, χ q.1 * g q (η q) := by
      refine integral_congr_ae (.of_forall fun q => ?_)
      by_cases hq : g q = 0
      · simp [hq]
      · have h8 : ψ q.2 = 1 := ψ.one_of_mem_closedBall (by
          rw [mem_closedBall_zero_iff]
          exact (hwT q (hw.support_subset hq)).trans (by linarith))
        simp [hζ, h8]
    rw [← h7, ← h5, h6, ← Real.norm_eq_abs]
    have hε : 0 ≤ ε := (abs_nonneg _).trans (h3 δ ⟨le_rfl, by linarith [hδ.1]⟩)
    refine (norm_integral_le_of_norm_le (g := K'.indicator fun _ => M / δ * ε) ?_
      (.of_forall fun s => ?_)).trans ?_
    · exact (continuousOn_const.integrableOn_compact (isCompact_Icc.union isCompact_Icc)
        ).integrable_indicator hK'c.measurableSet
    · by_cases hs : s ∈ K'
      · rw [indicator_of_mem hs, norm_mul]
        exact mul_le_mul (hχd s) (hs.elim (h3 s) (h4 s)) (abs_nonneg _) (div_nonneg hM hδ.1.le)
      · rw [indicator_of_notMem hs, hχd0 s hs, zero_mul, norm_zero]
    · rw [integral_indicator_const _ hK'c.measurableSet, smul_eq_mul]
      have h8 : volume.real K' ≤ 2 * δ := by
        refine (measureReal_union_le _ _).trans_eq ?_
        rw [Real.volume_real_Icc_of_le (by linarith [hδ.1]),
          Real.volume_real_Icc_of_le (by linarith [hδ.1])]
        ring
      calc volume.real K' * (M / δ * ε) ≤ 2 * δ * (M / δ * ε) :=
            mul_le_mul_of_nonneg_right h8 (mul_nonneg (div_nonneg hM hδ.1.le) hε)
        _ = 2 * M * ε := by
          field_simp [hδ.1.ne']
  have hint : IntegrableOn (fun q => g q (η q)) strip := by
    have hs : IsClosed strip := isClosed_Icc.prod isClosed_univ
    have hK := hw.hasCompactSupport.isCompact.inter_left hs
    obtain ⟨G, hG⟩ := hK.exists_bound_of_continuousOn (hw.continuousOn.mono inter_subset_left)
    have h3 : AEStronglyMeasurable (fun q => g q (η q)) (volume.restrict strip) := by
      rw [← hres]
      exact ((hw.continuousOn.mono openStrip_subset_strip).clm_apply hη.continuousOn
        ).aestronglyMeasurable isOpen_openStrip.measurableSet
    have h4 : IntegrableOn η (strip ∩ tsupport w) := by
      have : IsFiniteMeasure (volume.restrict (strip ∩ tsupport w)) :=
        ⟨by simpa using hK.measure_lt_top⟩
      exact (hη2.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).integrable
        one_le_two
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := strip ∩ tsupport w)
      ((h4.norm.const_mul G).mono' (h3.mono_set inter_subset_left) ?_) hs.measurableSet
        fun q hq => ?_
    · filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
      exact (g q).le_of_opNorm_le (hG q hq) _
    · have h5 : g q = 0 := by_contra fun h => hq.2 ⟨hq.1, hw.support_subset h⟩
      simp [h5]
  set δ : ℕ → ℝ := fun n => 1 / (n + 4)
  have hδ1 (n : ℕ) : δ n ∈ Ioc 0 (1 / 4) :=
    ⟨by positivity, one_div_le_one_div_of_le four_pos (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose χ hχc hχ1 hχe hχm using fun n => key (δ n) (hδ1 n)
  have h3 : Tendsto (fun n => ∫ q in strip, χ n q.1 * g q (η q)) atTop
      (𝓝 (∫ q in strip, g q (η q))) := by
    refine tendsto_integral_of_dominated_convergence (fun q => ‖g q (η q)‖) (fun n =>
      ((hχc n).comp continuous_fst).aestronglyMeasurable.mul hint.1) hint.norm (fun n =>
        .of_forall fun q => ?_) ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 n _)
    · rw [← hres]
      filter_upwards [ae_restrict_mem isOpen_openStrip.measurableSet] with q hq
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδ0.eventually (gt_mem_nhds (half_pos (lt_min hq.1.1 (sub_pos.2 hq.1.2))))]
        with n hn
      rw [hχe n q.1 ⟨by linarith [min_le_left q.1 (1 - q.1)], by
        linarith [min_le_right q.1 (1 - q.1)]⟩, one_mul]
  refine tendsto_nhds_unique h3 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have hε' : 0 < ε / (2 * M + 1) := by positivity
  obtain ⟨r, hr, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (Metric.tendsto_nhds.1 h1 _ hε')
  obtain ⟨r', hr', h5⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (Metric.tendsto_nhds.1 h2 _ hε')
  filter_upwards [hδ0.eventually (gt_mem_nhds (half_pos (lt_min (mem_Ioi.1 hr)
    (sub_pos.2 (mem_Iio.1 hr')))))] with n hn
  have h6 := (hδ1 n).1
  rw [Real.dist_0_eq_abs]
  refine (hχm n (ε / (2 * M + 1)) (fun s hs => ?_) fun s hs => ?_).trans_lt ?_
  · have h7 : dist (m s) 0 < ε / (2 * M + 1) :=
      h4 ⟨h6.trans_le hs.1, by linarith [hs.2, min_le_left r (1 - r')]⟩
    exact (Real.dist_0_eq_abs _).symm.trans_le h7.le
  · have h7 : dist (m s) 0 < ε / (2 * M + 1) :=
      h5 ⟨by linarith [hs.1, min_le_right r (1 - r')], by linarith [hs.2]⟩
    exact (Real.dist_0_eq_abs _).symm.trans_le h7.le
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith

end FloerAnalysis.Transverse
