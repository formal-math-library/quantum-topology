/-
Higher integrability of solutions of equations in the plane that are nearly holomorphic.
-/
import Canon.Lemmas.FloerAnalysis.LP.PlaneDensity
import Canon.Lemmas.FloerAnalysis.LP.PlaneEstimate
import Canon.Lemmas.FloerAnalysis.TR.DbarEstimates
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Higher integrability for nearly holomorphic equations

Let `u` be a function on the plane with weak derivatives in `L²`, and let `|∂u / ∂s + i ∂u / ∂t|` be
bounded by a function in `L^p` and a small multiple of the derivatives of `u`.  Then the derivatives
of `u` are in `L^p`.

The operator that carries `∂u / ∂s + i ∂u / ∂t` to `∂u / ∂s - i ∂u / ∂t` is bounded in `L²` and in
`L^p`.  So `∂u / ∂s + i ∂u / ∂t` is the limit of a sequence that is bounded in `L^p`.

## Main results

* `FloerAnalysis.exists_forall_memLp_of_dbar_le`: the derivatives are in `L^p`.
-/

open MeasureTheory FourierTransform SchwartzMap Filter
open scoped ENNReal NNReal ContDiff ComplexConjugate Topology Convolution

noncomputable section

namespace FloerAnalysis

namespace LP

/-- The operator with multiplier `conj ξ / ξ` on `L²`. -/
theorem exists_conjQuotient : ∃ T : Lp ℂ 2 (volume : Measure ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure ℂ),
    ∀ f : 𝓢(ℂ, ℂ), T (f.toLp 2) =ᵐ[volume] 𝓕 fun ξ => conj ξ / ξ * 𝓕⁻ (f : ℂ → ℂ) ξ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_conjQuotient_le 0
  simp only [zero_add, pow_one] at hC
  set m : 𝓢(ℂ, ℂ) → ℂ → ℂ := fun f ξ => conj ξ / ξ * 𝓕⁻ (f : ℂ → ℂ) ξ with hmd
  have hm (ξ : ℂ) : ‖conj ξ / ξ‖ ≤ 1 := by
    rw [norm_div, Complex.norm_conj]
    exact div_self_le_one _
  have hint (f : 𝓢(ℂ, ℂ)) : Integrable (m f) := by
    simp only [hmd, ← fourierInv_coe]
    exact (𝓕⁻ f : 𝓢(ℂ, ℂ)).integrable.bdd_mul (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall hm)
  have hF (f : 𝓢(ℂ, ℂ)) : MemLp (𝓕 (m f)) 2 volume :=
    ⟨(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
      (hint f)).aestronglyMeasurable,
      (hC f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (f.memLp 2 volume).2)⟩
  have hadd (f g : 𝓢(ℂ, ℂ)) : 𝓕 (m (f + g)) = 𝓕 (m f) + 𝓕 (m g) := by
    have e : m (f + g) = m f + m g := by
      simp only [hmd, ← fourierInv_coe, FourierTransform.fourierInv_add]
      ext ξ
      simp [mul_add]
    rw [e]
    exact VectorFourier.fourierIntegral_add (L := innerₗ ℂ) (μ := (volume : Measure ℂ))
      Real.continuous_fourierChar continuous_inner (hint f) (hint g)
  have hsmul (c : ℝ) (f : 𝓢(ℂ, ℂ)) : 𝓕 (m (c • f)) = (c : ℂ) • 𝓕 (m f) := by
    have e : m (c • f) = (c : ℂ) • m f := by
      have h1 : (c • f : 𝓢(ℂ, ℂ)) = (c : ℂ) • f := by ext; simp
      simp only [hmd, ← fourierInv_coe, h1, FourierTransform.fourierInv_smul]
      ext ξ
      simp
      ring
    rw [e]
    exact VectorFourier.fourierIntegral_const_smul _ _ _ _ _
  let T₀ : 𝓢(ℂ, ℂ) →ₗ[ℝ] Lp ℂ 2 (volume : Measure ℂ) :=
    { toFun f := (hF f).toLp
      map_add' f g := by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact .of_forall fun z => congrFun (hadd f g) z
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact .of_forall fun z => (congrFun (hsmul c f) z).trans (by simp) }
  refine ⟨T₀.extendOfNorm (toLpCLM ℝ (E := ℂ) ℂ 2 volume).toLinearMap, fun f => ?_⟩
  have h := LinearMap.extendOfNorm_eq (f := T₀)
    (e := (toLpCLM ℝ (E := ℂ) ℂ 2 volume).toLinearMap)
    (denseRange_toLpCLM (by simp)) ⟨C, fun f => ?_⟩ f
  · rw [show T₀.extendOfNorm _ (f.toLp 2 volume) = T₀ f from h]
    exact (hF f).coeFn_toLp
  · change ‖(hF f).toLp‖ ≤ C * ‖f.toLp 2 volume‖
    rw [Lp.norm_toLp, norm_toLp, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (f.memLp 2 volume).2.ne) (hC f)

/-- A bound in `L^p` passes to limits in `L²`. -/
theorem eLpNorm_le_of_tendsto_Lp {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {p : ℝ≥0∞} {f : ℕ → Lp V 2 μ} {g : Lp V 2 μ} (h : Tendsto f atTop (𝓝 g))
    {M : ℝ≥0∞} (hM : ∀ n, eLpNorm (f n) p μ ≤ M) : eLpNorm g p μ ≤ M := by
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (Lp.aestronglyMeasurable (f (ns n)))) g
    hae).trans ?_
  exact Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n => hM (ns n))

/-- The operator with multiplier `conj ξ / ξ` is bounded in `L^p`. -/
theorem exists_eLpNorm_le_of_conjQuotient
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure ℂ)}
    (hT : ∀ f : 𝓢(ℂ, ℂ), T (f.toLp 2) =ᵐ[volume] 𝓕 fun ξ => conj ξ / ξ * 𝓕⁻ (f : ℂ → ℂ) ξ)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) : ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℂ),
      MemLp f p volume → eLpNorm (T f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_conjQuotient_testFunction_le hp hp'
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have h1 {g : ℂ → ℂ} (hg : MemLp g 2 volume) (hgp : MemLp g p volume) (hgc : HasCompactSupport g) :
      eLpNorm (T hg.toLp) p volume ≤ C * eLpNorm g p volume := by
    set k := fun n => (planeMollifier n).normed volume
    set gn := fun n => k n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
    have hs (n : ℕ) : ContDiff ℝ ∞ (gn n) :=
      (planeMollifier n).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (planeMollifier n).contDiff_normed
        (hg.locallyIntegrable one_le_two)
    have hc (n : ℕ) : HasCompactSupport (gn n) :=
      (planeMollifier n).hasCompactSupport_normed.convolution _ hgc
    have h2 : Tendsto (fun n => ((hc n).toSchwartzMap (hs n)).toLp 2 volume) atTop
        (𝓝 hg.toLp) := by
      refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2 ?_
      exact tendsto_eLpNorm_normed_convolution_sub tendsto_planeMollifier_rOut one_le_two
        ENNReal.ofNat_ne_top hg
    refine eLpNorm_le_of_tendsto_Lp ((T.continuous.tendsto _).comp h2) fun n => ?_
    refine (eLpNorm_congr_ae (hT ((hc n).toSchwartzMap (hs n)))).trans_le
      ((hC _ (hs n) (hc n)).trans (mul_le_mul_right ?_ _))
    exact eLpNorm_convolution_le_of_integral_eq_one hp1 hp' hgp.1
      (planeMollifier n).continuous_normed (planeMollifier n).hasCompactSupport_normed
      (planeMollifier n).nonneg_normed (planeMollifier n).integral_normed
  refine ⟨C, fun f hf => ?_⟩
  set B := fun n : ℕ => Metric.closedBall (0 : ℂ) n
  have hB (n : ℕ) : MeasurableSet (B n) := Metric.isClosed_closedBall.measurableSet
  have hfn (n : ℕ) : MemLp ((B n).indicator f) 2 volume := (Lp.memLp f).indicator (hB n)
  have h2 : Tendsto (fun n => (hfn n).toLp) atTop (𝓝 (Lp.memLp f).toLp) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2 (tendsto_eLpNorm_zero_of_dominated
      two_ne_zero (by simp) (fun n => (hfn n).1.sub (Lp.aestronglyMeasurable f)) (Lp.memLp f)
      (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_))
    · by_cases hz : z ∈ B n
      · simp [hz]
      · simp [hz]
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hz : z ∈ B n := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hN.trans (by exact_mod_cast hn)
      simp [hz]
  rw [Lp.toLp_coeFn] at h2
  refine eLpNorm_le_of_tendsto_Lp ((T.continuous.tendsto _).comp h2) fun n => ?_
  refine (h1 (hfn n) (hf.indicator (hB n)) ?_).trans (mul_le_mul_right ?_ _)
  · exact HasCompactSupport.intro (isCompact_closedBall 0 (n : ℝ)) fun z hz =>
      Set.indicator_of_notMem hz _
  · exact eLpNorm_indicator_le _

/-- The triangle inequality for a function that is bounded by three others. -/
theorem eLpNorm_le_add_of_ae_le {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedAddCommGroup W] {p : ℝ≥0∞} (hp : 1 ≤ p) {F : X → V} {G H : X → W}
    {b : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hb : AEStronglyMeasurable b μ) (hG : AEStronglyMeasurable G μ)
    (hH : AEStronglyMeasurable H μ) (h : ∀ᵐ x ∂μ, ‖F x‖ ≤ ‖b x‖ + ε * (‖G x‖ + ‖H x‖)) :
    eLpNorm F p μ ≤ eLpNorm b p μ + ENNReal.ofReal ε * (eLpNorm G p μ + eLpNorm H p μ) := by
  refine (eLpNorm_mono_ae_real h).trans ((eLpNorm_add_le hb.norm
    ((hG.norm.add hH.norm).const_mul ε) hp).trans ?_)
  rw [eLpNorm_norm]
  gcongr
  refine (eLpNorm_const_smul_le (c := ε) (f := fun x => ‖G x‖ + ‖H x‖)).trans ?_
  rw [Real.enorm_of_nonneg hε]
  gcongr
  refine (eLpNorm_add_le hG.norm hH.norm hp).trans_eq ?_
  rw [eLpNorm_norm, eLpNorm_norm]

/-- A function in `L²` that is nearly bounded by a function in `L^p` is in `L^p`, if the rest is a
small multiple of the function and of its image under the operator with multiplier `conj ξ / ξ`. -/
theorem exists_forall_memLp_of_conjQuotient
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure ℂ)}
    (hT : ∀ f : 𝓢(ℂ, ℂ), T (f.toLp 2) =ᵐ[volume] 𝓕 fun ξ => conj ξ / ξ * 𝓕⁻ (f : ℂ → ℂ) ξ)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) : ∃ ε > 0, ∀ (f : Lp ℂ 2 (volume : Measure ℂ))
      (b : ℂ → ℝ), MemLp b 2 volume → MemLp b p volume →
      (∀ᵐ z, ‖f z‖ ≤ b z + ε * (‖f z‖ + ‖T f z‖)) → MemLp f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_conjQuotient hT hp hp'
  have hp1 : 1 ≤ p := one_le_two.trans hp
  refine ⟨(2 * (1 + ‖T‖ + C))⁻¹, by positivity, fun f b hb hbp h => ?_⟩
  set ε : ℝ := (2 * (1 + ‖T‖ + C))⁻¹
  have hε : 0 ≤ ε := by positivity
  set D := fun z => b z + ε * (‖f z‖ + ‖T f z‖)
  have hfm := Lp.aestronglyMeasurable f
  have hDm : AEStronglyMeasurable D volume :=
    hb.1.add ((hfm.norm.add (Lp.aestronglyMeasurable (T f)).norm).const_mul ε)
  set θ := fun z => f z / (D z : ℂ)
  have hθm : AEStronglyMeasurable θ volume := (hfm.aemeasurable.div
    (Complex.measurable_ofReal.comp_aemeasurable hDm.aemeasurable)).aestronglyMeasurable
  have hθ : ∀ᵐ z, ‖θ z‖ ≤ 1 ∧ f z = θ z * D z := by
    filter_upwards [h] with z hz
    have hD : 0 ≤ D z := (norm_nonneg _).trans hz
    rcases hD.eq_or_lt with h0 | h0
    · have h1 : f z = 0 := norm_le_zero_iff.1 (hz.trans_eq h0.symm)
      simp [θ, h1]
    · refine ⟨?_, (div_mul_cancel₀ _ (by exact_mod_cast h0.ne')).symm⟩
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hD]
      exact div_le_one_of_le₀ hz hD
  have hΦ (g : Lp ℂ 2 (volume : Measure ℂ)) :
      MemLp (fun z => θ z * ((b z + ε * (‖g z‖ + ‖T g z‖) : ℝ) : ℂ)) 2 volume := by
    have h1 : MemLp (fun z => b z + ε * (‖g z‖ + ‖T g z‖)) 2 volume :=
      hb.add (((Lp.memLp g).norm.add (Lp.memLp (T g)).norm).const_mul ε)
    refine h1.mono (hθm.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable h1.1)) ?_
    filter_upwards [hθ] with z hz
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.1
  let g : ℕ → Lp ℂ 2 (volume : Measure ℂ) := fun n => Nat.rec 0 (fun _ g => (hΦ g).toLp) n
  have hg (n : ℕ) : g (n + 1) = (hΦ (g n)).toLp := rfl
  have h1 : Tendsto g atTop (𝓝 f) := by
    have h2 (n : ℕ) : ‖g (n + 1) - f‖ ≤ ε * (‖g n - f‖ + ‖T (g n - f)‖) := by
      have h3 := eLpNorm_le_add_of_ae_le (F := g (n + 1) - f) (G := g n - f) (H := T (g n - f))
        (b := fun _ => 0) one_le_two hε aestronglyMeasurable_const (μ := volume)
        (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      · rw [eLpNorm_zero', zero_add, ← Lp.enorm_def, ← Lp.enorm_def, ← Lp.enorm_def,
          ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← ENNReal.ofReal_mul hε,
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
        exact h3
      · rw [hg, map_sub]
        filter_upwards [Lp.coeFn_sub (hΦ (g n)).toLp f, (hΦ (g n)).coeFn_toLp,
          Lp.coeFn_sub (g n) f, Lp.coeFn_sub (T (g n)) (T f), hθ] with z h4 h5 h6 h7 h8
        rw [h4, h6, h7, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h5, norm_zero, zero_add]
        have h9 : θ z * ((b z + ε * (‖g n z‖ + ‖T (g n) z‖) : ℝ) : ℂ) - f z =
            θ z * ((ε * ((‖g n z‖ - ‖f z‖) + (‖T (g n) z‖ - ‖T f z‖)) : ℝ) : ℂ) := by
          have h10 := h8.2
          simp only [D] at h10
          push_cast at h10 ⊢
          linear_combination -h10
        rw [h9, norm_mul, Complex.norm_real]
        refine (mul_le_of_le_one_left (norm_nonneg _) h8.1).trans ?_
        rw [norm_mul, Real.norm_of_nonneg hε]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (abs_norm_sub_norm_le _ _)
          (abs_norm_sub_norm_le _ _))
    have h3 (n : ℕ) : ‖g n - f‖ ≤ (1 / 2) ^ n * ‖f‖ := by
      induction n with
      | zero => simp [g]
      | succ n ih =>
        refine (h2 n).trans ?_
        have h4 : ε * (1 + ‖T‖) ≤ 1 / 2 := by
          rw [← div_eq_inv_mul, div_le_div_iff₀ (by positivity) two_pos]
          linarith [C.coe_nonneg]
        calc ε * (‖g n - f‖ + ‖T (g n - f)‖) ≤ ε * (‖g n - f‖ + ‖T‖ * ‖g n - f‖) := by
              gcongr
              exact T.le_opNorm _
          _ = ε * (1 + ‖T‖) * ‖g n - f‖ := by ring
          _ ≤ 1 / 2 * ((1 / 2) ^ n * ‖f‖) := by gcongr
          _ = (1 / 2) ^ (n + 1) * ‖f‖ := by ring
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h3 ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const ‖f‖
  have h2 (n : ℕ) : eLpNorm (g n) p volume ≤ 2 * eLpNorm b p volume := by
    induction n with
    | zero =>
      change eLpNorm (0 : Lp ℂ 2 (volume : Measure ℂ)) p volume ≤ _
      rw [eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)), eLpNorm_zero]
      exact zero_le
    | succ n ih =>
      have h3 : MemLp (g n) p volume :=
        ⟨Lp.aestronglyMeasurable _, ih.trans_lt (ENNReal.mul_lt_top (by simp) hbp.2)⟩
      refine (eLpNorm_le_add_of_ae_le (F := g (n + 1)) (G := g n) (H := T (g n)) (b := b) hp1 hε
        hb.1 (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_).trans ?_
      · rw [hg]
        filter_upwards [(hΦ (g n)).coeFn_toLp, hθ] with z h4 h5
        rw [h4, norm_mul, Complex.norm_real]
        refine (mul_le_of_le_one_left (norm_nonneg _) h5.1).trans ((norm_add_le _ _).trans_eq ?_)
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ ε * (‖g n z‖ + ‖T (g n) z‖))]
      · have h4 : ENNReal.ofReal ε * (2 * (1 + C)) ≤ 1 := by
          have h5 : (2 * (1 + C) : ℝ≥0∞) = ENNReal.ofReal (2 * (1 + C)) := by
            rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_add one_pos.le C.coe_nonneg]
            simp
          rw [h5, ← ENNReal.ofReal_mul hε, ENNReal.ofReal_le_one, ← div_eq_inv_mul]
          refine div_le_one_of_le₀ ?_ (by positivity)
          linarith [norm_nonneg T]
        calc _ ≤ eLpNorm b p volume + ENNReal.ofReal ε * (2 * eLpNorm b p volume +
              C * (2 * eLpNorm b p volume)) := by
              gcongr
              exact (hC _ h3).trans (by gcongr)
          _ = eLpNorm b p volume + ENNReal.ofReal ε * (2 * (1 + C)) * eLpNorm b p volume := by ring
          _ ≤ eLpNorm b p volume + 1 * eLpNorm b p volume := by gcongr
          _ = 2 * eLpNorm b p volume := by ring
  exact ⟨hfm, (eLpNorm_le_of_tendsto_Lp h1 h2).trans_lt (ENNReal.mul_lt_top (by simp) hbp.2)⟩

/-- The operator with multiplier `conj ξ / ξ` carries `∂u/∂s + i ∂u/∂t` to `∂u/∂s - i ∂u/∂t`, for
functions `u` with weak derivatives in `L²`. -/
theorem conjQuotient_eq_of_hasWeakPartial
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure ℂ)}
    (hT : ∀ f : 𝓢(ℂ, ℂ), T (f.toLp 2) =ᵐ[volume] 𝓕 fun ξ => conj ξ / ξ * 𝓕⁻ (f : ℂ → ℂ) ξ)
    {u us ut : ℝ × ℝ → ℂ} (hu : MemLp u 2 volume) (hus : MemLp us 2 volume)
    (hut : MemLp ut 2 volume) (hs : HasWeakPartial Set.univ (1, 0) u us)
    (ht : HasWeakPartial Set.univ (0, 1) u ut)
    {F G : Lp ℂ 2 (volume : Measure ℂ)}
    (hF : F =ᵐ[volume] fun z => us (z.re, z.im) + Complex.I * ut (z.re, z.im))
    (hG : G =ᵐ[volume] fun z => us (z.re, z.im) - Complex.I * ut (z.re, z.im)) : T F = G := by
  obtain ⟨a, ha, -, has, hat⟩ := exists_contDiff_tendsto_plane one_le_two (by simp) hu hus hut hs ht
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have hmp : MeasurePreserving e (volume : Measure ℂ) volume :=
    Complex.volume_preserving_equiv_real_prod
  have hA (n : ℕ) : ContDiff ℝ ∞ fun z => a n (e z) := (ha n).1.comp e.contDiff
  have hAc (n : ℕ) : HasCompactSupport fun z => a n (e z) := (ha n).2.comp_homeomorph e.toHomeomorph
  have hd (n : ℕ) (z v : ℂ) : fderiv ℝ (fun z => a n (e z)) z v = fderiv ℝ (a n) (e z) (e v) :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (e.comp_right_fderiv (f := a n) (x := z))
  have hv (n : ℕ) (v : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ (fun z => a n (e z)) z v :=
    ((hA n).fderiv_right (by simp)).clm_apply contDiff_const
  have hvc (n : ℕ) (v : ℂ) : HasCompactSupport fun z => fderiv ℝ (fun z => a n (e z)) z v :=
    (hAc n).fderiv_apply (𝕜 := ℝ) v
  have key (c : ℂ) {H : Lp ℂ 2 (volume : Measure ℂ)}
      (hH : H =ᵐ[volume] fun z => us (z.re, z.im) + c * ut (z.re, z.im))
      {f : ℕ → Lp ℂ 2 (volume : Measure ℂ)} (hf : ∀ n, f n =ᵐ[volume] fun z =>
        fderiv ℝ (fun z => a n (e z)) z 1 + c * fderiv ℝ (fun z => a n (e z)) z Complex.I) :
      Tendsto f atTop (𝓝 H) := by
    rw [tendsto_iff_edist_tendsto_0]
    have h1 : Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (a n) x (1, 0)) - us) 2 volume +
        ‖c‖ₑ * eLpNorm ((fun x => fderiv ℝ (a n) x (0, 1)) - ut) 2 volume) atTop (𝓝 0) := by
      simpa using has.add (ENNReal.Tendsto.const_mul hat (.inr enorm_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    have m1 (v : ℝ × ℝ) : AEStronglyMeasurable (fun x => fderiv ℝ (a n) x v) volume :=
      (((ha n).1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    have h2 : edist (f n) H = eLpNorm (((fun x => fderiv ℝ (a n) x (1, 0)) - us) +
        c • ((fun x => fderiv ℝ (a n) x (0, 1)) - ut)) 2 volume := by
      rw [Lp.edist_def, ← eLpNorm_comp_measurePreserving
        (((m1 _).sub hus.1).add (((m1 _).sub hut.1).const_smul c)) hmp]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hH, hf n] with z h3 h4
      have e1 : e 1 = (1, 0) := by simp [e]
      have e2 : e Complex.I = (0, 1) := by simp [e]
      have e3 : e z = (z.re, z.im) := rfl
      simp only [Pi.sub_apply, h3, h4, hd, e1, e2, e3, Function.comp_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [h2]
    refine (eLpNorm_add_le ((m1 _).sub hus.1) (((m1 _).sub hut.1).const_smul c) one_le_two).trans ?_
    gcongr
    exact eLpNorm_const_smul_le
  have h1 (n : ℕ) : HasCompactSupport fun z =>
      fderiv ℝ (fun z => a n (e z)) z 1 + Complex.I * fderiv ℝ (fun z => a n (e z)) z Complex.I :=
    (hvc n 1).add (hvc n Complex.I).mul_left
  have h2 (n : ℕ) : ContDiff ℝ ∞ fun z =>
      fderiv ℝ (fun z => a n (e z)) z 1 + Complex.I * fderiv ℝ (fun z => a n (e z)) z Complex.I :=
    (hv n 1).add (contDiff_const.mul (hv n Complex.I))
  have h3 := key Complex.I hF (f := fun n => ((h1 n).toSchwartzMap (h2 n)).toLp 2 volume) fun n =>
    coeFn_toLp _ _ _
  refine tendsto_nhds_unique ((T.continuous.tendsto F).comp h3) (key (-Complex.I) ?_ fun n => ?_)
  · simpa [sub_eq_add_neg] using hG
  · refine (hT _).trans (.of_forall fun z => ?_)
    exact (conjQuotient_dbar_eq ((hAc n).toSchwartzMap (hA n)) z).trans
      ((sub_eq_add_neg _ _).trans (congrArg _ (neg_mul _ _).symm))

end LP

/-- The derivatives of a function are bounded by the two combinations of Cauchy and Riemann. -/
theorem norm_add_norm_le_dbar (a b : ℂ) :
    ‖a‖ + ‖b‖ ≤ ‖a + Complex.I * b‖ + ‖a - Complex.I * b‖ := by
  have h1 := norm_add_le (a + Complex.I * b) (a - Complex.I * b)
  have h2 := norm_sub_le (a + Complex.I * b) (a - Complex.I * b)
  rw [show a + Complex.I * b + (a - Complex.I * b) = 2 * a by ring, norm_mul,
    Complex.norm_two] at h1
  rw [show a + Complex.I * b - (a - Complex.I * b) = 2 * (Complex.I * b) by ring, norm_mul,
    norm_mul, Complex.norm_two, Complex.norm_I, one_mul] at h2
  linarith

/-- **Higher integrability for nearly holomorphic equations.** -/
theorem exists_forall_memLp_of_dbar_le {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) : ∃ ε > 0,
    ∀ (u us ut : ℝ × ℝ → ℂ) (b : ℝ × ℝ → ℝ), MemLp u 2 volume → MemLp us 2 volume →
      MemLp ut 2 volume → HasWeakPartial Set.univ (1, 0) u us →
      HasWeakPartial Set.univ (0, 1) u ut → MemLp b 2 volume → MemLp b p volume →
      (∀ᵐ z, ‖us z + Complex.I * ut z‖ ≤ b z + ε * (‖us z‖ + ‖ut z‖)) →
        MemLp us p volume ∧ MemLp ut p volume := by
  obtain ⟨T, hT⟩ := LP.exists_conjQuotient
  obtain ⟨ε, hε, H⟩ := LP.exists_forall_memLp_of_conjQuotient hT hp hp'
  obtain ⟨C, hC⟩ := LP.exists_eLpNorm_le_of_conjQuotient hT hp hp'
  refine ⟨ε, hε, fun u us ut b hu hus hut hs ht hb hbp h => ?_⟩
  have hmp : MeasurePreserving (fun z : ℂ => (z.re, z.im)) (volume : Measure ℂ) volume :=
    Complex.volume_preserving_equiv_real_prod
  have hm (c : ℂ) : MemLp (fun z : ℂ => us (z.re, z.im) + c * ut (z.re, z.im)) 2 volume :=
    (hus.add (hut.const_mul c)).comp_measurePreserving hmp
  set F := (hm Complex.I).toLp
  set G := (hm (-Complex.I)).toLp
  have hF := (hm Complex.I).coeFn_toLp
  have hG := (hm (-Complex.I)).coeFn_toLp
  have hFG : T F = G := LP.conjQuotient_eq_of_hasWeakPartial hT hu hus hut hs ht hF
    (hG.trans (.of_eq (funext fun z => by ring)))
  have hFp : MemLp F p volume := by
    refine H F (fun z => b (z.re, z.im)) (hb.comp_measurePreserving hmp)
      (hbp.comp_measurePreserving hmp) ?_
    rw [hFG]
    filter_upwards [hmp.quasiMeasurePreserving.ae h, hF, hG] with z h1 h2 h3
    rw [h2, h3]
    refine h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hε.le) _)
    rw [neg_mul, ← sub_eq_add_neg]
    exact norm_add_norm_le_dbar _ _
  have hGp : MemLp G p volume := ⟨Lp.aestronglyMeasurable _, by
    rw [← hFG]
    exact (hC F hFp).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hFp.2)⟩
  constructor
  · refine ⟨hus.1, ?_⟩
    rw [← eLpNorm_comp_measurePreserving hus.1 hmp]
    refine (((hFp.add hGp).const_mul (1 / 2)).ae_eq ?_).2
    filter_upwards [hF, hG] with z h2 h3
    rw [Pi.add_apply, h2, h3, Function.comp_apply]
    ring
  · refine ⟨hut.1, ?_⟩
    rw [← eLpNorm_comp_measurePreserving hut.1 hmp]
    refine (((hFp.sub hGp).const_mul (-Complex.I / 2)).ae_eq ?_).2
    filter_upwards [hF, hG] with z h2 h3
    rw [Pi.sub_apply, h2, h3, Function.comp_apply]
    linear_combination -ut (z.re, z.im) * Complex.I_mul_I

end FloerAnalysis
