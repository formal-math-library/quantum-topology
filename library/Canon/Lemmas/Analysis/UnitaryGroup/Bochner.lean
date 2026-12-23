import Canon.Lemmas.Analysis.UnitaryGroup.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Spectral measures of a one-parameter unitary group

For a strongly continuous one-parameter unitary group `U` and a vector `v` there is a finite
measure on the line whose characteristic function is `t ↦ ⟪v, U t v⟫` (Bochner's theorem).  The
coefficient is multiplied by Gaussians, the Fourier transforms of the products are non-negative
densities, and the continuity theorem of Lévy gives the limit.

## Main results

* `Real.integrable_fourier_of_nonneg`: a non-negative Fourier transform of a bounded integrable
  function is integrable.
* `UnitaryGroup.exists_spectralMeasure`: the spectral measure of a vector.
-/

open scoped InnerProductSpace FourierTransform Topology
open MeasureTheory Filter

noncomputable section

namespace Real

/-- If the Fourier transform of a bounded integrable function on the line is non-negative, then
it is integrable. -/
theorem integrable_fourier_of_nonneg {f : ℝ → ℂ} (hf : Integrable f) {M : ℝ}
    (hM : ∀ t, ‖f t‖ ≤ M) {p : ℝ → ℝ} (hp : ∀ ξ, 0 ≤ p ξ) (hfp : ∀ ξ, 𝓕 f ξ = (p ξ : ℂ)) :
    Integrable (𝓕 f) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
  have hpc : Continuous p := by
    have h := Complex.continuous_re.comp hcont
    simpa only [Function.comp_def, hfp, Complex.ofReal_re] using h
  have key : ∀ δ : ℝ, 0 < δ → ∫ ξ, rexp (-δ * ξ ^ 2) * p ξ ≤ M := by
    intro δ hδ
    set g : ℝ → ℂ := fun ξ => Complex.exp (-(δ : ℂ) * ξ ^ 2) with hgdef
    have hgi : Integrable g := integrable_cexp_neg_mul_sq (by simpa using hδ)
    have hflip : ∫ t, 𝓕 g t • f t = ∫ ξ, g ξ • 𝓕 f ξ := by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner hgi hf
      simpa only [flip_innerₗ] using! h
    have hnorm : ∀ t : ℝ, ‖𝓕 g t‖ = √(π / δ) * rexp (-(π ^ 2 / δ) * t ^ 2) := by
      intro t
      have h := fourier_gaussian_innerProductSpace (V := ℝ) (b := (δ : ℂ)) (by simpa using hδ) t
      have hg' : g = fun v : ℝ => Complex.exp (-(δ : ℂ) * (‖v‖ : ℂ) ^ 2) := by
        funext v
        rw [hgdef]
        simp only [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
      rw [hg', h, norm_mul, Complex.norm_exp, ← Complex.ofReal_div,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Real.sqrt_eq_rpow]
      congr 2
      · simp
      · rw [show -(π : ℂ) ^ 2 * ((‖t‖ : ℝ) : ℂ) ^ 2 / (δ : ℂ)
          = ((-(π ^ 2 / δ) * ‖t‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re,
          Real.norm_eq_abs, sq_abs]
    have hint : Integrable fun t : ℝ => √(π / δ) * rexp (-(π ^ 2 / δ) * t ^ 2) :=
      (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    have hone : ∫ t : ℝ, √(π / δ) * rexp (-(π ^ 2 / δ) * t ^ 2) = 1 := by
      rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity),
        Real.sqrt_eq_one]
      field_simp
    have hle : ‖∫ t, 𝓕 g t • f t‖ ≤ M := by
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ t, ‖𝓕 g t • f t‖
          ≤ ∫ t, M * (√(π / δ) * rexp (-(π ^ 2 / δ) * t ^ 2)) := by
            refine integral_mono_of_nonneg (.of_forall fun t => norm_nonneg _)
              (hint.const_mul M) (.of_forall fun t => ?_)
            simp only [norm_smul, hnorm, mul_comm _ ‖f t‖]
            exact mul_le_mul_of_nonneg_right (hM t) (by positivity)
        _ = M := by rw [integral_const_mul, hone, mul_one]
    rw [hflip] at hle
    have heq : (∫ ξ, g ξ • 𝓕 f ξ) = ((∫ ξ, rexp (-δ * ξ ^ 2) * p ξ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      simp only [hfp, smul_eq_mul, hgdef]
      push_cast
      ring_nf
    rw [heq, Complex.norm_real] at hle
    exact (le_abs_self _).trans hle
  have hbd : ∫⁻ ξ, ENNReal.ofReal (p ξ) ≤ ENNReal.ofReal M := by
    have hlim : ∀ ξ, Tendsto (fun n : ℕ =>
        ENNReal.ofReal (rexp (-(1 / ((n : ℝ) + 1)) * ξ ^ 2) * p ξ)) atTop
        (𝓝 (ENNReal.ofReal (p ξ))) := by
      intro ξ
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1)) * ξ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.neg.mul_const (ξ ^ 2))
      simpa using ((Real.continuous_exp.tendsto 0).comp h0).mul_const (p ξ)
    calc ∫⁻ ξ, ENNReal.ofReal (p ξ)
        = ∫⁻ ξ, liminf (fun n : ℕ =>
            ENNReal.ofReal (rexp (-(1 / ((n : ℝ) + 1)) * ξ ^ 2) * p ξ)) atTop :=
          lintegral_congr fun ξ => (hlim ξ).liminf_eq.symm
      _ ≤ liminf (fun n : ℕ => ∫⁻ ξ,
            ENNReal.ofReal (rexp (-(1 / ((n : ℝ) + 1)) * ξ ^ 2) * p ξ)) atTop :=
          lintegral_liminf_le fun n => by fun_prop
      _ ≤ ENNReal.ofReal M := by
          refine liminf_le_of_frequently_le' (.of_forall fun n => ?_)
          have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · exact ENNReal.ofReal_le_ofReal (key _ hn)
          · refine ((integrable_exp_neg_mul_sq hn).mul_const (∫ t, ‖f t‖)).mono'
              (by fun_prop) (.of_forall fun ξ => ?_)
            rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            calc ‖p ξ‖ = ‖𝓕 f ξ‖ := by rw [hfp, Complex.norm_real]
              _ ≤ _ := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
          · exact .of_forall fun ξ => mul_nonneg (Real.exp_pos _).le (hp ξ)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [hfp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _)]
  exact hbd.trans_lt ENNReal.ofReal_lt_top

end Real

namespace UnitaryGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

/-- The Gaussian smoothing of a matrix coefficient has a non-negative Fourier transform. -/
theorem fourier_gaussian_mul_inner_nonneg (hU : UnitaryGroup U) (v : H) {ε : ℝ} (hε : 0 < ε)
    (ξ : ℝ) : ∃ r : ℝ, 0 ≤ r ∧
      𝓕 (fun t : ℝ => Complex.exp (-(ε : ℂ) * t ^ 2) * ⟪v, U t v⟫_ℂ) ξ = (r : ℂ) := by
  set e : ℝ → ℂ := fun s => Complex.exp ((-2 * Real.pi * s * ξ : ℝ) * Complex.I) with hedef
  set g : ℝ → ℂ := fun s => (Real.exp (-(2 * ε) * s ^ 2) : ℂ) with hgdef
  set φ : ℝ → ℂ := fun t => ⟪v, U t v⟫_ℂ with hφdef
  have hφc : Continuous φ := hU.continuous_inner v v
  have hk : Integrable fun s => g s * e s := by
    refine (integrable_exp_neg_mul_sq (b := 2 * ε) (by positivity)).mono'
      (by fun_prop) (.of_forall fun s => ?_)
    simp only [hgdef, hedef]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
      Real.abs_exp]
  set w : H := ∫ s, (g s * e s) • U s v with hwdef
  have hwi : Integrable fun s => (g s * e s) • U s v := hU.integrable_smul hk v
  have hinner : ⟪w, w⟫_ℂ = ∫ s, ∫ u, g s * g (s + u) * (e u * φ u) := by
    conv_lhs => arg 2; rw [hwdef]
    rw [← inner_conj_symm, ← integral_inner hwi w, ← integral_conj]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [inner_conj_symm]
    conv_lhs => rw [hwdef, ← integral_inner hwi ((g s * e s) • U s v)]
    rw [← integral_add_left_eq_self _ s]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [inner_smul_left, inner_smul_right, hU.inner_apply_apply, add_sub_cancel_left,
      map_mul, hgdef, hedef, hφdef, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hexp : Complex.exp ((-2 * Real.pi * (s + u) * ξ : ℝ) * Complex.I) *
        Complex.exp ((-2 * Real.pi * s * ξ : ℝ) * -Complex.I) =
          Complex.exp ((-2 * Real.pi * u * ξ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hexp]
    ring
  have hfub : Integrable (Function.uncurry fun s u => g s * g (s + u) * (e u * φ u))
      (volume.prod volume) := by
    refine ((integrable_exp_neg_mul_sq (b := ε / 2) (by positivity)).mul_prod
      ((integrable_exp_neg_mul_sq (b := ε / 2) (by positivity)).mul_const (‖v‖ ^ 2))).mono'
      ?_ (.of_forall fun z => ?_)
    · simp only [Function.uncurry_def]
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · obtain ⟨s, u⟩ := z
      simp only [Function.uncurry_apply_pair, hgdef, hedef, hφdef, norm_mul, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, one_mul, Real.norm_eq_abs, Real.abs_exp]
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (hU.norm_inner_le u v) (norm_nonneg _)
        (Real.exp_pos _).le
      nlinarith [mul_nonneg hε.le (sq_nonneg (7 * s + 4 * u)),
        mul_nonneg hε.le (sq_nonneg u)]
  have hC : ∀ u : ℝ, ∫ s, g s * g (s + u) =
      ((√(Real.pi / (4 * ε)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * u ^ 2) := by
    intro u
    have h1 : ∀ s, g s * g (s + u) =
        ((Real.exp (-(4 * ε) * (s + u / 2) ^ 2) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * u ^ 2) := by
      intro s
      simp only [hgdef]
      rw [show Complex.exp (-(ε : ℂ) * u ^ 2) = ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    simp only [h1]
    rw [integral_mul_const, integral_complex_ofReal,
      integral_add_right_eq_self (fun s => Real.exp (-(4 * ε) * s ^ 2)), integral_gaussian]
  have hwC : ⟪w, w⟫_ℂ = ((√(Real.pi / (4 * ε)) : ℝ) : ℂ) *
      𝓕 (fun t : ℝ => Complex.exp (-(ε : ℂ) * t ^ 2) * ⟪v, U t v⟫_ℂ) ξ := by
    rw [hinner, integral_integral_swap hfub, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [integral_mul_const, hC, hedef, hφdef, smul_eq_mul]
    ring
  refine ⟨‖w‖ ^ 2 / √(Real.pi / (4 * ε)), by positivity, ?_⟩
  have hne : ((√(Real.pi / (4 * ε)) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  rw [Complex.ofReal_div, eq_div_iff hne, mul_comm, ← hwC, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **Spectral measure**: for a strongly continuous one-parameter unitary group and a vector `v`
there is a finite measure on the line with characteristic function `t ↦ ⟪v, U t v⟫`. -/
theorem exists_spectralMeasure (hU : UnitaryGroup U) (v : H) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, charFun μ t = ⟪v, U t v⟫_ℂ := by
  by_cases hv : v = 0
  · exact ⟨0, inferInstance, fun t => by simp [hv]⟩
  set ψ : ℝ → ℂ := fun t => ⟪v, U t v⟫_ℂ / (‖v‖ ^ 2 : ℝ) with hψdef
  have hv2 : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by simpa
  have hψc : Continuous ψ := (hU.continuous_inner v v).div_const _
  have hψ0 : ψ 0 = 1 := by
    simp only [hψdef, hU.zero_apply, inner_self_eq_norm_sq_to_K]
    push_cast at hv2 ⊢
    exact div_self hv2
  have hψle : ∀ t, ‖ψ t‖ ≤ 1 := fun t => by
    rw [hψdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact div_le_one_of_le₀ (hU.norm_inner_le t v) (sq_nonneg _)
  have hstep : ∀ n : ℕ, ∃ μ : ProbabilityMeasure ℝ, ∀ t : ℝ, charFun (μ : Measure ℝ) t =
      Complex.exp (-((1 / (n + 1) : ℝ) : ℂ) * t ^ 2) * ψ t := by
    intro n
    set ε : ℝ := 1 / (n + 1) with hεdef
    have hε : 0 < ε := by positivity
    set f : ℝ → ℂ := fun t => Complex.exp (-(ε : ℂ) * t ^ 2) * ψ t with hfdef
    have hfc : Continuous f := by fun_prop
    have hgi : Integrable fun t : ℝ => Real.exp (-ε * t ^ 2) := integrable_exp_neg_mul_sq hε
    have hfle : ∀ t, ‖f t‖ ≤ Real.exp (-ε * t ^ 2) := fun t => by
      rw [hfdef, norm_mul, Complex.norm_exp,
        show -(ε : ℂ) * (t : ℂ) ^ 2 = ((-ε * t ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hψle t)
    have hfi : Integrable f := hgi.mono' hfc.aestronglyMeasurable (.of_forall hfle)
    choose r hr hfr using fun ξ => hU.fourier_gaussian_mul_inner_nonneg v hε ξ
    have hfp : ∀ ξ, 𝓕 f ξ = ((r ξ / ‖v‖ ^ 2 : ℝ) : ℂ) := fun ξ => by
      rw [Complex.ofReal_div, ← hfr ξ, Real.fourier_real_eq, Real.fourier_real_eq,
        ← integral_div]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [hfdef, hψdef, Circle.smul_def, smul_eq_mul]
      ring
    have hfM : ∀ t, ‖f t‖ ≤ 1 := fun t =>
      (hfle t).trans (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hε.le (sq_nonneg t)]))
    have hpi := Real.integrable_fourier_of_nonneg hfi hfM
      (fun ξ => div_nonneg (hr ξ) (sq_nonneg _)) hfp
    set p : ℝ → ℝ := fun ξ => r ξ / ‖v‖ ^ 2 with hpdef
    have hpre : p = fun ξ => (𝓕 f ξ).re := funext fun ξ => by rw [hfp, Complex.ofReal_re]
    have hpc : Integrable p := hpre ▸ hpi.re
    have hp0 : ∀ ξ, 0 ≤ p ξ := fun ξ => div_nonneg (hr ξ) (sq_nonneg _)
    set m : Measure ℝ := volume.withDensity fun ξ => ENNReal.ofReal (p ξ) with hmdef
    have hchar : ∀ t, charFun (m.map (2 * Real.pi * ·)) t = f t := fun t => by
      rw [charFun_map_mul, charFun_apply_real, hmdef,
        integral_withDensity_eq_integral_toReal_smul₀ hpc.1.aemeasurable.ennreal_ofReal
          (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      conv_rhs => rw [← congrFun (hfc.fourierInv_fourier_eq hfi hpi) t, Real.fourierInv_eq']
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      simp only []
      rw [ENNReal.toReal_ofReal (hp0 ξ), hfp, Complex.real_smul, smul_eq_mul, RCLike.inner_apply,
        conj_trivial, mul_comm]
      congr 2
      push_cast
      ring
    have hf0 : f 0 = 1 := by simp [hfdef, hψ0]
    have : IsFiniteMeasure m := isFiniteMeasure_withDensity_ofReal hpc.2
    have : IsProbabilityMeasure (m.map (2 * Real.pi * ·)) := ⟨by
      have h1 := hchar 0
      rw [charFun_zero, hf0, Complex.ofReal_eq_one, measureReal_def] at h1
      exact (ENNReal.toReal_eq_one_iff _).1 h1⟩
    exact ⟨⟨m.map (2 * Real.pi * ·), this⟩, hchar⟩
  choose μ hμ using hstep
  have hlim : ∀ t, Tendsto (fun n => charFun (μ n : Measure ℝ) t) atTop (𝓝 (ψ t)) := fun t => by
    simp only [hμ]
    have h0 : Tendsto (fun n : ℕ => -((1 / (n + 1) : ℝ) : ℂ) * (t : ℂ) ^ 2) atTop (𝓝 0) := by
      simpa using (((Complex.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat).neg.mul_const ((t : ℂ) ^ 2))
    simpa using ((Complex.continuous_exp.tendsto 0).comp h0).mul_const (ψ t)
  have htight : IsTightMeasureSet {(μ n : Measure ℝ) | n} :=
    isTightMeasureSet_of_tendsto_charFun (μ := fun n => (μ n : Measure ℝ)) hψc.continuousAt hlim
  have hcomp : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using! htight)
  obtain ⟨ν, -, φ, hφ, hν⟩ := hcomp.tendsto_subseq fun n => subset_closure (Set.mem_range_self n)
  have hνchar : ∀ t, charFun (ν : Measure ℝ) t = ψ t := fun t =>
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hν t)
      ((hlim t).comp hφ.tendsto_atTop)
  refine ⟨(‖v‖ ^ 2).toNNReal • (ν : Measure ℝ), inferInstance, fun t => ?_⟩
  have h2 := hνchar t
  rw [hψdef, eq_div_iff hv2] at h2
  rw [charFun_apply, integral_smul_nnreal_measure, ← charFun_apply, NNReal.smul_def,
    Real.coe_toNNReal _ (sq_nonneg _), Complex.real_smul, mul_comm, h2]

end UnitaryGroup
