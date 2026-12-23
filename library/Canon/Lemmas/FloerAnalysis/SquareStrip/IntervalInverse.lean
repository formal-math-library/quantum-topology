/-
The inverse of the derivative on an interval with real boundary values.
-/
import Canon.Lemmas.FloerAnalysis.CR.CompactMultiplication
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The derivative on an interval

The operator `-i d/ds + π / (2 (b - a))`, for functions on the interval `[a, b]` with values in
`ℂ^d` which are real at both ends, has an inverse, which is symmetric and compact.

## Main definitions

* `FloerAnalysis.IntervalFunctions d α β`: square integrable functions on `[α, β]`.
* `FloerAnalysis.intervalInverse a b`: the inverse, for functions on `[α, β]`.

## Main results

* `FloerAnalysis.intervalInverse_eq`: functions are given by their images.
* `FloerAnalysis.exists_intervalInverse_eq`: the solutions with continuous right-hand sides.
* `FloerAnalysis.isSymmetric_intervalInverse`: the inverse is symmetric.
* `FloerAnalysis.isCompactOperator_intervalInverse`: the inverse is compact.
-/

open MeasureTheory Set Filter Complex
open scoped Topology RealInnerProductSpace ComplexConjugate

noncomputable section

namespace FloerAnalysis

variable {d : ℕ}

/-- The conjugation of the coordinates. -/
def conjVector (d : ℕ) : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => conjLIE

theorem conjVector_apply (v : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    conjVector d v j = conj (v j) := rfl

theorem conjVector_smul (z : ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    conjVector d (z • v) = conj z • conjVector d v := by
  ext j
  simp [conjVector_apply]

@[simp]
theorem conjVector_conjVector (v : EuclideanSpace ℂ (Fin d)) :
    conjVector d (conjVector d v) = v := by
  ext j
  simp [conjVector_apply]

theorem inner_smul_left_eq_conj (z : ℂ) (v w : EuclideanSpace ℂ (Fin d)) :
    ⟪z • v, w⟫ = ⟪v, conj z • w⟫ := by
  simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.inner, map_mul]
  ring_nf

/-- Real vectors are orthogonal to imaginary ones. -/
theorem inner_I_smul_eq_zero {v w : EuclideanSpace ℂ (Fin d)} (hv : conjVector d v = v)
    (hw : conjVector d w = w) : ⟪v, I • w⟫ = 0 := by
  have h1 := (conjVector d).inner_map_map v (I • w)
  rw [conjVector_smul, hv, hw, conj_I, neg_smul, inner_neg_right] at h1
  linarith

/-- The lowest eigenvalue. -/
def intervalMass (a b : ℝ) : ℝ := Real.pi / (2 * (b - a))

/-- The rotation. -/
def intervalPhase (a b s : ℝ) : ℂ := exp (intervalMass a b * (s - a) * I)

theorem norm_intervalPhase (a b s : ℝ) : ‖intervalPhase a b s‖ = 1 := by
  rw [intervalPhase, ← ofReal_sub, ← ofReal_mul, norm_exp_ofReal_mul_I]

theorem continuous_intervalPhase (a b : ℝ) : Continuous (intervalPhase a b) := by
  unfold intervalPhase
  fun_prop

theorem intervalPhase_left (a b : ℝ) : intervalPhase a b a = 1 := by simp [intervalPhase]

theorem intervalPhase_right {a b : ℝ} (hab : a < b) : intervalPhase a b b = I := by
  have h1 : (intervalMass a b * (b - a) * I : ℂ) = Real.pi / 2 * I := by
    rw [intervalMass]
    push_cast
    have h2 : (b - a : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hab).ne'
    field_simp
  rw [intervalPhase, h1, exp_pi_div_two_mul_I]

theorem hasDerivAt_intervalPhase (a b s : ℝ) : HasDerivAt (intervalPhase a b)
    (intervalMass a b * I * intervalPhase a b s) s := by
  have h1 : HasDerivAt (fun s : ℝ => (intervalMass a b * (s - a) * I : ℂ)) (intervalMass a b * I)
      s := by
    simpa using (((hasDerivAt_id s).ofReal_comp.sub_const (a : ℂ)).const_mul
      (intervalMass a b : ℂ)).mul_const I
  exact h1.cexp.congr_deriv (mul_comm _ _)

section Bound

variable {μ : Measure ℝ}

/-- Integrals of the norms of square integrable functions on short intervals are small. -/
theorem integral_norm_uIoc_le (hμ : μ ≤ volume) (s s' : ℝ) (f : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    ∫ σ in uIoc s s', ‖f σ‖ ∂μ ≤ √|s' - s| * ‖f‖ := by
  have h0 : μ (uIoc s s') ≤ ENNReal.ofReal |s' - s| := (hμ _).trans_eq Real.volume_uIoc
  have h1 : eLpNorm f 1 (μ.restrict (uIoc s s')) ≤
      ‖f‖ₑ * ENNReal.ofReal |s' - s| ^ (1 / 2 : ℝ) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
      (Lp.aestronglyMeasurable f).restrict).trans ?_
    rw [Measure.restrict_apply_univ]
    refine mul_le_mul' ?_ ?_
    · rw [Lp.enorm_def]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    · norm_num
      exact ENNReal.rpow_le_rpow h0 (by norm_num)
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f).restrict,
    ← eLpNorm_one_eq_lintegral_enorm]
  refine (ENNReal.toReal_mono (by finiteness) h1).trans_eq ?_
  rw [ENNReal.toReal_mul, toReal_enorm, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (abs_nonneg _), Real.sqrt_eq_rpow, mul_comm]

/-- Integrals of square integrable functions on short intervals are small. -/
theorem norm_intervalIntegral_phase_le (hμ : μ ≤ volume) (a b s s' : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    ‖∫ σ in s..s', intervalPhase a b σ • f σ ∂μ‖ ≤ √|s' - s| * ‖f‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
  simp only [norm_smul, norm_intervalPhase, one_mul]
  exact integral_norm_uIoc_le hμ s s' f

/-- Square integrable functions are integrable on intervals. -/
theorem intervalIntegrable_phase (hμ : μ ≤ volume) (a b s s' : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    IntervalIntegrable (fun σ => intervalPhase a b σ • f σ) μ s s' := by
  rw [intervalIntegrable_iff]
  have h0 : μ (uIoc s s') < ⊤ := ((hμ _).trans_eq Real.volume_uIoc).trans_lt ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (μ.restrict (uIoc s s')) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine (((Lp.memLp f).restrict (uIoc s s')).integrable one_le_two).mono
    ((continuous_intervalPhase a b).aestronglyMeasurable.smul (Lp.aestronglyMeasurable f).restrict)
    (.of_forall fun σ => ?_)
  rw [norm_smul, norm_intervalPhase, one_mul]

end Bound

/-- Square integrable functions on the interval `[α, β]` with values in `ℂ^d`. -/
abbrev IntervalFunctions (d : ℕ) (α β : ℝ) : Type :=
  Lp (EuclideanSpace ℂ (Fin d)) 2 (volume.restrict (Icc α β))

section Operator

variable {α β : ℝ} (a b : ℝ)

/-- The integral from `a` to `s`, for square integrable functions. -/
def phaseIntegral (s : ℝ) : IntervalFunctions d α β →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.mkContinuous
    { toFun f := ∫ σ in a..s, intervalPhase a b σ • f σ ∂volume.restrict (Icc α β)
      map_add' f g := by
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_phase Measure.restrict_le_self a b a s f)
          (intervalIntegrable_phase Measure.restrict_le_self a b a s g)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with σ hσ _
        rw [hσ, Pi.add_apply, smul_add]
      map_smul' r f := by
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r f] with σ hσ _
        rw [hσ, Pi.smul_apply, smul_comm] }
    √|s - a| fun f => norm_intervalIntegral_phase_le Measure.restrict_le_self a b a s f

theorem norm_phaseIntegral_sub_le (s s' : ℝ) (f : IntervalFunctions d α β) :
    ‖phaseIntegral a b s' f - phaseIntegral a b s f‖ ≤ √|s' - s| * ‖f‖ := by
  have h1 : phaseIntegral a b s' f - phaseIntegral a b s f =
      ∫ σ in s..s', intervalPhase a b σ • f σ ∂volume.restrict (Icc α β) :=
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_phase Measure.restrict_le_self a b a s' f)
      (intervalIntegrable_phase Measure.restrict_le_self a b a s f)
  rw [h1]
  exact norm_intervalIntegral_phase_le Measure.restrict_le_self a b s s' f

theorem norm_phaseIntegral_le (s : ℝ) (f : IntervalFunctions d α β) :
    ‖phaseIntegral a b s f‖ ≤ √|s - a| * ‖f‖ :=
  norm_intervalIntegral_phase_le Measure.restrict_le_self a b a s f

/-- The value at `s` of the solution which is real at `a` and `b`. -/
def intervalSolution (s : ℝ) : IntervalFunctions d α β →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  (I * conj (intervalPhase a b s)) • (phaseIntegral a b s - (1 / 2 : ℝ) • (phaseIntegral a b b -
    (conjVector d : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) ∘L
      phaseIntegral a b b))

theorem intervalSolution_apply (s : ℝ) (f : IntervalFunctions d α β) : intervalSolution a b s f =
    (I * conj (intervalPhase a b s)) • (phaseIntegral a b s f - (1 / 2 : ℝ) •
      (phaseIntegral a b b f - conjVector d (phaseIntegral a b b f))) := rfl

private theorem norm_half_sub_le (v : EuclideanSpace ℂ (Fin d)) :
    ‖(1 / 2 : ℝ) • (v - conjVector d v)‖ ≤ ‖v‖ := by
  rw [norm_smul]
  have h1 := norm_sub_le v (conjVector d v)
  rw [LinearIsometryEquiv.norm_map] at h1
  norm_num
  linarith

private theorem norm_phase_smul (s : ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    ‖(I * conj (intervalPhase a b s)) • v‖ = ‖v‖ := by
  rw [norm_smul, norm_mul, norm_I, RCLike.norm_conj, norm_intervalPhase, one_mul, one_mul]

theorem norm_intervalSolution_le {s : ℝ} (hs : s ∈ Icc a b) (f : IntervalFunctions d α β) :
    ‖intervalSolution a b s f‖ ≤ 2 * √(b - a) * ‖f‖ := by
  have hab : |s - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.2 hs.1)]; linarith [hs.2]
  have h1 := norm_phaseIntegral_le a b s f
  have h2 := norm_phaseIntegral_le a b b f
  rw [abs_of_nonneg (by linarith [hs.1, hs.2])] at h2
  have h3 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hab) (norm_nonneg f)
  rw [intervalSolution_apply, norm_phase_smul]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_half_sub_le (phaseIntegral a b b f)]

theorem continuous_phaseIntegral (f : IntervalFunctions d α β) :
    Continuous fun s => phaseIntegral a b s f := by
  refine continuous_iff_continuousAt.2 fun s => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s' => norm_phaseIntegral_sub_le a b s s' f) ?_
  have h1 : Continuous fun s' : ℝ => √|s' - s| * ‖f‖ := by fun_prop
  simpa using h1.tendsto s

theorem continuous_intervalSolution (f : IntervalFunctions d α β) :
    Continuous fun s => intervalSolution a b s f :=
  (continuous_const.mul (continuous_conj.comp (continuous_intervalPhase a b))).smul
    ((continuous_phaseIntegral a b f).sub continuous_const)

/-- The solution, zero off `[a, b]`. -/
private theorem memLp_solution (f : IntervalFunctions d α β) :
    MemLp ((Icc a b).indicator fun s => intervalSolution a b s f) 2
      (volume.restrict (Icc α β)) := by
  refine MemLp.of_bound ((continuous_intervalSolution a b f).aestronglyMeasurable.indicator
    measurableSet_Icc) (2 * √(b - a) * ‖f‖) (.of_forall fun s => ?_)
  by_cases hs : s ∈ Icc a b
  · rw [indicator_of_mem hs]
    exact norm_intervalSolution_le a b hs f
  · rw [indicator_of_notMem hs, norm_zero]
    positivity

/-- **The inverse** of the derivative on the interval `[a, b]` with real values at its ends, for
functions on `[α, β]`. -/
def intervalInverse : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β :=
  LinearMap.mkContinuous
    { toFun f := (memLp_solution a b f).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (.of_forall fun s => ?_)
        simp only [map_add]
        exact congrFun (indicator_add (Icc a b) _ _) s
      map_smul' r f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun s => ?_)
        simp only [map_smul]
        exact congrFun (indicator_const_smul (Icc a b) r _) s }
    (measureUnivNNReal (volume.restrict (Icc α β)) ^ (2 : ENNReal).toReal⁻¹ * (2 * √(b - a)))
    fun f => by
      rw [mul_assoc]
      refine Lp.norm_le_of_ae_bound (by positivity) ?_
      filter_upwards [(memLp_solution a b f).coeFn_toLp] with s hs
      refine (congrArg _ hs).trans_le ?_
      by_cases hs : s ∈ Icc a b
      · rw [indicator_of_mem hs]
        exact norm_intervalSolution_le a b hs f
      · rw [indicator_of_notMem hs, norm_zero]
        positivity

theorem coeFn_intervalInverse (f : IntervalFunctions d α β) : intervalInverse a b f
    =ᵐ[volume.restrict (Icc α β)] (Icc a b).indicator fun s => intervalSolution a b s f :=
  (memLp_solution a b f).coeFn_toLp

theorem norm_intervalInverse_le {a b : ℝ} (hab : a ≤ b) (f : IntervalFunctions d α β) :
    ‖intervalInverse a b f‖ ≤ 2 * (b - a) * ‖f‖ := by
  have hab' := sub_nonneg.2 hab
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h1 : Integrable ((Icc a b).indicator fun _ => (2 * √(b - a) * ‖f‖) ^ 2)
      (volume.restrict (Icc α β)) := (integrable_const _).indicator measurableSet_Icc
  refine (integral_mono_ae (L2.integrable_inner _ _) h1 ?_).trans ?_
  · filter_upwards [coeFn_intervalInverse a b f] with s h2
    rw [real_inner_self_eq_norm_sq, h2]
    by_cases hs : s ∈ Icc a b
    · rw [indicator_of_mem hs, indicator_of_mem hs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_intervalSolution_le a b hs f) 2
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, norm_zero, sq, mul_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    have h2 : (volume.restrict (Icc α β)).real (Icc a b) ≤ b - a := by
      rw [measureReal_restrict_apply measurableSet_Icc]
      exact (measureReal_mono inter_subset_left measure_Icc_lt_top.ne).trans_eq
        (Real.volume_real_Icc_of_le hab)
    refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hab']
    ring

/-- The integral with respect to the measure of the line. -/
theorem phaseIntegral_eq {a b : ℝ} (hI : Icc a b ⊆ Icc α β) {f : IntervalFunctions d α β}
    {g : ℝ → EuclideanSpace ℂ (Fin d)} (hf : ∀ᵐ s, s ∈ Icc a b → f s = g s) {s : ℝ}
    (hs : s ∈ Icc a b) :
    phaseIntegral a b s f = ∫ σ in a..s, intervalPhase a b σ • g σ := by
  change ∫ σ in a..s, intervalPhase a b σ • f σ ∂volume.restrict (Icc α β) = _
  have h1 : Ioc a s ⊆ Icc a b := fun σ hσ => ⟨hσ.1.le, hσ.2.trans hs.2⟩
  rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 (h1.trans hI)]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [hf] with σ hσ hσ'
  rw [hσ (h1 hσ')]

/-- The derivative of a function which turns. -/
theorem hasDerivAt_phase_smul {u : ℝ → EuclideanSpace ℂ (Fin d)} {v : EuclideanSpace ℂ (Fin d)}
    {s : ℝ} (hu : HasDerivAt u v s) : HasDerivAt (fun σ => intervalPhase a b σ • u σ)
      (I • intervalPhase a b s • ((intervalMass a b : ℂ) • u s - I • v)) s := by
  refine ((hasDerivAt_intervalPhase a b s).smul hu).congr_deriv ?_
  rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul,
    add_comm]
  congr 2
  · ring
  · linear_combination intervalPhase a b s * I_mul_I

/-- **Functions with real values at the ends** are given by their images. -/
theorem intervalInverse_eq {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ Icc α β)
    {u u' : ℝ → EuclideanSpace ℂ (Fin d)} (hu : ContinuousOn u (Icc a b))
    (hu' : ContinuousOn u' (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt u (u' s) s)
    (ha : conjVector d (u a) = u a) (hb : conjVector d (u b) = u b) {f : IntervalFunctions d α β}
    (hf : ∀ᵐ s, s ∈ Icc a b → f s = (intervalMass a b : ℂ) • u s - I • u' s) :
    intervalInverse a b f =ᵐ[volume.restrict (Icc α β)] (Icc a b).indicator u := by
  have h1 {s : ℝ} (hs : s ∈ Icc a b) :
      I • phaseIntegral a b s f = intervalPhase a b s • u s - u a := by
    have h2 : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have h3 : ContinuousOn (fun σ => I • intervalPhase a b σ •
        ((intervalMass a b : ℂ) • u σ - I • u' σ)) (Icc a s) := by
      have h4 := (continuous_intervalPhase a b).continuousOn (s := Icc a s)
      have h5 := hu.mono h2
      have h6 := hu'.mono h2
      fun_prop
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (((continuous_intervalPhase a b).continuousOn).smul (hu.mono h2))
      (fun σ hσ => hasDerivAt_phase_smul a b (hd σ ⟨hσ.1, hσ.2.trans_le hs.2⟩))
      (h3.intervalIntegrable_of_Icc hs.1)
    rw [phaseIntegral_eq hI hf hs, ← intervalIntegral.integral_smul, h4]
    simp only [Pi.smul_apply', intervalPhase_left, one_smul]
  refine (coeFn_intervalInverse a b f).trans (.of_forall fun s => ?_)
  by_cases hs : s ∈ Icc a b
  swap
  · rw [indicator_of_notMem hs, indicator_of_notMem hs]
  rw [indicator_of_mem hs, indicator_of_mem hs, intervalSolution_apply]
  have h2 := h1 hs
  have h3 := h1 (right_mem_Icc.2 hab.le)
  rw [intervalPhase_right hab] at h3
  have h4 : phaseIntegral a b b f = u b + I • u a := by
    have h5 := congrArg ((-I) • ·) h3
    simp only [smul_sub, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at h5
    rw [h5, neg_smul, sub_neg_eq_add]
  have h5 : (1 / 2 : ℝ) • (phaseIntegral a b b f - conjVector d (phaseIntegral a b b f)) =
      I • u a := by
    rw [h4, map_add, conjVector_smul, ha, hb, conj_I]
    module
  have h6 : conj (intervalPhase a b s) * intervalPhase a b s = 1 := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_intervalPhase]
    simp
  rw [h5, mul_comm, mul_smul, smul_sub, h2, smul_smul, I_mul_I, neg_smul, one_smul, sub_neg_eq_add,
    sub_add_cancel, smul_smul, h6, one_smul]

/-- **The solutions** with continuous right-hand sides. -/
theorem exists_intervalInverse_eq {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ Icc α β)
    {g : ℝ → EuclideanSpace ℂ (Fin d)} (hg : Continuous g) {f : IntervalFunctions d α β}
    (hf : f =ᵐ[volume.restrict (Icc α β)] g) :
    ∃ u : ℝ → EuclideanSpace ℂ (Fin d),
      (∀ s, HasDerivAt u (I • (g s - (intervalMass a b : ℂ) • u s)) s) ∧
        conjVector d (u a) = u a ∧ conjVector d (u b) = u b ∧
          intervalInverse a b f =ᵐ[volume.restrict (Icc α β)] (Icc a b).indicator u := by
  have hf' : ∀ᵐ s, s ∈ Icc a b → f s = g s :=
    ((ae_restrict_iff' measurableSet_Icc).1 hf).mono fun s hs h => hs (hI h)
  set P := ∫ σ in a..b, intervalPhase a b σ • g σ with hP
  set w := (1 / 2 : ℝ) • (P - conjVector d P) with hw
  have hc (s : ℝ) : I * conj (intervalPhase a b s) * intervalPhase a b s = I := by
    rw [mul_assoc, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_intervalPhase]
    simp
  have hw1 : conjVector d w = -w := by
    rw [hw, map_smul, map_sub, conjVector_conjVector, ← smul_neg, neg_sub]
  refine ⟨fun s => (I * conj (intervalPhase a b s)) •
    ((∫ σ in a..s, intervalPhase a b σ • g σ) - w), fun s => ?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s => ∫ σ in a..s, intervalPhase a b σ • g σ)
        (intervalPhase a b s • g s) s :=
      (((continuous_intervalPhase a b).smul hg).integral_hasStrictDerivAt a s).hasDerivAt
    have h2 : HasDerivAt (fun s => conj (intervalPhase a b s))
        (conj (intervalMass a b * I * intervalPhase a b s)) s :=
      (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_intervalPhase a b s)
    refine ((h2.const_mul I).smul (h1.sub_const w)).congr_deriv ?_
    have h3 : I * conj (intervalMass a b * I * intervalPhase a b s) =
        -(I * (intervalMass a b * (I * conj (intervalPhase a b s)))) := by
      simp only [map_mul, conj_ofReal, conj_I]
      ring
    rw [smul_smul, hc, h3, smul_smul, smul_sub I, smul_smul I, neg_smul, ← sub_eq_add_neg]
  · simp only [intervalIntegral.integral_same, intervalPhase_left, zero_sub, map_one, mul_one]
    rw [conjVector_smul, map_neg, hw1, neg_neg, conj_I, neg_smul, smul_neg]
  · simp only [intervalPhase_right hab, conj_I, mul_neg, I_mul_I, neg_neg, one_smul]
    rw [map_sub, hw1, hw]
    module
  · refine (coeFn_intervalInverse a b f).trans (.of_forall fun s => ?_)
    by_cases hs : s ∈ Icc a b
    swap
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]
    rw [indicator_of_mem hs, indicator_of_mem hs, intervalSolution_apply,
      phaseIntegral_eq hI hf' hs, phaseIntegral_eq hI hf' (right_mem_Icc.2 hab.le)]

/-- **The inverse is symmetric.** -/
theorem isSymmetric_intervalInverse {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ Icc α β) :
    (intervalInverse a b : IntervalFunctions d α β →L[ℝ] _).toLinearMap.IsSymmetric := by
  have h0 := BoundedContinuousFunction.toLp_denseRange (EuclideanSpace ℂ (Fin d))
    (volume.restrict (Icc α β)) ℝ (p := 2) (by simp)
  refine fun f g => h0.induction_on₂ (p := fun f g => ⟪intervalInverse a b f, g⟫ =
    ⟪f, intervalInverse a b g⟫) (isClosed_eq (by fun_prop) (by fun_prop)) (fun f g => ?_) f g
  have hf := BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (μ := volume.restrict (Icc α β)) f
  have hg := BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (μ := volume.restrict (Icc α β)) g
  obtain ⟨u, hu, hua, hub, hu'⟩ := exists_intervalInverse_eq hab hI f.continuous hf
  obtain ⟨v, hv, hva, hvb, hv'⟩ := exists_intervalInverse_eq hab hI g.continuous hg
  have hd (s : ℝ) : HasDerivAt (fun s => -⟪u s, I • v s⟫) (⟪u s, g s⟫ - ⟪f s, v s⟫) s := by
    refine ((hu s).inner ℝ ((hv s).const_smul I)).neg.congr_deriv ?_
    have h1 := inner_smul_left_eq_conj (intervalMass a b : ℂ) (u s) (v s)
    rw [conj_ofReal] at h1
    rw [smul_smul, I_mul_I, inner_smul_left_eq_conj, Pi.smul_apply, smul_smul, conj_I, neg_mul,
      I_mul_I, neg_neg, neg_smul, one_smul, one_smul, inner_neg_right, inner_sub_right,
      inner_sub_left, h1]
    ring
  have h1 : ∫ s in a..b, (⟪u s, g s⟫ - ⟪f s, v s⟫) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s),
      inner_I_smul_eq_zero hua hva, inner_I_smul_eq_zero hub hvb, sub_self]
    have hu := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
    have hv := continuous_iff_continuousAt.2 fun s => (hv s).continuousAt
    exact ((hu.inner g.continuous).sub (f.continuous.inner hv)).intervalIntegrable a b
  rw [L2.inner_def, L2.inner_def, ← sub_eq_zero, ← integral_sub (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at h1
  have h2 (F : ℝ → ℝ) : ∫ s in Icc a b, F s =
      ∫ s, (Icc a b).indicator F s ∂volume.restrict (Icc α β) := by
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.2 hI]
  refine Eq.trans (integral_congr_ae ?_) ((h2 _).symm.trans h1)
  filter_upwards [hf, hg, hu', hv'] with s h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  by_cases hs : s ∈ Icc a b
  · simp only [indicator_of_mem hs]
  · simp only [indicator_of_notMem hs, inner_zero_left, inner_zero_right, sub_self]

/-- The solutions do not change fast. -/
theorem norm_intervalSolution_sub_le {s s' : ℝ} (hs : s ∈ Icc a b) (f : IntervalFunctions d α β) :
    ‖intervalSolution a b s' f - intervalSolution a b s f‖ ≤
      (√|s' - s| + |intervalMass a b| * |s' - s| * (2 * √(b - a))) * ‖f‖ := by
  have h1 : ‖conj (intervalPhase a b s') - conj (intervalPhase a b s)‖ ≤
      |intervalMass a b| * |s' - s| := by
    rw [← map_sub, RCLike.norm_conj]
    refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hasDerivAt_intervalPhase a b s).hasDerivWithinAt) (fun s _ => ?_) (mem_univ s)
      (mem_univ s')
    rw [norm_mul, norm_mul, norm_I, norm_intervalPhase, mul_one, mul_one, norm_real,
      Real.norm_eq_abs]
  have h2 := norm_intervalSolution_le a b hs f
  rw [intervalSolution_apply, norm_phase_smul] at h2
  set w := (1 / 2 : ℝ) • (phaseIntegral a b b f - conjVector d (phaseIntegral a b b f)) with hw
  have h3 : intervalSolution a b s' f - intervalSolution a b s f =
      (I * conj (intervalPhase a b s')) • (phaseIntegral a b s' f - phaseIntegral a b s f) +
        (I * (conj (intervalPhase a b s') - conj (intervalPhase a b s))) •
          (phaseIntegral a b s f - w) := by
    rw [intervalSolution_apply, intervalSolution_apply, ← hw]
    module
  rw [h3, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_phase_smul]
    exact norm_phaseIntegral_sub_le a b s s' f
  · rw [norm_smul, norm_mul, norm_I, one_mul, mul_assoc]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

/-- **The inverse is compact.** -/
theorem isCompactOperator_intervalInverse (α β : ℝ) :
    IsCompactOperator (intervalInverse α β : IntervalFunctions d α β →L[ℝ] _) := by
  have h0 (f : IntervalFunctions d α β) : intervalInverse α β f =ᵐ[volume.restrict (Icc α β)]
      fun s => intervalSolution α β s f := by
    filter_upwards [coeFn_intervalInverse α β f, ae_restrict_mem measurableSet_Icc] with s h1 h2
    rw [h1, indicator_of_mem h2]
  refine isCompactOperator_of_equicontinuous_rep (intervalInverse α β)
    (LinearMap.pi fun s => (intervalSolution α β s).toLinearMap) (fun _ => .id ℝ _) (Icc α β) 1
    (max (2 * √(β - α)) ‖(intervalInverse α β : IntervalFunctions d α β →L[ℝ] _)‖)
    aestronglyMeasurable_const (fun _ _ => ContinuousLinearMap.norm_id_le)
    (ae_restrict_mem measurableSet_Icc) h0 (fun f s hs => ?_)
    (fun f => (continuous_intervalSolution α β f).aestronglyMeasurable) (fun f => ?_)
    (fun ε hε => ?_) fun ε _ => ?_
  · exact (norm_intervalSolution_le α β hs f).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f))
  · refine (eLpNorm_congr_ae (h0 f).symm).trans_le ?_
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (((intervalInverse α β).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg f)))
  · have h1 : Continuous fun r : ℝ => √|r| + |intervalMass α β| * |r| * (2 * √(β - α)) := by
      fun_prop
    obtain ⟨δ, hδ, h2⟩ := Metric.continuous_iff.1 h1 0 ε hε
    refine ⟨δ, hδ, fun f s hs s' _ h3 => ?_⟩
    have h4 := h2 (s' - s) (by rwa [Real.dist_eq, sub_zero, ← Real.dist_eq, dist_comm])
    simp only [Real.dist_eq, abs_zero, Real.sqrt_zero, mul_zero, zero_mul, add_zero, sub_zero] at h4
    refine (norm_sub_rev _ _).trans_le ((norm_intervalSolution_sub_le α β hs f).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h4.le) (norm_nonneg f)))
  · exact ⟨Icc α β, subset_rfl, measurableSet_Icc, isCompact_Icc.totallyBounded,
      measure_ne_top _ _, fun s hs hs' => absurd hs hs'⟩

end Operator

end FloerAnalysis
