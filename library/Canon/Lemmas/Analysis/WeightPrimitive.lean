/-
The odd primitive of an even weight.
-/
import Canon.Lemmas.LatticeDynamics.FilterDecay
import Canon.Lemmas.LatticeDynamics.StretchedExp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The odd primitive of an even weight

For an integrable weight `w` the function `t ↦ sign t * ∫_{|t|}^∞ w` is odd; it decays like the
stretched exponential if `w` does, and when `w` is even of integral one its Fourier integral at a
frequency `c` where that of `w` vanishes is `i / c`.

* `weightPrimitive_le_exp`: the decay.
* `integral_weightPrimitive_mul_exp`: the Fourier integral.
-/

open MeasureTheory Filter Set Real
open scoped Topology

variable {w : ℝ → ℝ}

/-- The primitive is odd. -/
theorem weightPrimitive_neg (w : ℝ → ℝ) (t : ℝ) :
    Real.sign (-t) * ∫ u in Ioi |-t|, w u = -(Real.sign t * ∫ u in Ioi |t|, w u) := by
  rw [Real.sign_neg, abs_neg, neg_mul]

/-- The primitive of an integrable weight is measurable. -/
theorem aestronglyMeasurable_weightPrimitive (hw : Integrable w) :
    AEStronglyMeasurable (fun t => Real.sign t * ∫ u in Ioi |t|, w u) volume := by
  have hsign : Measurable Real.sign :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have htail : Continuous fun T => ∫ u in Ioi T, w u := by
    have h : (fun T => ∫ u in Ioi T, w u) =
        fun T => (∫ u in Ioi 0, w u) - ∫ u in (0 : ℝ)..T, w u := funext fun T => by
      rw [← intervalIntegral.integral_interval_add_Ioi (a := (0 : ℝ)) (b := T) hw.integrableOn
        hw.integrableOn, add_sub_cancel_left]
    rw [h]
    exact continuous_const.sub (intervalIntegral.continuous_primitive
      (fun a b => hw.intervalIntegrable) 0)
  exact hsign.aestronglyMeasurable.mul (htail.comp continuous_abs).aestronglyMeasurable

/-- The primitive decays like the stretched exponential when the weight does. -/
theorem weightPrimitive_le_exp {K η : ℝ} (hη : 0 < η) (hw : Integrable w)
    (hdec : ∀ t, |w t| ≤ K * exp (-(η * LatticeDynamics.logDampedExponent |t|))) :
    Integrable (fun t => Real.sign t * ∫ u in Ioi |t|, w u) ∧ ∃ C > 0, ∀ t,
      |Real.sign t * ∫ u in Ioi |t|, w u| ≤
        C * exp (-(η / 2 * LatticeDynamics.logDampedExponent |t|)) := by
  obtain ⟨C, hC, hbound⟩ := LatticeDynamics.exists_abs_le_exp_of_tail_integral
    (W := fun t => Real.sign t * ∫ u in Ioi |t|, w u) (w := w) hη
    (fun t ht => by simpa [abs_of_pos ht] using hdec t) (weightPrimitive_neg w)
    (fun t ht => by rw [Real.sign_of_pos ht, one_mul, abs_of_pos ht])
  refine ⟨?_, C, hC, hbound⟩
  have h := LatticeDynamics.integrable_pow_mul_of_abs_le_exp (half_pos hη)
    (aestronglyMeasurable_weightPrimitive hw) hbound 0
  exact (integrable_norm_iff (aestronglyMeasurable_weightPrimitive hw)).1
    (by simpa [Real.norm_eq_abs] using h)

/-- The Fourier integral of the primitive of an even weight of integral one at a frequency where
that of the weight vanishes. -/
theorem integral_weightPrimitive_mul_exp (hw : Integrable w)
    (hmom : Integrable fun u => |u| * |w u|)
    (heven : ∀ t, w (-t) = w t) (hone : ∫ t, w t = 1) {c : ℝ} (hc : c ≠ 0)
    (hzero : ∫ t, (w t : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0) :
    ∫ t, ((Real.sign t * ∫ u in Ioi |t|, w u : ℝ) : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) =
      Complex.I / c := by
  set e : ℝ → ℂ := fun t => Complex.exp ((c * t : ℝ) * Complex.I) with he
  have hec : Continuous e := by fun_prop
  have hnorm : ∀ t, ‖e t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  have hsign : Measurable Real.sign :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  set F : ℝ → ℝ → ℂ := fun t u =>
    (Ioi |t|).indicator (fun u => ((Real.sign t : ℂ) * e t) * (w u : ℂ)) u with hF
  have hset : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2} :=
    measurableSet_lt measurable_fst.norm measurable_snd
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    have h : Function.uncurry F = {p : ℝ × ℝ | |p.1| < p.2}.indicator
        fun p => ((Real.sign p.1 : ℂ) * e p.1) * (w p.2 : ℂ) := funext fun p => rfl
    rw [h]
    exact (((Complex.measurable_ofReal.comp hsign).mul hec.measurable).aestronglyMeasurable.comp_fst
      |>.mul hw.ofReal.aestronglyMeasurable.comp_snd).indicator hset
  have hFnorm : ∀ t u, ‖F t u‖ ≤ (Ioo (-u) u).indicator (fun _ => |w u|) t := by
    intro t u
    simp only [hF]
    by_cases h : u ∈ Ioi |t|
    · rw [indicator_of_mem h, indicator_of_mem (show t ∈ Ioo (-u) u from abs_lt.1 h), norm_mul,
        norm_mul, hnorm, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (by rcases Real.sign_apply_eq t with h | h | h <;> simp [h])
    · rw [indicator_of_notMem h, norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff' hmeas).2 ⟨.of_forall fun u => ?_, ?_⟩
    · refine (((integrableOn_const (s := Ioo (-u) u) (C := |w u|) measure_Ioo_lt_top.ne)
        ).integrable_indicator measurableSet_Ioo).mono' ?_ (.of_forall fun t => hFnorm t u)
      have h : (fun t => Function.uncurry F (t, u)) = {t : ℝ | |t| < u}.indicator
          fun t => ((Real.sign t : ℂ) * e t) * (w u : ℂ) := funext fun t => rfl
      rw [h]
      exact ((((Complex.measurable_ofReal.comp hsign).mul hec.measurable).mul_const _).indicator
        (measurableSet_lt measurable_norm measurable_const)).aestronglyMeasurable
    · refine (hmom.const_mul 2).mono' ?_ (.of_forall fun u => ?_)
      · exact hmeas.prod_swap.norm.integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
          ((integrableOn_const (s := Ioo (-u) u) (C := |w u|) measure_Ioo_lt_top.ne
            ).integrable_indicator measurableSet_Ioo)
          (.of_forall fun t => hFnorm t u)).trans ?_
        rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
          smul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (max_le ?_ (by positivity)) (abs_nonneg _)
        linarith [le_abs_self u]
  have hcI : (c : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hc) Complex.I_ne_zero
  have hder : ∀ t, HasDerivAt (fun t => e t / ((c : ℂ) * Complex.I)) (e t) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul c).ofReal_comp.mul_const Complex.I).cexp
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    refine (h.div_const ((c : ℂ) * Complex.I)).congr_deriv ?_
    simp only [he, id, mul_one]
    field_simp
  have hinner : ∀ u, ∫ t, F t u =
       (Ioi (0 : ℝ)).indicator (fun u => (e u + e (-u) - 2) * (w u : ℂ) / ((c : ℂ) * Complex.I))
        u := by
    intro u
    rcases le_or_gt u 0 with hu | hu
    · rw [indicator_of_notMem (by simp [hu])]
      refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
      exact indicator_of_notMem (fun h => absurd ((abs_nonneg t).trans_lt h) (not_lt.2 hu)) _
    · rw [indicator_of_mem (mem_Ioi.2 hu)]
      have h : (fun t => F t u) =
          fun t => (Ioo (-u) u).indicator (fun t => (Real.sign t : ℂ) * e t) t * (w u : ℂ) := by
        funext t
        simp only [hF]
        by_cases h : u ∈ Ioi |t|
        · rw [indicator_of_mem h, indicator_of_mem (show t ∈ Ioo (-u) u from abs_lt.1 h)]
        · rw [indicator_of_notMem h, indicator_of_notMem
            (show t ∉ Ioo (-u) u from fun h' => h (abs_lt.2 h')), zero_mul]
      have hint : IntegrableOn (fun t => (Real.sign t : ℂ) * e t) (Ioc (-u) u) :=
        Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
          ((Complex.measurable_ofReal.comp hsign).mul hec.measurable).aestronglyMeasurable
          (M := 1) (.of_forall fun t => by
            simp only [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
            rcases Real.sign_apply_eq t with h | h | h <;> simp [h])
      have hi1 : IntervalIntegrable (fun t => (Real.sign t : ℂ) * e t) volume (-u) 0 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
          (hint.mono_set (Ioc_subset_Ioc le_rfl hu.le))
      have hi2 : IntervalIntegrable (fun t => (Real.sign t : ℂ) * e t) volume 0 u :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).2
          (hint.mono_set (Ioc_subset_Ioc (by linarith) le_rfl))
      have h1 : ∫ t in (-u)..0, (Real.sign t : ℂ) * e t = ∫ t in (-u)..0, -e t := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht hmem
        rw [uIoc_of_le (by linarith)] at hmem
        rw [Real.sign_of_neg (lt_of_le_of_ne hmem.2 ht), Complex.ofReal_neg, Complex.ofReal_one,
          neg_one_mul]
      have h2 : ∫ t in (0 : ℝ)..u, (Real.sign t : ℂ) * e t = ∫ t in (0 : ℝ)..u, e t := by
        refine intervalIntegral.integral_congr_ae (.of_forall fun t hmem => ?_)
        rw [uIoc_of_le hu.le] at hmem
        rw [Real.sign_of_pos hmem.1, Complex.ofReal_one, one_mul]
      rw [h, integral_mul_const, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2,
        intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
          (hec.intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
          (hec.intervalIntegrable _ _),
        show e 0 = 1 by simp [he]]
      ring
  have hwe : Integrable fun u => (w u : ℂ) * e u := hw.norm.mono'
    (hw.ofReal.aestronglyMeasurable.mul hec.aestronglyMeasurable)
    (.of_forall fun u => by simp [hnorm u])
  have hhalf : ∫ u in Ioi (0 : ℝ), w u = 1 / 2 := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) w
    simp only [heven, neg_zero] at h1
    have h2 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hw.integrableOn hw.integrableOn
    rw [← h1, hone] at h2
    linarith
  have hfold : (∫ u in Ioi (0 : ℝ), (w u : ℂ) * e u) + ∫ u in Ioi (0 : ℝ), (w u : ℂ) * e (-u)
      = 0 := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) fun u => (w u : ℂ) * e u
    simp only [heven, neg_zero] at h1
    rw [h1, add_comm, intervalIntegral.integral_Iic_add_Ioi hwe.integrableOn hwe.integrableOn]
    exact hzero
  have hwe' : Integrable fun u => (w u : ℂ) * e (-u) := by
    simpa [heven] using hwe.comp_neg
  calc ∫ t, ((Real.sign t * ∫ u in Ioi |t|, w u : ℝ) : ℂ) * e t
      = ∫ t, ∫ u, F t u := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [hF]
        rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_complex_ofReal,
          Complex.ofReal_mul]
        ring
    _ = ∫ u, ∫ t, F t u := integral_integral_swap hFint
    _ = ∫ u in Ioi (0 : ℝ), (e u + e (-u) - 2) * (w u : ℂ) / ((c : ℂ) * Complex.I) := by
        simp only [hinner]
        exact integral_indicator measurableSet_Ioi
    _ = ((∫ u in Ioi (0 : ℝ), (w u : ℂ) * e u) + (∫ u in Ioi (0 : ℝ), (w u : ℂ) * e (-u)) -
          2 * ((∫ u in Ioi (0 : ℝ), w u : ℝ) : ℂ)) / ((c : ℂ) * Complex.I) := by
        rw [← integral_complex_ofReal, ← integral_const_mul,
          ← integral_add hwe.integrableOn hwe'.integrableOn,
          ← integral_sub (f := fun u => (w u : ℂ) * e u + (w u : ℂ) * e (-u))
            (g := fun u => (2 : ℂ) * (w u : ℂ))
            (hwe.integrableOn.add hwe'.integrableOn) (hw.ofReal.integrableOn.const_mul 2),
          ← integral_div]
        refine integral_congr_ae (.of_forall fun u => ?_)
        ring
    _ = Complex.I / c := by
        rw [hfold, hhalf]
        have : (c : ℂ) ≠ 0 := by exact_mod_cast hc
        push_cast
        field_simp
        linear_combination -Complex.I_sq
