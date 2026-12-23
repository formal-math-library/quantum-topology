/-
The Fourier integral of a tail integral.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Fourier integral of a tail integral

Integration by parts for the tail integral of an integrable function, without a moment.

* `tendsto_integral_tail_mul_exp`
-/

open MeasureTheory Filter Set
open scoped Topology

/-- The Fourier integral over `[0, T]` of the tail integral of an integrable function tends to the
integral of the function against the primitive of the exponential. -/
theorem tendsto_integral_tail_mul_exp {w : ℝ → ℝ} (hw : Integrable w) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
        ((∫ u in Ioi t, w u : ℝ) : ℂ) * Complex.exp (Complex.I * c * t)) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ),
        (w u : ℂ) * ((Complex.exp (Complex.I * c * u) - 1) / (Complex.I * c)))) := by
  set e : ℝ → ℂ := fun t => Complex.exp (Complex.I * c * t) with he
  have hcI : Complex.I * (c : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hc)
  have hec : Continuous e := by fun_prop
  have hnorm : ∀ t, ‖e t‖ = 1 := fun t => by simp [he, Complex.norm_exp]
  have hprim : ∀ a : ℝ, 0 ≤ a → ∫ t in (0 : ℝ)..a, e t = (e a - 1) / (Complex.I * c) := by
    intro a _
    simp only [he, integral_exp_mul_complex hcI, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hkey : ∀ T : ℝ, 0 ≤ T → ∫ t in (0 : ℝ)..T, ((∫ u in Ioi t, w u : ℝ) : ℂ) * e t =
      ∫ u in Ioi (0 : ℝ), (w u : ℂ) * ((e (min T u) - 1) / (Complex.I * c)) := by
    intro T hT
    set G : ℝ → ℝ → ℂ := fun t u => (Ioi t).indicator (fun u => (w u : ℂ) * e t) u with hG
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have hGint : Integrable (Function.uncurry G) ((volume.restrict (Ioc 0 T)).prod volume) := by
      have h1 : Integrable (fun p : ℝ × ℝ => (w p.2 : ℂ) * e p.1)
          ((volume.restrict (Ioc 0 T)).prod volume) := by
        have := (hec.integrableOn_Ioc (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := T)).integrable.mul_prod
          (hw.ofReal (𝕜 := ℂ))
        simpa [mul_comm] using this
      have h2 : Function.uncurry G =
          {p : ℝ × ℝ | p.1 < p.2}.indicator fun p => (w p.2 : ℂ) * e p.1 := funext fun p => rfl
      rw [h2]
      exact h1.indicator hset
    rw [intervalIntegral.integral_of_le hT]
    calc ∫ t in Ioc 0 T, ((∫ u in Ioi t, w u : ℝ) : ℂ) * e t
        = ∫ t in Ioc 0 T, ∫ u, G t u := by
          refine integral_congr_ae (.of_forall fun t => ?_)
          simp only [hG]
          rw [integral_indicator measurableSet_Ioi, ← integral_complex_ofReal, integral_mul_const]
      _ = ∫ u, ∫ t in Ioc 0 T, G t u := integral_integral_swap hGint
      _ = _ := by
          rw [← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae ((Measure.ae_ne volume T).mono fun u hu => ?_)
          have h3 : (fun t => G t u) = fun t => (Iio u).indicator (fun t => (w u : ℂ) * e t) t := by
            funext t
            simp only [hG, indicator, mem_Ioi, mem_Iio]
          simp only [h3]
          rw [setIntegral_indicator measurableSet_Iio, integral_const_mul]
          rcases le_or_gt u 0 with h0 | h0
          · rw [indicator_of_notMem (by simp [h0]), show Ioc (0 : ℝ) T ∩ Iio u = ∅ by
              ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_empty_iff_false, iff_false]
              rintro ⟨⟨h1, -⟩, h2⟩; linarith]
            simp
          · rw [indicator_of_mem (mem_Ioi.2 h0), ← hprim _ (le_min hT h0.le),
              intervalIntegral.integral_of_le (le_min hT h0.le)]
            congr 1
            refine setIntegral_congr_set ?_
            rcases lt_or_gt_of_ne hu with h | h
            · rw [min_eq_right h.le]
              refine (Measure.ae_ne volume u).mono fun x hx => ?_
              apply propext
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨h1.1, le_of_lt h2⟩
              · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans h.le⟩, lt_of_le_of_ne h2 hx⟩
            · rw [min_eq_left h.le]
              refine .of_forall fun x => ?_
              apply propext
              constructor
              · rintro ⟨h1, _⟩; exact h1
              · intro h1; exact ⟨h1, lt_of_le_of_lt h1.2 h⟩
  have hlim : Tendsto (fun T : ℝ => ∫ u in Ioi (0 : ℝ),
      (w u : ℂ) * ((e (min T u) - 1) / (Complex.I * c))) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), (w u : ℂ) * ((e u - 1) / (Complex.I * c)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => |w u| * (2 / ‖Complex.I * (c : ℂ)‖)) (.of_forall fun T => ?_)
      (.of_forall fun T => .of_forall fun u => ?_) (hw.abs.mul_const _).integrableOn
      (.of_forall fun u => ?_)
    · exact (hw.ofReal (𝕜 := ℂ)).aestronglyMeasurable.restrict.mul
        ((((hec.comp (continuous_const.min continuous_id)).sub continuous_const).div_const
          _).aestronglyMeasurable)
    · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      calc ‖e (min T u) - 1‖ ≤ ‖e (min T u)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hnorm, norm_one]; norm_num
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop u] with T hT
      rw [min_eq_right hT]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT using (hkey T hT).symm
