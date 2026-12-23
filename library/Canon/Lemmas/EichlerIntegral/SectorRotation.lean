import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Rotating a ray of integration

A ray from `0` becomes a horizontal line in the logarithmic coordinate, so Cauchy's theorem for
rectangles rotates rays of integration across sectors.

## Main results

* `EichlerIntegral.integral_line_eq_ray`
* `EichlerIntegral.integral_Ioi_eq_rotate`
-/

noncomputable section

open Complex Filter Topology MeasureTheory Set

namespace EichlerIntegral

variable {h : ℂ → ℂ}

/-- The exponential splits into modulus and phase. -/
theorem exp_ofReal_add (x y : ℝ) :
    cexp ((x : ℂ) + y * I) = cexp ((y : ℂ) * I) * (Real.exp x : ℂ) := by
  rw [Complex.exp_add, ofReal_exp]
  ring

/-- A ray in the logarithmic coordinate. -/
theorem integral_line_eq_ray (h : ℂ → ℂ) (y : ℝ) :
    ∫ x : ℝ, h (cexp (x + y * I)) * cexp (x + y * I) =
      ∫ s in Ioi (0 : ℝ), h (cexp (y * I) * s) * cexp (y * I) := by
  rw [← setIntegral_univ, ← Real.range_exp, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun MeasurableSet.univ fun x _ => ?_
  simp only [exp_ofReal_add, abs_of_pos (Real.exp_pos x), Complex.real_smul]
  ring

/-- Integrability on a line in the logarithmic coordinate, given exponential decay on the ray. -/
theorem integrable_line {y C : ℝ}
    (hc : ∀ x : ℝ, ContinuousAt h (cexp (x + y * I)))
    (hb : ∀ x : ℝ, ‖h (cexp (x + y * I))‖ ≤ C * Real.exp (-Real.exp x)) :
    Integrable fun x : ℝ => h (cexp (x + y * I)) * cexp (x + y * I) := by
  have hray : IntegrableOn (fun s : ℝ => h (cexp (y * I) * s) * cexp (y * I)) (Ioi 0) := by
    refine ((integrableOn_exp_neg_Ioi 0).const_mul C).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun s hs => ContinuousAt.continuousWithinAt ?_)
        measurableSet_Ioi
      refine ContinuousAt.mul (ContinuousAt.comp ?_ (by fun_prop)) continuousAt_const
      have := hc (Real.log s)
      rwa [exp_ofReal_add, Real.exp_log hs] at this
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
      have := hb (Real.log s)
      rw [exp_ofReal_add, Real.exp_log hs] at this
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
      simpa using this
  rw [← Real.range_exp, ← image_univ, integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn, integrableOn_univ] at hray
  refine hray.congr (Eventually.of_forall fun x => ?_)
  simp only [exp_ofReal_add, abs_of_pos (Real.exp_pos x), Complex.real_smul]
  ring

/-- The logarithmic integrand tends to zero at both ends. -/
theorem tendsto_exp_mul_exp_neg_exp :
    Tendsto (fun x : ℝ => Real.exp x * Real.exp (-Real.exp x)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => Real.exp x * Real.exp (-Real.exp x)) atBot (𝓝 0) := by
  constructor
  · have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp Real.tendsto_exp_atTop
    simpa [Function.comp_def] using this
  · have := Real.tendsto_exp_atBot.mul
      (((Real.continuous_exp.comp continuous_neg).tendsto 0).comp Real.tendsto_exp_atBot)
    simpa [Function.comp_def] using this

/-- **Rotation of a ray.** A function differentiable on a sector and decaying exponentially has
equal integrals along the two sides. -/
theorem integral_Ioi_eq_rotate {β C : ℝ}
    (hd : ∀ w : ℂ, w.im ∈ uIcc 0 β → DifferentiableAt ℂ h (cexp w))
    (hb : ∀ w : ℂ, w.im ∈ uIcc 0 β → ‖h (cexp w)‖ ≤ C * Real.exp (-Real.exp w.re)) :
    ∫ s in Ioi (0 : ℝ), h s = ∫ s in Ioi (0 : ℝ), h (cexp (β * I) * s) * cexp (β * I) := by
  set g : ℂ → ℂ := fun w => h (cexp w) * cexp w
  have hline : ∀ y ∈ uIcc 0 β, Integrable fun x : ℝ => g (x + y * I) := fun y hy =>
    integrable_line (C := C) (fun x => (hd _ (by simpa using hy)).continuousAt)
      fun x => by simpa using hb ((x : ℂ) + y * I) (by simpa using hy)
  have hg : ∀ (x y : ℝ), y ∈ uIcc 0 β →
      ‖g (x + y * I)‖ ≤ C * (Real.exp x * Real.exp (-Real.exp x)) := fun x y hy => by
    have := hb ((x : ℂ) + y * I) (by simpa using hy)
    rw [norm_mul, norm_exp]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at this ⊢
    calc _ ≤ C * Real.exp (-Real.exp x) * Real.exp x :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by ring
  have hrect : ∀ T : ℝ, (∫ x : ℝ in -T..T, g (x + (0 : ℝ) * I)) -
      (∫ x : ℝ in -T..T, g (x + β * I)) + I * (∫ y : ℝ in (0 : ℝ)..β, g (T + y * I)) -
        I * ∫ y : ℝ in (0 : ℝ)..β, g (-T + y * I) = 0 := by
    intro T
    have := integral_boundary_rect_eq_zero_of_differentiableOn g ((-T : ℝ) : ℂ) (T + β * I)
      fun w hw => ((hd w (by simpa using (mem_reProdIm.1 hw).2)).comp w
        differentiableAt_exp |>.mul differentiableAt_exp).differentiableWithinAt
    simpa [smul_eq_mul] using this
  have hT : ∀ {σ : ℝ}, Tendsto (fun T : ℝ => σ * T) atTop atTop ∨
      Tendsto (fun T : ℝ => σ * T) atTop atBot →
      Tendsto (fun T : ℝ => ∫ y : ℝ in (0 : ℝ)..β, g ((σ * T : ℝ) + y * I)) atTop (𝓝 0) := by
    intro σ hσ
    refine squeeze_zero_norm (fun T => intervalIntegral.norm_integral_le_of_norm_le_const
      fun y hy => hg (σ * T) y (uIoc_subset_uIcc hy)) ?_
    have h0 : Tendsto (fun T : ℝ => Real.exp (σ * T) * Real.exp (-Real.exp (σ * T)))
        atTop (𝓝 0) :=
      hσ.elim (fun h => tendsto_exp_mul_exp_neg_exp.1.comp h)
        fun h => tendsto_exp_mul_exp_neg_exp.2.comp h
    simpa using (h0.const_mul C).mul_const |β - 0|
  have h1 := hT (σ := 1) (Or.inl (tendsto_id.congr fun T => (one_mul T).symm))
  have h2 := hT (σ := -1) (Or.inr (by simpa using tendsto_neg_atTop_atBot))
  have hlim := ((((intervalIntegral_tendsto_integral (hline 0 left_mem_uIcc)
      tendsto_neg_atTop_atBot tendsto_id).sub (intervalIntegral_tendsto_integral
      (hline β right_mem_uIcc) tendsto_neg_atTop_atBot tendsto_id)).add
      (h1.const_mul I)).sub (h2.const_mul I))
  have hzero := tendsto_nhds_unique (hlim.congr fun T => by simpa using hrect T)
    tendsto_const_nhds
  rw [mul_zero, add_zero, sub_zero, sub_eq_zero, integral_line_eq_ray,
    integral_line_eq_ray] at hzero
  simpa using hzero

end EichlerIntegral
