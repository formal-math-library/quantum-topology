import Canon.Lemmas.ComplementaryLemmas.PlaneIntegral.Polar
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Integrals of a holomorphic times an antiholomorphic pole

The integrals over discs and rings about `a` of the functions `1 / ((z - a) ^ k (z̄ - b̄))`.
-/

open MeasureTheory Set Real Metric

open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.PlaneIntegral

variable {a b : ℂ} {r R : ℝ} {k : ℕ}

/-- The circle average of the conjugate. -/
theorem circleAverage_conj (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    circleAverage (fun z => conj (f z)) c r = conj (circleAverage f c r) := by
  rw [circleAverage_def, circleAverage_def, Complex.real_smul, Complex.real_smul, map_mul,
    Complex.conj_ofReal, intervalIntegral.integral_of_le two_pi_pos.le,
    intervalIntegral.integral_of_le two_pi_pos.le, integral_conj]

/-- The function `1 / ((z - a) ^ k (z̄ - b̄) ^ l)`. -/
def kernel (k l : ℕ) (a b z : ℂ) : ℂ := ((z - a) ^ k)⁻¹ * conj ((z - b) ^ l)⁻¹

/-- On a circle about `a` an inverse is a multiple of the conjugate. -/
theorem kernel_of_mem_sphere (hr : r ≠ 0) {z : ℂ} (hz : ‖z - a‖ = r) :
    kernel (k + 1) 1 a b z =
      ((r : ℂ) ^ (2 * (k + 1)))⁻¹ * conj ((z - a) / (z - b) * (z - a) ^ k) := by
  have h : (z - a) * conj (z - a) = (r : ℂ) ^ 2 := by rw [Complex.mul_conj', hz]
  have h0 : z - a ≠ 0 := fun h0 => hr (by rw [← hz, h0, norm_zero])
  have h1 : conj (z - a) ≠ 0 := (map_ne_zero _).2 h0
  rw [kernel, pow_mul, ← h, pow_one, map_mul, map_div₀, map_pow, map_inv₀, mul_pow]
  field_simp
  rw [pow_succ']

theorem circleAverage_kernel (hr : 0 < r) : circleAverage (kernel (k + 1) 1 a b) a r =
    ((r : ℂ) ^ (2 * (k + 1)))⁻¹ *
      conj (circleAverage (fun z => (z - a) / (z - b) * (z - a) ^ k) a r) := by
  rw [circleAverage_congr_sphere (f₂ := fun z => ((r : ℂ) ^ (2 * (k + 1)))⁻¹ •
    conj ((z - a) / (z - b) * (z - a) ^ k)) fun z hz => ?_, circleAverage_fun_smul,
    circleAverage_conj, smul_eq_mul]
  rw [mem_sphere_iff_norm, abs_of_pos hr] at hz
  exact kernel_of_mem_sphere hr.ne' hz

/-- The average over a circle about `a` enclosing `b`. -/
theorem circleAverage_kernel_of_lt (hr : ‖b - a‖ < r) :
    circleAverage (kernel (k + 1) 1 a b) a r =
      ((r : ℂ) ^ (2 * (k + 1)))⁻¹ * conj ((b - a) ^ k) := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  have hf : DiffContOnCl ℂ (fun z => (z - a) ^ k) (ball a |r|) :=
    (by fun_prop : Differentiable ℂ fun z => (z - a) ^ k).diffContOnCl
  rw [circleAverage_kernel hr0]
  have h := hf.circleAverage_smul_div (w := b) (by rwa [mem_ball_iff_norm, abs_of_pos hr0])
  simp only [smul_eq_mul] at h
  rw [h]

/-- The average over a circle about `a` not enclosing `b`. -/
theorem circleAverage_kernel_of_gt (hr0 : 0 < r) (hr : r < ‖b - a‖) :
    circleAverage (kernel (k + 1) 1 a b) a r = 0 := by
  have hne : ∀ z ∈ closedBall a |r|, z - b ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    rw [h, mem_closedBall_iff_norm, abs_of_pos hr0] at hz
    linarith
  have hf : DifferentiableOn ℂ (fun z => (z - a) / (z - b) * (z - a) ^ k) (closedBall a |r|) :=
    ((by fun_prop : DifferentiableOn ℂ (fun z => z - a) _).div (by fun_prop) hne).mul (by fun_prop)
  rw [circleAverage_kernel hr0,
    DiffContOnCl.circleAverage (hf.mono closure_ball_subset_closedBall).diffContOnCl]
  simp

/-- A simple pole is integrable on bounded sets. -/
theorem integrableOn_inv_norm_sub (a c : ℂ) (R : ℝ) :
    IntegrableOn (fun z => ‖z - a‖⁻¹) (ball c R) := by
  have h : LocallyIntegrable fun z : ℂ => ‖z‖⁻¹ :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp [Complex.finrank_real_complex])
      (by simp [Complex.finrank_real_complex])
      (Filter.Eventually.of_forall fun z => by simp [rpow_neg_one]) (by fun_prop)
  have h1 := (h.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) (R + ‖a‖ + ‖c‖)))
  have h2 := ((integrable_indicator_iff isClosed_closedBall.measurableSet).2 h1).comp_sub_right a
  refine ((h2.integrableOn (s := ball c R)).congr_fun (fun z hz => ?_) measurableSet_ball)
  rw [mem_ball_iff_norm] at hz
  refine indicator_of_mem ?_ _
  rw [mem_closedBall_zero_iff]
  have := norm_add_le (z - c) (c - a)
  have := norm_sub_le c a
  rw [sub_add_sub_cancel] at *
  linarith

theorem norm_kernel (k l : ℕ) (a b z : ℂ) :
    ‖kernel k l a b z‖ = (‖z - a‖ ^ k)⁻¹ * (‖z - b‖ ^ l)⁻¹ := by
  rw [kernel, norm_mul, norm_inv, norm_pow, RCLike.norm_conj, norm_inv, norm_pow]

theorem measurable_kernel (k l : ℕ) (a b : ℂ) : Measurable (kernel k l a b) := by
  unfold kernel
  exact (by fun_prop : Measurable fun z : ℂ => ((z - a) ^ k)⁻¹).mul
    (Complex.continuous_conj.measurable.comp (by fun_prop))

/-- The kernels are integrable on bounded sets away from the poles. -/
theorem integrableOn_kernel_of_le (k l : ℕ) {c : ℂ} {δ : ℝ} {S : Set ℂ} (hδ : 0 < δ)
    (hS : MeasurableSet S) (hR : S ⊆ ball c R) (ha : ∀ z ∈ S, δ ≤ ‖z - a‖)
    (hb : ∀ z ∈ S, δ ≤ ‖z - b‖) : IntegrableOn (kernel k l a b) S := by
  refine Measure.integrableOn_of_bounded (M := (δ ^ k)⁻¹ * (δ ^ l)⁻¹)
    ((measure_mono hR).trans_lt measure_ball_lt_top).ne
    (measurable_kernel k l a b).aestronglyMeasurable (ae_restrict_of_forall_mem hS fun z hz => ?_)
  have h1 := ha z hz
  have h2 := hb z hz
  rw [norm_kernel]
  gcongr

/-- The integrability of the kernels on an annulus about `a`. -/
theorem integrableOn_kernel (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    IntegrableOn (kernel (k + 1) 1 a b) (annulus a δ R) := by
  have hsub : annulus a δ R ⊆ ball a R := fun z hz => mem_ball_iff_norm.2 hz.2
  refine Integrable.mono' (((integrableOn_inv_norm_sub b a R).const_mul
    (δ ^ (k + 1))⁻¹).mono_measure (Measure.restrict_mono hsub le_rfl))
    (measurable_kernel _ _ a b).aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_annulus a δ R) fun z hz => ?_)
  have := hz.1
  rw [norm_kernel, pow_one]
  gcongr

/-- The integral of a kernel over an annulus, as a radial integral. -/
theorem setIntegral_kernel (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∫ z in annulus a δ R, kernel (k + 1) 1 a b z =
      ∫ r in Ioo (max δ ‖b - a‖) R, ((2 * π * r : ℝ) : ℂ) *
        (((r : ℂ) ^ (2 * (k + 1)))⁻¹ * conj ((b - a) ^ k)) := by
  rw [setIntegral_annulus hδ.le (integrableOn_kernel a b hδ R),
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton ‖b - a‖)] with r hr
  by_cases hr' : r ∈ Ioo δ R
  · rw [indicator_of_mem hr']
    rcases lt_or_gt_of_ne (show r ≠ ‖b - a‖ from hr) with h | h
    · rw [indicator_of_notMem fun h' => h.not_gt ((le_max_right _ _).trans_lt h'.1),
        circleAverage_kernel_of_gt (hδ.trans hr'.1) h, mul_zero]
    · rw [indicator_of_mem (show r ∈ Ioo (max δ ‖b - a‖) R from ⟨max_lt hr'.1 h, hr'.2⟩),
        circleAverage_kernel_of_lt h]
  · rw [indicator_of_notMem hr',
      indicator_of_notMem fun h' => hr' ⟨(le_max_left _ _).trans_lt h'.1, h'.2⟩]

/-- The integral of two simple poles over an annulus. -/
theorem setIntegral_kernel_one (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) (hR : max δ ‖b - a‖ ≤ R) :
    ∫ z in annulus a δ R, kernel 1 1 a b z =
      ((2 * π * (log R - log (max δ ‖b - a‖)) : ℝ) : ℂ) := by
  have h0 : 0 < max δ ‖b - a‖ := lt_max_of_lt_left hδ
  have h := setIntegral_kernel (k := 0) a b hδ R
  rw [zero_add] at h
  rw [h, ← log_div (h0.trans_le hR).ne' h0.ne', ← integral_inv_of_pos h0 (h0.trans_le hR),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal,
    intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h0.trans hr.1).ne'
  push_cast
  rw [pow_zero, map_one]
  field_simp

/-- The radial integral of the inverse fourth power. -/
theorem setIntegral_inv_pow_four {ρ : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R) :
    ∫ r in Ioo ρ R, ((2 * π * r : ℝ) : ℂ) * ((r : ℂ) ^ 4)⁻¹ =
      ((π * ((ρ ^ 2)⁻¹ - (R ^ 2)⁻¹) : ℝ) : ℂ) := by
  have h1 := integral_zpow (a := ρ) (b := R) (n := -3) (Or.inr ⟨by norm_num, fun h => by
    rw [uIcc_of_le hR] at h
    exact hρ.not_ge h.1⟩)
  rw [setIntegral_congr_fun (g := fun r : ℝ => ((2 * π * r ^ (-3 : ℤ) : ℝ) : ℂ)) measurableSet_Ioo
    fun r hr => ?_, integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul, h1]
  · congr 1
    norm_num [zpow_neg]
    ring
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ.trans hr.1).ne'
    dsimp only
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    push_cast
    field_simp

/-- The integral of a double and a simple pole over an annulus. -/
theorem setIntegral_kernel_two (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) (hR : max δ ‖b - a‖ ≤ R) :
    ∫ z in annulus a δ R, kernel 2 1 a b z =
      ((π * ((max δ ‖b - a‖ ^ 2)⁻¹ - (R ^ 2)⁻¹) : ℝ) : ℂ) * conj (b - a) := by
  have h := setIntegral_kernel (k := 1) a b hδ R
  simp only [pow_one, ← mul_assoc] at h
  rw [← setIntegral_inv_pow_four (lt_max_of_lt_left hδ) hR, ← integral_mul_const]
  exact h

/-- The integral of two double poles at the same point over an annulus. -/
theorem setIntegral_kernel_self (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) :
    ∫ z in annulus a δ R, kernel 2 2 a a z = ((π * ((δ ^ 2)⁻¹ - (R ^ 2)⁻¹) : ℝ) : ℂ) := by
  have hf : IntegrableOn (kernel 2 2 a a) (annulus a δ R) :=
    integrableOn_kernel_of_le 2 2 hδ (measurableSet_annulus a δ R)
      (fun z hz => mem_ball_iff_norm.2 hz.2) (fun z hz => hz.1.le) fun z hz => hz.1.le
  rw [setIntegral_annulus hδ.le hf, ← setIntegral_inv_pow_four hδ hR]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := hδ.trans hr.1
  rw [circleAverage_congr_sphere (f₂ := fun _ => ((r : ℂ) ^ 4)⁻¹) fun z hz => ?_,
    circleAverage_const]
  rw [mem_sphere_iff_norm, abs_of_pos hr0] at hz
  rw [kernel, map_inv₀, map_pow, ← mul_inv, ← mul_pow, Complex.mul_conj', hz, ← pow_mul]

end ComplementaryLemmas.PlaneIntegral
