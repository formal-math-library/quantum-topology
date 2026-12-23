/-
The eigensections of `i d/ds` on `[0, 1]` with real boundary values, and their completeness.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Modes on the unit interval

The maps `s ↦ exp (iπns)`, `n : ℤ`, are real at `0` and at `1`, are orthonormal for the real inner
product `∫ Re (f conj g)` and are complete.  They diagonalise the translation invariant
Cauchy-Riemann operators on the strip with real boundary values.

## Main results

* `FloerAnalysis.modeCoeff_stripMode`: orthonormality.
* `FloerAnalysis.eqOn_zero_of_modeCoeff_eq_zero`: a continuous map with vanishing coefficients is
  zero on the interval.
-/

open Set MeasureTheory intervalIntegral
open scoped ComplexConjugate Real

noncomputable section

namespace FloerAnalysis

/-- The map `s ↦ exp (iπns)` of the unit interval. -/
def stripMode (n : ℤ) (s : ℝ) : ℂ := Complex.exp ((π * n * s : ℝ) * Complex.I)

/-- The coefficient of `f` on the mode `n` for the real inner product `∫ Re (f conj g)`. -/
def modeCoeff (n : ℤ) (f : ℝ → ℂ) : ℝ := ∫ s in (0 : ℝ)..1, (f s * conj (stripMode n s)).re

/-- The modes are continuous. -/
@[fun_prop]
lemma continuous_stripMode (n : ℤ) : Continuous (stripMode n) := by
  unfold stripMode; fun_prop

/-- The modes have norm one. -/
@[simp]
lemma norm_stripMode (n : ℤ) (s : ℝ) : ‖stripMode n s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The product of two modes is a mode. -/
lemma stripMode_mul (m n : ℤ) (s : ℝ) :
    stripMode m s * stripMode n s = stripMode (m + n) s := by
  rw [stripMode, stripMode, stripMode, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The conjugate of a mode is the opposite mode. -/
lemma conj_stripMode (n : ℤ) (s : ℝ) : conj (stripMode n s) = stripMode (-n) s := by
  rw [stripMode, stripMode, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf

/-- The mode zero is constant. -/
@[simp]
lemma stripMode_zero (s : ℝ) : stripMode 0 s = 1 := by simp [stripMode]

/-- The real part of a mode is a cosine. -/
lemma re_stripMode (n : ℤ) (s : ℝ) : (stripMode n s).re = Real.cos (π * n * s) :=
  Complex.exp_ofReal_mul_I_re _

/-- The imaginary part of a mode is a sine. -/
lemma im_stripMode (n : ℤ) (s : ℝ) : (stripMode n s).im = Real.sin (π * n * s) :=
  Complex.exp_ofReal_mul_I_im _

/-- The modes are real at the left end. -/
lemma im_stripMode_left (n : ℤ) : (stripMode n 0).im = 0 := by simp [im_stripMode]

/-- The modes are real at the right end. -/
lemma im_stripMode_right (n : ℤ) : (stripMode n 1).im = 0 := by
  rw [im_stripMode, mul_one, mul_comm, Real.sin_int_mul_pi]

/-- The derivative of a mode. -/
lemma hasDerivAt_stripMode (n : ℤ) (s : ℝ) :
    HasDerivAt (stripMode n) ((π * n : ℝ) * Complex.I * stripMode n s) s := by
  have h : HasDerivAt (fun x : ℝ => ((π * n * x : ℝ) : ℂ) * Complex.I)
      ((π * n : ℝ) * Complex.I) s := by
    have h0 : HasDerivAt (fun x : ℝ => π * n * x) (π * n) s := by
      simpa using (hasDerivAt_id s).const_mul (π * n)
    exact h0.ofReal_comp.mul_const Complex.I
  have h' := h.cexp
  rwa [mul_comm (Complex.exp _)] at h'

/-- The integral of the real part of a mode. -/
lemma integral_re_stripMode (n : ℤ) :
    ∫ s in (0 : ℝ)..1, (stripMode n s).re = if n = 0 then 1 else 0 := by
  simp only [re_stripMode]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hc : π * (n : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.2 hn)
    rw [if_neg hn, intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos]
    simp [mul_comm π, Real.sin_int_mul_pi]

/-- The modes are orthonormal. -/
lemma modeCoeff_stripMode (m n : ℤ) :
    modeCoeff n (stripMode m) = if m = n then 1 else 0 := by
  simp only [modeCoeff, conj_stripMode, stripMode_mul]
  rw [integral_re_stripMode]
  simp [add_neg_eq_zero]

/-- The real span of the modes. -/
def modeSpan : Submodule ℝ (ℝ → ℂ) := Submodule.span ℝ (range stripMode)

/-- The span of the modes is stable under multiplication by a mode. -/
lemma mul_stripMode_mem_modeSpan {f : ℝ → ℂ} (hf : f ∈ modeSpan) (n : ℤ) :
    (fun s => f s * stripMode n s) ∈ modeSpan := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, rfl⟩ := hg
    simp only [stripMode_mul]
    exact Submodule.subset_span (mem_range_self (m + n))
  | zero => simp only [Pi.zero_apply, zero_mul]; exact zero_mem _
  | add g h _ _ hg hh =>
    simp only [Pi.add_apply, add_mul]
    exact add_mem hg hh
  | smul a g _ hg =>
    simp only [Pi.smul_apply, smul_mul_assoc]
    exact Submodule.smul_mem _ a hg

/-- The powers of `cos (πs)` are combinations of modes. -/
lemma cos_pow_mem_modeSpan (k : ℕ) :
    (fun s : ℝ => ((Real.cos (π * s) ^ k : ℝ) : ℂ)) ∈ modeSpan := by
  induction k with
  | zero =>
    have h : stripMode 0 ∈ modeSpan := Submodule.subset_span (mem_range_self 0)
    convert h using 1
    ext s; simp
  | succ k ih =>
    have h := Submodule.smul_mem modeSpan (1 / 2 : ℝ)
      (add_mem (mul_stripMode_mem_modeSpan ih 1) (mul_stripMode_mem_modeSpan ih (-1)))
    convert h using 1
    ext s
    simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, re_stripMode, im_stripMode] <;>
      simp [pow_succ]; ring

/-- A polynomial in `cos (πs)` is a combination of modes. -/
lemma eval_cos_mem_modeSpan (P : Polynomial ℝ) :
    (fun s : ℝ => ((P.eval (Real.cos (π * s)) : ℝ) : ℂ)) ∈ modeSpan := by
  have h : (fun s : ℝ => ((P.eval (Real.cos (π * s)) : ℝ) : ℂ)) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k • fun s : ℝ => ((Real.cos (π * s) ^ k : ℝ) : ℂ) := by
    ext s
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  rw [h]
  exact sum_mem fun k _ => Submodule.smul_mem _ _ (cos_pow_mem_modeSpan k)

/-- `i sin (πs)` times a polynomial in `cos (πs)` is a combination of modes. -/
lemma eval_cos_mul_sin_mem_modeSpan (P : Polynomial ℝ) :
    (fun s : ℝ => ((Real.sin (π * s) * P.eval (Real.cos (π * s)) : ℝ) : ℂ) * Complex.I)
      ∈ modeSpan := by
  have h := Submodule.smul_mem modeSpan (1 / 2 : ℝ)
    (sub_mem (mul_stripMode_mem_modeSpan (eval_cos_mem_modeSpan P) 1)
      (mul_stripMode_mem_modeSpan (eval_cos_mem_modeSpan P) (-1)))
  convert h using 1
  ext s
  simp only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    re_stripMode, im_stripMode] <;>
    simp; ring

/-- Continuous functions on the interval are uniform limits of polynomials in `cos (πs)`. -/
lemma exists_eval_cos_near {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |P.eval (Real.cos (π * s)) - u s| < ε := by
  have hc : ContinuousOn (fun x => u (Real.arccos x / π)) (Icc (-1) 1) :=
    hu.comp (Real.continuous_arccos.div_const π).continuousOn fun x _ =>
      ⟨div_nonneg (Real.arccos_nonneg x) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (Real.arccos_le_pi x)⟩
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn _ _ _ hc ε hε
  refine ⟨P, fun s hs => ?_⟩
  have h := hP (Real.cos (π * s)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rwa [Real.arccos_cos (mul_nonneg Real.pi_pos.le hs.1)
    (mul_le_of_le_one_right Real.pi_pos.le hs.2), mul_div_cancel_left₀ _ Real.pi_ne_zero] at h

/-- The integral against a combination of modes of a map with vanishing coefficients vanishes. -/
lemma integral_re_mul_conj_eq_zero {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ n, modeCoeff n f = 0) (hg : g ∈ modeSpan) :
    ∫ s in (0 : ℝ)..1, (f s * conj (g s)).re = 0 := by
  suffices Continuous g ∧ ∫ s in (0 : ℝ)..1, (f s * conj (g s)).re = 0 from this.2
  have hint : ∀ {g : ℝ → ℂ}, Continuous g →
      IntervalIntegrable (fun s => (f s * conj (g s)).re) volume 0 1 := fun hgc =>
    (Complex.continuous_re.comp_continuousOn
      (hf.mul (Complex.continuous_conj.comp hgc).continuousOn)).intervalIntegrable_of_Icc
        zero_le_one
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, rfl⟩ := hg
    exact ⟨continuous_stripMode m, h m⟩
  | zero => exact ⟨continuous_const, by simp⟩
  | add g₁ g₂ _ _ h₁ h₂ =>
    refine ⟨h₁.1.add h₂.1, ?_⟩
    simp only [Pi.add_apply, map_add, mul_add, Complex.add_re]
    rw [integral_add (hint h₁.1) (hint h₂.1), h₁.2, h₂.2, add_zero]
  | smul a g _ hg =>
    refine ⟨hg.1.const_smul a, ?_⟩
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    simp only [mul_left_comm (f _) (a : ℂ), Complex.re_ofReal_mul]
    rw [intervalIntegral.integral_const_mul, hg.2, mul_zero]

/-- A continuous function whose integrals against the polynomials in `cos (πs)` vanish is zero
on the interval. -/
lemma eqOn_zero_of_integral_eval_cos {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (h : ∀ P : Polynomial ℝ, ∫ s in (0 : ℝ)..1, u s * P.eval (Real.cos (π * s)) = 0) :
    EqOn u 0 (Icc 0 1) := by
  have hzero : ∫ s in (0 : ℝ)..1, u s * u s = 0 := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
    obtain ⟨P, hP⟩ := exists_eval_cos_near hu (div_pos hε (by linarith : 0 < C + 1))
    have hPc : ContinuousOn (fun s => u s * P.eval (Real.cos (π * s))) (Icc 0 1) :=
      hu.mul (P.continuous.comp (by fun_prop)).continuousOn
    have e : ∫ s in (0 : ℝ)..1, u s * u s =
        ∫ s in (0 : ℝ)..1, u s * (u s - P.eval (Real.cos (π * s))) := by
      simp only [mul_sub]
      have h2 : ContinuousOn (fun s => u s * u s) (Icc 0 1) := hu.mul hu
      rw [integral_sub (h2.intervalIntegrable_of_Icc zero_le_one)
        (hPc.intervalIntegrable_of_Icc zero_le_one), h P, sub_zero]
    rw [dist_zero_right, e]
    calc ‖∫ s in (0 : ℝ)..1, u s * (u s - P.eval (Real.cos (π * s)))‖
        ≤ C * (ε / (C + 1)) * |(1 : ℝ) - 0| := by
          refine norm_integral_le_of_norm_le_const fun s hs => ?_
          rw [uIoc_of_le zero_le_one] at hs
          have hs' := Ioc_subset_Icc_self hs
          rw [norm_mul]
          exact mul_le_mul (hC s hs') (by rw [Real.norm_eq_abs, abs_sub_comm]; exact (hP s hs').le)
            (norm_nonneg _) hC0
      _ ≤ ε := by
          rw [sub_zero, abs_one, mul_one, ← mul_div_assoc, div_le_iff₀ (by linarith)]
          nlinarith
  intro s hs
  by_contra hne
  refine (integral_pos zero_lt_one (hu.mul hu) (fun x _ => mul_self_nonneg (u x))
    ⟨s, hs, ?_⟩).ne' hzero
  exact mul_self_pos.2 hne

/-- The modes are complete: a continuous map with vanishing coefficients vanishes on the
interval. -/
theorem eqOn_zero_of_modeCoeff_eq_zero {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ n, modeCoeff n f = 0) : EqOn f 0 (Icc 0 1) := by
  have hre : EqOn (fun s => (f s).re) 0 (Icc 0 1) :=
    eqOn_zero_of_integral_eval_cos (Complex.continuous_re.comp_continuousOn hf) fun P => by
      simpa using integral_re_mul_conj_eq_zero hf h (eval_cos_mem_modeSpan P)
  have him : EqOn (fun s => (f s).im * Real.sin (π * s)) 0 (Icc 0 1) :=
    eqOn_zero_of_integral_eval_cos
      ((Complex.continuous_im.comp_continuousOn hf).mul (by fun_prop)) fun P => by
      have h' := integral_re_mul_conj_eq_zero hf h (eval_cos_mul_sin_mem_modeSpan P)
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im] at h'
      simpa [mul_assoc] using h'
  have hIoo : EqOn f 0 (Ioo 0 1) := fun s hs => by
    refine Complex.ext (hre (Ioo_subset_Icc_self hs)) ?_
    have hsin : Real.sin (π * s) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1)
        (mul_lt_of_lt_one_right Real.pi_pos hs.2)).ne'
    simpa [hsin] using him (Ioo_subset_Icc_self hs)
  exact hIoo.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo zero_ne_one).ge

end FloerAnalysis
