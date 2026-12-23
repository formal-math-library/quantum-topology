/-
The winding number of a closed curve as an integral.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The winding number as an integral

The number of times that a closed curve without zeros turns round the origin is the integral of the
differential of its argument. The curve need not be differentiable at countably many points.

* `EmbeddedContact.Ends.HasWinding.integral_eq`: the formula.
-/

open Complex Filter Topology MeasureTheory

namespace EmbeddedContact.Ends

/-- The winding number of a closed curve is the integral of the differential of the argument. -/
theorem HasWinding.integral_eq {f : ℝ → ℂ} {k : ℤ} (h : HasWinding f 1 k) {N : Set ℝ}
    (hN : N.Countable) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hf : ∀ t ∉ N, ∃ w, HasDerivAt f (f t * w) t ∧ w.im = g t) :
    ∫ t in (0 : ℝ)..1, g t = 2 * Real.pi * k := by
  obtain ⟨h0, φ, hφ, hfφ, hk⟩ := h
  have h1 (t : ℝ) (ht : t ∉ N) : HasDerivAt (fun t => 2 * Real.pi * φ t) (g t) t := by
    obtain ⟨w, hw, hwg⟩ := hf t ht
    have h2 : HasDerivAt (fun s => Complex.log (f s / f t)) w t := by
      have h3 := (hw.div_const (f t)).clog_real (by rw [div_self (h0 t)]; exact one_mem_slitPlane)
      rwa [div_self (h0 t), div_one, mul_div_cancel_left₀ _ (h0 t)] at h3
    have h3 : HasDerivAt (fun s => 2 * Real.pi * φ t + (Complex.log (f s / f t)).im) (g t) t := by
      rw [← hwg]
      exact (imCLM.hasFDerivAt.comp_hasDerivAt t h2).const_add _
    have h4 : ContinuousAt (fun s => 2 * Real.pi * φ s -
        (2 * Real.pi * φ t + (Complex.log (f s / f t)).im)) t :=
      ContinuousAt.sub (by fun_prop) h3.continuousAt
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [h4.norm.eventually_lt_const (show _ < 2 * Real.pi by
      simp [div_self (h0 t), Real.pi_pos])] with s hs
    have h5 : exp ((2 * Real.pi * φ s : ℝ) * I) =
        exp ((2 * Real.pi * φ t + (Complex.log (f s / f t)).im : ℝ) * I) := by
      have h6 (s : ℝ) : (‖f s‖ : ℂ) * exp ((2 * Real.pi * φ s : ℝ) * I) = f s := by
        push_cast
        exact (hfφ s).symm
      have h7 (s : ℝ) : (‖f s‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 s))
      have h8 := norm_mul_exp_arg_mul_I (f s / f t)
      rw [norm_div, ofReal_div, div_mul_eq_mul_div, div_eq_div_iff (h7 t) (h0 t)] at h8
      rw [ofReal_add, add_mul, exp_add, log_im]
      refine mul_left_cancel₀ (h7 s) (mul_right_cancel₀ (h0 t) ?_)
      rw [h6]
      linear_combination -exp ((2 * Real.pi * φ t : ℝ) * I) * h8 - f s * h6 t
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h5
    have h6 : 2 * Real.pi * φ s =
        2 * Real.pi * φ t + (Complex.log (f s / f t)).im + m * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simpa using this
    have h7 : |(m : ℝ)| < 1 := by
      rw [h6, add_sub_cancel_left, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.two_pi_pos] at hs
      exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 hs
    have h8 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
    rw [h6, h8, Int.cast_zero, zero_mul, add_zero]
  rw [integral_eq_of_hasDerivAt_off_countable (fun t => 2 * Real.pi * φ t) g hN
    (by fun_prop) (fun t ht => h1 t ht.2) hg, ← mul_sub, hk]

end EmbeddedContact.Ends
