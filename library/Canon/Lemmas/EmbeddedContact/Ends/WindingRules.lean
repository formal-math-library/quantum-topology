/-
Rules for winding numbers.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.FloerAnalysis.CR.ArgLift

/-!
# Rules for winding numbers

A closed curve in the plane that avoids the origin winds round it an integral number of times, and a
curve close to a multiple of it winds as often.  The winding number is unique and adds up over
products.

## Main results

* `EmbeddedContact.Ends.exists_hasWinding`: closed curves without zeros have winding numbers.
* `EmbeddedContact.Ends.HasWinding.of_norm_sub_lt`: curves that stay close to each other.
* `EmbeddedContact.Ends.HasWinding.comp_add_const`: loops over several periods.
* `EmbeddedContact.Ends.HasWinding.prod`: products.
-/

open Complex

namespace EmbeddedContact.Ends

variable {f g : ℝ → ℂ} {T : ℝ} {k l : ℤ}

/-- A closed curve without zeros has a winding number. -/
theorem exists_hasWinding (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) (hT : f T = f 0) :
    ∃ k, HasWinding f T k := by
  obtain ⟨α, hα, hfα⟩ := FloerAnalysis.CR.exists_argument hf h0
  have h : exp (α T * I) = exp (α 0 * I) := by
    have h₁ := hfα T
    rw [hT] at h₁
    exact (mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 0)))
      ((hfα 0).symm.trans h₁)).symm
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  have hk' : α T = α 0 + k * (2 * Real.pi) := by
    have h₂ : ((α T : ℝ) : ℂ) = (α 0 + k * (2 * Real.pi) : ℝ) := mul_right_cancel₀ I_ne_zero (by
      rw [hk]; push_cast; ring)
    exact mod_cast h₂
  refine ⟨k, h0, fun t => α t / (2 * Real.pi), by fun_prop, fun t => ?_, ?_⟩
  · have h₃ : (2 * Real.pi * (α t / (2 * Real.pi) : ℝ) : ℂ) = α t := by
      push_cast
      field_simp
    rw [h₃]
    exact hfα t
  · simp only [hk']
    field_simp
    ring

/-- A curve that stays close to a multiple of another one winds as often as it. -/
theorem HasWinding.of_norm_sub_lt (hg : HasWinding g T k) (hgc : Continuous g) (hgT : g T = g 0)
    (hf : Continuous f) (hfT : f T = f 0) {r : ℝ} (h : ∀ t, ‖f t - r * g t‖ < r * ‖g t‖) :
    HasWinding f T k := by
  obtain ⟨h0, φ, hφ, hgφ, hk⟩ := hg
  let q (t : ℝ) : ℂ := f t / g t
  have hq (t : ℝ) : 0 < (q t).re := by
    have h₁ : ‖q t - r‖ < r := by
      have h₂ : q t - r = (f t - r * g t) / g t := by
        rw [sub_div, mul_div_cancel_right₀ _ (h0 t)]
      rw [h₂, norm_div, div_lt_iff₀ (norm_pos_iff.2 (h0 t))]
      exact h t
    have h₃ := (abs_re_le_norm (q t - r)).trans_lt h₁
    rw [sub_re, ofReal_re, abs_lt] at h₃
    linarith
  have hqc : Continuous q := hf.div hgc h0
  have hf0 (t : ℝ) : f t = q t * g t := (div_mul_cancel₀ _ (h0 t)).symm
  refine ⟨fun t => ?_, fun t => φ t + arg (q t) / (2 * Real.pi), ?_, fun t => ?_, ?_⟩
  · rw [hf0]
    exact mul_ne_zero (fun h => by have := hq t; simp [h] at this) (h0 t)
  · refine hφ.add (Continuous.div_const (continuous_iff_continuousAt.2 fun t => ?_) _)
    exact (continuousAt_arg (.inl (hq t))).comp hqc.continuousAt
  · have h₁ : (2 * Real.pi * (φ t + arg (q t) / (2 * Real.pi) : ℝ) : ℂ) * I =
        arg (q t) * I + 2 * Real.pi * φ t * I := by
      push_cast
      field_simp
      ring
    rw [h₁, exp_add, hf0, norm_mul, ofReal_mul]
    calc q t * g t = (‖q t‖ * exp (arg (q t) * I)) * (‖g t‖ * exp (2 * Real.pi * φ t * I)) := by
          rw [norm_mul_exp_arg_mul_I, ← hgφ]
      _ = _ := by ring
  · have h₁ : q T = q 0 := by simp only [q, hfT, hgT]
    simp only [h₁]
    linarith

/-- The winding number of a loop over `b` periods, from any starting point. -/
theorem HasWinding.comp_add_const (hf : HasWinding f T k) (hp : Function.Periodic f T) (b : ℕ)
    (c : ℝ) : HasWinding (fun t => f (t + c)) (b * T) (b * k) := by
  obtain ⟨h0, φ, hφ, hfφ, hk⟩ := hf
  refine ⟨fun t => h0 _, fun t => φ (t + c), by fun_prop, fun t => hfφ _, ?_⟩
  have h₁ (t : ℝ) : φ (t + T) - φ t = k := by
    have h := FloerAnalysis.CR.sub_eq_sub_of_real_mul (α := fun t => 2 * Real.pi * φ (t + T))
      (β := fun t => 2 * Real.pi * φ t) (by fun_prop) (by fun_prop) (fun t => ⟨1, ?_⟩) t 0
    · simp only [zero_add, ← mul_sub] at h
      linarith [mul_left_cancel₀ Real.two_pi_pos.ne' h]
    · have h₂ := hfφ (t + T)
      rw [hp t] at h₂
      push_cast
      rw [mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 t))) (h₂.symm.trans (hfφ t)),
        one_mul]
  push_cast
  rw [zero_add]
  induction b with
  | zero => simp
  | succ n ih =>
    have := h₁ (n * T + c)
    rw [show ((n + 1 : ℕ) : ℝ) * T + c = n * T + c + T by push_cast; ring]
    push_cast
    linarith

/-- The winding number of a loop run through `b` times, from any starting point. -/
theorem HasWinding.comp_mul_add (hf : HasWinding f 1 k) (hp : Function.Periodic f 1) (b : ℕ)
    (c : ℝ) : HasWinding (fun t => f (b * t + c)) 1 (b * k) := by
  obtain ⟨h0, φ, hφ, hfφ, h⟩ := hf.comp_add_const hp b c
  exact ⟨fun t => h0 (b * t), fun t => φ (b * t), by fun_prop, fun t => hfφ _, by simpa using h⟩

theorem HasWinding.comp_div (hf : HasWinding f 1 k) (hT : T ≠ 0) :
    HasWinding (fun t => f (t / T)) T k := by
  obtain ⟨h0, φ, hφ, hfφ, h⟩ := hf
  exact ⟨fun t => h0 _, fun t => φ (t / T), by fun_prop, fun t => hfφ _, by simpa [hT] using h⟩

/-- The winding number is unique. -/
theorem HasWinding.unique (hf : HasWinding f T k) (hf' : HasWinding f T l) : k = l := by
  obtain ⟨h0, φ, hφ, h1, h2⟩ := hf
  obtain ⟨-, φ', hφ', h1', h2'⟩ := hf'
  have h := FloerAnalysis.CR.sub_eq_sub_of_real_mul (α := fun t => 2 * Real.pi * φ t)
    (β := fun t => 2 * Real.pi * φ' t) (by fun_prop) (by fun_prop) (fun t => ⟨1, ?_⟩) T 0
  · simp only [← mul_sub, h2, h2'] at h
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h
  · push_cast
    rw [mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 t))) ((h1 t).symm.trans (h1' t)),
      one_mul]

/-- A constant factor does not change the winding number. -/
theorem HasWinding.const_mul (hf : HasWinding f T k) {c : ℂ} (hc : c ≠ 0) :
    HasWinding (fun t => c * f t) T k := by
  obtain ⟨h0, φ, hφ, h1, h2⟩ := hf
  refine ⟨fun t => mul_ne_zero hc (h0 t), fun t => c.arg / (2 * Real.pi) + φ t, by fun_prop,
    fun t => ?_, by rw [add_sub_add_left_eq_sub, h2]⟩
  have h3 : 2 * Real.pi * (c.arg / (2 * Real.pi) + φ t : ℝ) * I =
      c.arg * I + 2 * Real.pi * φ t * I := by
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  rw [h3, exp_add, norm_mul, ofReal_mul, mul_mul_mul_comm, ← h1, norm_mul_exp_arg_mul_I]

/-- The winding number of a product. -/
theorem HasWinding.prod {ι : Type*} [Fintype ι] {f : ι → ℝ → ℂ} {k : ι → ℤ}
    (h : ∀ i, HasWinding (f i) T (k i)) : HasWinding (fun t => ∏ i, f i t) T (∑ i, k i) := by
  choose h0 φ hφ h1 h2 using h
  refine ⟨fun t => Finset.prod_ne_zero_iff.2 fun i _ => h0 i t, fun t => ∑ i, φ i t, by fun_prop,
    fun t => ?_, ?_⟩
  · rw [norm_prod]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => h1 i t
  · rw [← Finset.sum_sub_distrib]
    push_cast
    exact Finset.sum_congr rfl fun i _ => h2 i

end EmbeddedContact.Ends
