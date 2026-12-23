/-
A frame over the cylinder that extends over the plane up to a solution of the equation of an end.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.LeftMode

/-!
# The frame of a capping plane

The operator of an end is `∂ₛ + i ∂ₜ + σ` for `s ≤ -1`, with a real function `σ` on the circle.  Its
solution of degree `k` has no zeros.  The frame of this file is that solution for `s ≤ -1` and turns
`k` times for `s ≥ 0`.  In it the operator of the end has no term of order zero for `s ≤ -1`, and so
it extends over the plane, of which the cylinder is the complement of the origin.

## Main definition

* `FarFloer.Taubes.cappingFrame σ k`: the frame.
-/

open GaugeAnalysis
open scoped ContDiff

noncomputable section

namespace FarFloer.Taubes

variable {σ : ℝ → ℝ} {k : ℤ} {s : ℝ}

/-- The frame that is the solution of `∂ₛ + i ∂ₜ + σ` of degree `k` for `s ≤ -1` and turns `k` times
for `s ≥ 0`. -/
def cappingFrame (σ : ℝ → ℝ) (k : ℤ) : CylinderField := fun s t =>
  Complex.exp (Real.smoothTransition (-s) * (((2 * Real.pi * k - mean σ) * s : ℝ) +
    ((∫ x in (0 : ℝ)..t, σ x) - mean σ * t : ℝ) * Complex.I)) * character k t

theorem cappingFrame_ne_zero (σ : ℝ → ℝ) (k : ℤ) (s t : ℝ) : cappingFrame σ k s t ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem cappingFrame_of_nonneg (hs : 0 ≤ s) (t : ℝ) : cappingFrame σ k s t = character k t := by
  rw [cappingFrame, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hs)]
  simp

theorem cappingFrame_of_le (hs : s ≤ -1) (t : ℝ) : cappingFrame σ k s t = leftMode σ k s t := by
  rw [cappingFrame, Real.smoothTransition.one_of_one_le (by linarith), leftMode_eq_exp, character,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The length of the frame. -/
theorem norm_cappingFrame (σ : ℝ → ℝ) (k : ℤ) (s t : ℝ) : ‖cappingFrame σ k s t‖ =
    Real.exp (Real.smoothTransition (-s) * ((2 * Real.pi * k - mean σ) * s)) := by
  rw [cappingFrame, norm_mul, norm_character, mul_one, Complex.norm_exp]
  simp

theorem norm_cappingFrame_le (h : mean σ ≤ 2 * Real.pi * k) (s t : ℝ) :
    ‖cappingFrame σ k s t‖ ≤ 1 := by
  rw [norm_cappingFrame, Real.exp_le_one_iff]
  rcases le_total 0 s with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hs), zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) hs)

theorem exp_le_norm_cappingFrame (h : mean σ ≤ 2 * Real.pi * k) (hs : s ≤ 0) (t : ℝ) :
    Real.exp ((2 * Real.pi * k - mean σ) * s) ≤ ‖cappingFrame σ k s t‖ := by
  rw [norm_cappingFrame, Real.exp_le_exp]
  nlinarith [Real.smoothTransition.le_one (-s),
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) hs]

theorem isPeriodicField_cappingFrame (hσ : ContDiff ℝ ∞ σ) (hp : Function.Periodic σ 1) (k : ℤ) :
    IsPeriodicField (cappingFrame σ k) := by
  refine ⟨?_, fun s t => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (Real.smoothTransition (-q.1) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp contDiff_fst.neg)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (((2 * Real.pi * k - mean σ) * q.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (((∫ x in (0 : ℝ)..q.2, σ x) - mean σ * q.2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (((contDiff_primitive hσ).comp contDiff_snd).sub
        (contDiff_const.mul contDiff_snd))
    have h4 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((2 * Real.pi * k * q.2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
    exact (h1.mul (h2.add (h3.mul contDiff_const))).cexp.mul (h4.mul contDiff_const).cexp
  · have hi (a b : ℝ) : IntervalIntegrable σ MeasureTheory.volume a b :=
      hσ.continuous.intervalIntegrable a b
    have h1 : ∫ x in (0 : ℝ)..(t + 1), σ x = (∫ x in (0 : ℝ)..t, σ x) + mean σ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (t + 1)),
        hp.intervalIntegral_add_eq t 0, zero_add, mean]
    simp only [cappingFrame, character_add_one, h1]
    congr 3
    push_cast
    ring

end FarFloer.Taubes
