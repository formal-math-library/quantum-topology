/-
The integral of the logarithmic derivative of a closed curve in the punctured plane.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The winding integral of a closed curve

For a continuously differentiable closed curve `z : ℝ → ℂ` that avoids the origin, the integral of
`z' / z` over a period is an integer multiple of `2πi`.  The real form of this statement says that
for a closed curve `(x, y)` in the punctured plane the integral of
`(x y' - y x') / (x² + y²)` over a period is an integer multiple of `2π`.

## Main results

* `WindingIntegral.exists_int_integral_div_eq`: the complex form.
* `WindingIntegral.exists_int_integral_eq`: the real form.
-/

open MeasureTheory intervalIntegral

namespace WindingIntegral

/-- **Winding integral, complex form.** Let `z : ℝ → ℂ` be differentiable with continuous
derivative `z'`, without zeros, and with `z T = z 0`.  Then the integral of `z' / z` over `[0, T]`
is an integer multiple of `2πi`. -/
theorem exists_int_integral_div_eq {z z' : ℝ → ℂ} {T : ℝ}
    (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z') (h0 : ∀ t, z t ≠ 0)
    (hT : z T = z 0) :
    ∃ k : ℤ, ∫ t in (0:ℝ)..T, z' t / z t = k * (2 * Real.pi * Complex.I) := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have hq : Continuous fun t => z' t / z t := hz'.div hzc h0
  -- the primitive of the logarithmic derivative
  have hF : ∀ t, HasDerivAt (fun u => ∫ x in (0:ℝ)..u, z' x / z x) (z' t / z t) t := fun t =>
    (hq.integral_hasStrictDerivAt 0 t).hasDerivAt
  -- `z * exp (-F)` has zero derivative
  have hg : ∀ t, HasDerivAt (fun u => z u * Complex.exp (-∫ x in (0:ℝ)..u, z' x / z x)) 0 t := by
    intro t
    have h1 := (hz t).mul ((hF t).neg.cexp)
    refine h1.congr_deriv ?_
    field_simp [h0 t]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) T 0
  simp only [integral_same, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [hT] at hconst
  have hexp : Complex.exp (-∫ x in (0:ℝ)..T, z' x / z x) = 1 := by
    have := mul_left_cancel₀ (h0 0) (hconst.trans (mul_one _).symm)
    exact this
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp
  refine ⟨-k, ?_⟩
  push_cast
  linear_combination -hk

/-- **Winding integral, real form.** Let `(x, y) : ℝ → ℝ × ℝ` be a continuously differentiable
curve in the plane that avoids the origin and returns at time `T` to its position at time `0`.
Then the integral of `(x y' - y x') / (x² + y²)` over `[0, T]` is an integer multiple of `2π`. -/
theorem exists_int_integral_eq {x y x' y' : ℝ → ℝ} {T : ℝ}
    (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hx' : Continuous x') (hy' : Continuous y') (h0 : ∀ t, x t ≠ 0 ∨ y t ≠ 0)
    (hxT : x T = x 0) (hyT : y T = y 0) :
    ∃ k : ℤ, ∫ t in (0:ℝ)..T, (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2) =
      k * (2 * Real.pi) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  set z : ℝ → ℂ := fun t => (x t : ℂ) + (y t : ℂ) * Complex.I with hzdef
  set z' : ℝ → ℂ := fun t => (x' t : ℂ) + (y' t : ℂ) * Complex.I with hz'def
  have hz : ∀ t, HasDerivAt z (z' t) t := fun t =>
    ((hx t).ofReal_comp).add (((hy t).ofReal_comp).mul_const Complex.I)
  have hz'c : Continuous z' :=
    (Complex.continuous_ofReal.comp hx').add
      ((Complex.continuous_ofReal.comp hy').mul continuous_const)
  have hpos : ∀ t, 0 < x t ^ 2 + y t ^ 2 := by
    intro t
    rcases h0 t with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (y t)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x t)]
  have hz0 : ∀ t, z t ≠ 0 := by
    intro t h
    have h1 : x t = 0 := by simpa [hzdef] using congrArg Complex.re h
    have h2 : y t = 0 := by simpa [hzdef] using congrArg Complex.im h
    have := hpos t
    rw [h1, h2] at this
    norm_num at this
  have hzT : z T = z 0 := by simp only [hzdef, hxT, hyT]
  obtain ⟨k, hk⟩ := exists_int_integral_div_eq hz hz'c hz0 hzT
  refine ⟨k, ?_⟩
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have hq : Continuous fun t => z' t / z t := hz'c.div hzc hz0
  -- take imaginary parts
  have him : ∀ t, (z' t / z t).im = (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2) := by
    intro t
    have hne : x t ^ 2 + y t ^ 2 ≠ 0 := (hpos t).ne'
    have hne' : x t * x t + y t * y t ≠ 0 := by
      have : x t * x t + y t * y t = x t ^ 2 + y t ^ 2 := by ring
      rw [this]
      exact hne
    simp only [hzdef, hz'def, Complex.div_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    field_simp
  have h1 : (∫ t in (0:ℝ)..T, z' t / z t).im =
      ∫ t in (0:ℝ)..T, (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2) := by
    have h2 := (Complex.imCLM.intervalIntegral_comp_comm
      (hq.intervalIntegrable (μ := volume) 0 T)).symm
    simp only [Complex.imCLM_apply] at h2
    rw [h2]
    exact integral_congr fun t _ => him t
  rw [← h1, hk]
  simp
