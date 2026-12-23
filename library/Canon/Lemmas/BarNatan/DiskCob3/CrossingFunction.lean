/-
The function of the plane whose zero sets are a crossing and its smoothings.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The crossing function

The zero set of the real part of `z ^ 2` is a pair of diagonals.  Taking away `c` times a function
which is `1` at the centre and `0` away from it joins the four ends in pairs, in one way for
`c = 1` and in the other way for `c = -1`; and when `c` runs from `-1` to `1` with the level, the
zero set is a saddle.

## Main definitions

* `BarNatan.DiskCob3.crossingFun`: the function `Re z² - c β(z)`.
* `BarNatan.DiskCob3.ramp`: a number that runs from one value to another with the level.

## Main results

* `BarNatan.DiskCob3.fderiv_crossingFun_ne_zero`: for `c ≠ 0` the zeros are regular.
* `BarNatan.DiskCob3.fderiv_saddleFun_ne_zero`: the zeros of the saddle are regular.
-/

open Set Topology Real
open scoped ContDiff

noncomputable section

namespace BarNatan.DiskCob3

/-- The function of the plane whose zero set is a crossing for `c = 0` and one of its two
smoothings for `c = 1` and for `c = -1`. -/
def crossingFun (c : ℝ) (z : ℂ) : ℝ :=
  (z ^ 2).re - c * smoothTransition (1 - 2 * ‖z‖ ^ 2)

/-- The number `a` at the levels up to `1 / 3`, the number `b` at the levels from `2 / 3`, and a
smooth monotone function of the level between. -/
def ramp (a b t : ℝ) : ℝ := a + smoothTransition (3 * t - 1) * (b - a)

theorem contDiff_ramp (a b : ℝ) : ContDiff ℝ ∞ (ramp a b) :=
  contDiff_const.add ((smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const)

theorem ramp_of_le {a b t : ℝ} (ht : t ≤ 1 / 3) : ramp a b t = a := by
  rw [ramp, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem ramp_of_ge {a b t : ℝ} (ht : 2 / 3 ≤ t) : ramp a b t = b := by
  rw [ramp, smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]

theorem ramp_self (a t : ℝ) : ramp a a t = a := by
  rw [ramp, sub_self, mul_zero, add_zero]

theorem contDiff_crossingFun : ContDiff ℝ ∞ fun p : ℝ × ℂ => crossingFun p.1 p.2 := by
  unfold crossingFun
  refine (Complex.reCLM.contDiff.comp (contDiff_snd.pow 2)).sub
    (contDiff_fst.mul (smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)))))

/-- The derivative along a curve decides whether a differential vanishes. -/
theorem fderiv_ne_zero_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {γ : ℝ → E} {v : E} {d : ℝ} (hf : DifferentiableAt ℝ f (γ 0))
    (hγ : HasDerivAt γ v 0) (h : HasDerivAt (fun s => f (γ s)) d 0) (hd : d ≠ 0) :
    fderiv ℝ f (γ 0) ≠ 0 := by
  intro h0
  have := (hf.hasFDerivAt.comp_hasDerivAt 0 hγ).unique h
  rw [h0] at this
  exact hd this.symm

theorem hasDerivAt_radial (z : ℂ) : HasDerivAt (fun s : ℝ => ((1 + s : ℝ) : ℂ) * z) z 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp.mul_const z

theorem hasDerivAt_angular (z : ℂ) :
    HasDerivAt (fun s : ℝ => (1 + s * Complex.I) * z) (Complex.I * z) 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add 1).mul_const z

theorem hasDerivAt_crossingFun_radial (c : ℝ) (z : ℂ) :
    HasDerivAt (fun s : ℝ => crossingFun c ((1 + s : ℝ) * z))
      (2 * (z ^ 2).re + c * (4 * ‖z‖ ^ 2 * deriv smoothTransition (1 - 2 * ‖z‖ ^ 2))) 0 := by
  have e : (fun s : ℝ => crossingFun c ((1 + s : ℝ) * z)) = fun s : ℝ =>
      (1 + s) ^ 2 * (z ^ 2).re - c * smoothTransition (1 - 2 * ((1 + s) ^ 2 * ‖z‖ ^ 2)) := by
    funext s
    rw [crossingFun, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, norm_mul,
      Complex.norm_real, norm_eq_abs, mul_pow, sq_abs]
  have hs : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2
  have ht : HasDerivAt smoothTransition (deriv smoothTransition (1 - 2 * ‖z‖ ^ 2))
      (1 - 2 * ((1 + 0) ^ 2 * ‖z‖ ^ 2)) := by
    rw [add_zero, one_pow, one_mul]
    exact ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  rw [e]
  refine ((hs.mul_const _).sub ((ht.comp 0 (((hs.mul_const (‖z‖ ^ 2)).const_mul 2).const_sub
    1)).const_mul c)).congr_deriv ?_
  ring

theorem hasDerivAt_crossingFun_angular (c : ℝ) (z : ℂ) :
    HasDerivAt (fun s : ℝ => crossingFun c ((1 + s * Complex.I) * z)) (-2 * (z ^ 2).im) 0 := by
  have e : (fun s : ℝ => crossingFun c ((1 + s * Complex.I) * z)) = fun s : ℝ =>
      (1 - s ^ 2) * (z ^ 2).re - 2 * s * (z ^ 2).im
        - c * smoothTransition (1 - 2 * ((1 + s ^ 2) * ‖z‖ ^ 2)) := by
    funext s
    have h1 : ‖(1 + s * Complex.I : ℂ)‖ ^ 2 = 1 + s ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    have h2 : (1 + s * Complex.I : ℂ) ^ 2 =
        ((1 - s ^ 2 : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [crossingFun, norm_mul, mul_pow, mul_pow, h1, h2, add_mul, Complex.add_re,
      Complex.re_ofReal_mul, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re]
    ring
  have hs : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  have ht : HasDerivAt smoothTransition (deriv smoothTransition (1 - 2 * ‖z‖ ^ 2))
      (1 - 2 * ((1 + 0 ^ 2) * ‖z‖ ^ 2)) := by
    rw [zero_pow two_ne_zero, add_zero, one_mul]
    exact ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  rw [e]
  refine ((((hs.const_sub 1).mul_const _).sub
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const _)).sub
    ((ht.comp 0 ((((hs.const_add 1).mul_const (‖z‖ ^ 2)).const_mul 2).const_sub
    1)).const_mul c)).congr_deriv ?_
  ring

theorem differentiable_crossingFun (c : ℝ) : Differentiable ℝ (crossingFun c) :=
  (contDiff_crossingFun.comp (contDiff_prodMk_right c)).differentiable (by simp)

/-- At a zero where the cut-off function vanishes, the crossing function grows around the
centre. -/
theorem im_sq_ne_zero {c : ℝ} {z : ℂ} (hz : crossingFun c z = 0)
    (hb : smoothTransition (1 - 2 * ‖z‖ ^ 2) = 0) : (z ^ 2).im ≠ 0 := by
  intro hi
  rw [crossingFun, hb, mul_zero, sub_zero] at hz
  have h0 : z = 0 := by simpa using Complex.ext (w := 0) hz hi
  simp [h0] at hb

/-- At a zero where the cut-off function does not vanish, the crossing function grows away from the
centre, unless `c = 0`. -/
theorem radial_ne_zero {c : ℝ} {z : ℂ} (hc : c ≠ 0) (hz : crossingFun c z = 0)
    (hb : smoothTransition (1 - 2 * ‖z‖ ^ 2) ≠ 0) :
    2 * (z ^ 2).re + c * (4 * ‖z‖ ^ 2 * deriv smoothTransition (1 - 2 * ‖z‖ ^ 2)) ≠ 0 := by
  have h1 : (z ^ 2).re = c * smoothTransition (1 - 2 * ‖z‖ ^ 2) := sub_eq_zero.1 hz
  have h2 : 0 < smoothTransition (1 - 2 * ‖z‖ ^ 2) :=
    (smoothTransition.nonneg _).lt_of_ne' hb
  have h3 : 0 ≤ deriv smoothTransition (1 - 2 * ‖z‖ ^ 2) := smoothTransition.monotone.deriv_nonneg
  rw [h1, show ∀ a b : ℝ, 2 * (c * a) + c * b = c * (2 * a + b) from fun a b => by ring]
  exact mul_ne_zero hc (by positivity)

/-- For `c ≠ 0` the crossing function has no critical zero. -/
theorem fderiv_crossingFun_ne_zero {c : ℝ} (hc : c ≠ 0) {z : ℂ} (hz : crossingFun c z = 0) :
    fderiv ℝ (crossingFun c) z ≠ 0 := by
  by_cases hb : smoothTransition (1 - 2 * ‖z‖ ^ 2) = 0
  · simpa using fderiv_ne_zero_of_hasDerivAt (differentiable_crossingFun c _) (hasDerivAt_angular z)
      (hasDerivAt_crossingFun_angular c z) (mul_ne_zero (by norm_num) (im_sq_ne_zero hz hb))
  · simpa using fderiv_ne_zero_of_hasDerivAt (differentiable_crossingFun c _) (hasDerivAt_radial z)
      (hasDerivAt_crossingFun_radial c z) (radial_ne_zero hc hz hb)

/-- Where the ramp between two numbers different from zero vanishes, it is steep. -/
theorem exists_hasDerivAt_ramp {a b t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ht : ramp a b t = 0) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (ramp a b) d t := by
  have h0 : 0 < 3 * t - 1 := by
    by_contra h
    rw [ramp_of_le (by linarith)] at ht
    exact ha ht
  have h1 : 3 * t - 1 < 1 := by
    by_contra h
    rw [ramp_of_ge (by linarith)] at ht
    exact hb ht
  have hab : b - a ≠ 0 := fun h => ha (by rwa [ramp, h, mul_zero, add_zero] at ht)
  have h4 : HasDerivAt smoothTransition (deriv smoothTransition (3 * t - 1)) (3 * t - 1) :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  refine ⟨deriv smoothTransition (3 * t - 1) * 3 * (b - a), mul_ne_zero (mul_ne_zero
    (deriv_smoothTransition_pos h0 h1).ne' three_ne_zero) hab, ?_⟩
  refine (((h4.comp t (((hasDerivAt_id t).const_mul 3).sub_const 1)).mul_const
    (b - a)).const_add a).congr_deriv ?_
  ring

theorem contDiff_saddleFun (a b : ℝ) :
    ContDiff ℝ ∞ fun p : ℂ × ℝ => crossingFun (ramp a b p.2) p.1 :=
  contDiff_crossingFun.comp (((contDiff_ramp a b).comp contDiff_snd).prodMk contDiff_fst)

/-- The function of a saddle has no critical zero. -/
theorem fderiv_saddleFun_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {p : ℂ × ℝ}
    (hp : crossingFun (ramp a b p.2) p.1 = 0) :
    fderiv ℝ (fun p : ℂ × ℝ => crossingFun (ramp a b p.2) p.1) p ≠ 0 := by
  have hd : Differentiable ℝ fun p : ℂ × ℝ => crossingFun (ramp a b p.2) p.1 :=
    (contDiff_saddleFun a b).differentiable (by simp)
  obtain ⟨z, t⟩ := p
  dsimp only at hp
  by_cases hβ : smoothTransition (1 - 2 * ‖z‖ ^ 2) = 0
  · simpa using fderiv_ne_zero_of_hasDerivAt (hd _)
      ((hasDerivAt_angular z).prodMk (hasDerivAt_const (0 : ℝ) t))
      (hasDerivAt_crossingFun_angular (ramp a b t) z)
      (mul_ne_zero (by norm_num) (im_sq_ne_zero hp hβ))
  by_cases hc : ramp a b t = 0
  · obtain ⟨d, hd0, hr⟩ := exists_hasDerivAt_ramp ha hb hc
    have h5 : HasDerivAt (fun s : ℝ => crossingFun (ramp a b (t + s)) z)
        (-(d * smoothTransition (1 - 2 * ‖z‖ ^ 2))) 0 := by
      have hr' : HasDerivAt (ramp a b) d (t + 0) := by rwa [add_zero]
      refine (((hr'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)).mul_const _).const_sub
        _).congr_deriv ?_
      ring
    simpa using fderiv_ne_zero_of_hasDerivAt (hd _)
      ((hasDerivAt_const (0 : ℝ) z).prodMk ((hasDerivAt_id (0 : ℝ)).const_add t)) h5
      (neg_ne_zero.2 (mul_ne_zero hd0 hβ))
  · simpa using fderiv_ne_zero_of_hasDerivAt (hd _)
      ((hasDerivAt_radial z).prodMk (hasDerivAt_const (0 : ℝ) t))
      (hasDerivAt_crossingFun_radial (ramp a b t) z) (radial_ne_zero hc hp hβ)

/-- Far from the centre the zero set of the crossing function is the crossing. -/
theorem crossingFun_of_lt {c : ℝ} {z : ℂ} (hz : 3 / 4 < ‖z‖) : crossingFun c z = (z ^ 2).re := by
  rw [crossingFun, smoothTransition.zero_of_nonpos (by nlinarith), mul_zero, sub_zero]

end BarNatan.DiskCob3
