import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Turned bases of the plane

A complex number `h` gives a linear automorphism of the plane: the first axis is stretched by the
exponential of the real part of `h`, the second one is shrunk by it, and both are turned by the
imaginary part. For a logarithm of the slope of a function the image of the first axis is a level
direction and the function has derivative one along the image of the second axis.

## Main definitions

* `CobordismLow.turn h`: the automorphism.
* `CobordismLow.planeSlope g x`: the gradient of a function at a point, as a complex number.
* `CobordismLow.slopeTurn c z`: the automorphism for `c` times the logarithm of the slope `z`,
  normalised to be the identity for the slope of the second coordinate.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The linear map of the plane which stretches the first axis by `exp h.re`, shrinks the second
one by the same factor and turns by the angle `h.im`. -/
def turn (h : ℂ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (Real.exp h.re * Real.cos h.im, Real.exp h.re * Real.sin h.im) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (-(Real.exp (-h.re) * Real.sin h.im), Real.exp (-h.re) * Real.cos h.im)

/-- The value of the turning map. -/
theorem turn_apply (h : ℂ) (v : ℝ × ℝ) : turn h v =
    (v.1 * (Real.exp h.re * Real.cos h.im) - v.2 * (Real.exp (-h.re) * Real.sin h.im),
      v.1 * (Real.exp h.re * Real.sin h.im) + v.2 * (Real.exp (-h.re) * Real.cos h.im)) := by
  simp [turn, sub_eq_add_neg]

/-- Turning by zero is the identity. -/
@[simp]
theorem turn_zero : turn 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  ext <;> simp [turn_apply]

/-- Turning maps are injective. -/
theorem injective_turn (h : ℂ) : Function.Injective (turn h) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [turn_apply, Prod.mk_eq_zero] at hv
  have hcs := Real.sin_sq_add_cos_sq h.im
  have h1 : v.1 * Real.exp h.re = 0 := by
    linear_combination Real.cos h.im * hv.1 + Real.sin h.im * hv.2 - v.1 * Real.exp h.re * hcs
  have h2 : v.2 * Real.exp (-h.re) = 0 := by
    linear_combination -Real.sin h.im * hv.1 + Real.cos h.im * hv.2 - v.2 * Real.exp (-h.re) * hcs
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_right (Real.exp_ne_zero _))
    ((mul_eq_zero.1 h2).resolve_right (Real.exp_ne_zero _))

/-- Opposite rotations cancel. -/
theorem turn_turn_neg (θ : ℝ) (v : ℝ × ℝ) :
    turn (θ * Complex.I) (turn (-θ * Complex.I) v) = v := by
  have hcs := Real.sin_sq_add_cos_sq θ
  simp only [turn_apply, neg_mul, Complex.neg_re, Complex.neg_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, neg_zero, Real.exp_zero,
    one_mul, Real.cos_neg, Real.sin_neg]
  ext
  · linear_combination v.1 * hcs
  · linear_combination v.2 * hcs

/-- The turning map depends smoothly on the complex number. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold turn
  fun_prop

/-- The gradient of a function of the plane, as a complex number. -/
def planeSlope (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℂ := ⟨fderiv ℝ g x (1, 0), fderiv ℝ g x (0, 1)⟩

/-- The differential of a function in terms of its slope. -/
theorem fderiv_apply_eq_planeSlope (g : ℝ × ℝ → ℝ) (x v : ℝ × ℝ) :
    fderiv ℝ g x v = v.1 * (planeSlope g x).re + v.2 * (planeSlope g x).im := by
  have h : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  rfl

/-- The slopes of a smooth family of functions, at a point which depends smoothly on the parameter,
depend smoothly on the parameter. -/
theorem contDiff_planeSlope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ × ℝ → ℝ} {y : E → ℝ × ℝ} (hg : ContDiff ℝ ∞ fun p : E × (ℝ × ℝ) ↦ g p.1 p.2)
    (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ fun p ↦ planeSlope (g p) (y p) := by
  have h := ContDiff.fderiv (n := ∞) hg hy (by simp)
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((h.clm_apply contDiff_const).prodMk (h.clm_apply contDiff_const))

/-- The slope of the second coordinate. -/
@[simp]
theorem planeSlope_snd (x : ℝ × ℝ) : planeSlope Prod.snd x = Complex.I := by
  rw [planeSlope, fderiv_snd]
  rfl

/-- The turning map for `c` times the logarithm of `z`, normalised to be the identity at `z = i`,
the slope of the second coordinate. -/
def slopeTurn (c : ℝ) (z : ℂ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  turn (c * (Complex.log z - Complex.log Complex.I))

/-- The normalised turning map is the identity for the coefficient zero. -/
@[simp]
theorem slopeTurn_zero (z : ℂ) : slopeTurn 0 z = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  simp [slopeTurn]

/-- The normalised turning map is the identity for the slope of the second coordinate. -/
@[simp]
theorem slopeTurn_I (c : ℝ) : slopeTurn c Complex.I = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  simp [slopeTurn]

/-- Along the image of a vector under the normalised turning map of a slope, the function has the
second component of the vector as its derivative. -/
theorem fderiv_slopeTurn {g : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : planeSlope g x ≠ 0) (v : ℝ × ℝ) :
    fderiv ℝ g x (slopeTurn 1 (planeSlope g x) v) = v.2 := by
  set z := planeSlope g x
  set w := Complex.log z - Complex.log Complex.I
  have hw : Complex.exp w * Complex.I = z := by
    rw [Complex.exp_sub, Complex.exp_log h, Complex.exp_log Complex.I_ne_zero,
      div_mul_cancel₀ _ Complex.I_ne_zero]
  have h1 : z.re = -(Real.exp w.re * Real.sin w.im) := by
    rw [← hw, Complex.mul_I_re, Complex.exp_im]
  have h2 : z.im = Real.exp w.re * Real.cos w.im := by
    rw [← hw, Complex.mul_I_im, Complex.exp_re]
  have h3 : Real.exp (-w.re) * Real.exp w.re = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hcs := Real.sin_sq_add_cos_sq w.im
  rw [fderiv_apply_eq_planeSlope, slopeTurn, Complex.ofReal_one, one_mul, turn_apply]
  change _ * z.re + _ * z.im = _
  rw [h1, h2]
  linear_combination v.2 * (Real.sin w.im ^ 2 + Real.cos w.im ^ 2) * h3 + v.2 * hcs

/-- The normalised turning map is smooth when the slope avoids the negative real axis wherever the
coefficient does not vanish. -/
theorem contDiff_slopeTurn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → ℝ}
    {z : E → ℂ} (hc : ContDiff ℝ ∞ c) (hz : ContDiff ℝ ∞ z)
    (h : ∀ x ∈ tsupport c, z x ∈ Complex.slitPlane) :
    ContDiff ℝ ∞ fun x ↦ slopeTurn (c x) (z x) := by
  refine contDiff_turn.comp (contDiff_iff_contDiffAt.2 fun x ↦ ?_)
  by_cases hx : x ∈ tsupport c
  · have hlog : ContDiffAt ℝ ∞ Complex.log (z x) :=
      (Complex.contDiffAt_log (h x hx)).restrict_scalars ℝ
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hc.contDiffAt).mul
      ((hlog.comp x hz.contDiffAt).sub contDiffAt_const)
  · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hx)] with y hy
    simp [hy]

end CobordismLow
