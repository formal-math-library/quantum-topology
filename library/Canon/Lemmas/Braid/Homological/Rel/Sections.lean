import Canon.Lemmas.Braid.Homological.Rel.CoverPoint

/-!
# The lower section of the Lawrence–Krammer cover

A point of the covering space `LKCover P` above a configuration `{x, y}` is a choice of a
logarithm of `∏_{p ∈ P} (x - p) (y - p)` and of a logarithm of `(x - y) ^ 2`.  This file makes
that choice for the configurations in which neither point lies on the closed vertical ray going
up from a marked point and the two points have different real parts: the logarithm of each
difference `x - p` is the branch `lowerLog` of the logarithm of the plane cut along the closed
positive imaginary axis whose imaginary part lies between `-3 π / 2` and `π / 2`, and the
logarithm of `(x - y) ^ 2` is the principal one.  For two real points `x < y` this is the sheet
on which the argument of `x - p` is `0` for the marked points `p` to the left of `x` and `-π`
for those to the right of it, as if `x` had come from the far right through the lower half
plane, and on which the logarithm of `(x - y) ^ 2` is real.

## Main definitions

* `Braid.LKCover.lowerLog`: the branch of the logarithm.
* `Braid.LKCover.IsLowerPair P x y`: the ordered pairs `(x, y)` of complex numbers at which the
  section is defined.
* `Braid.LKCover.lowerSec`: the point of the cover above `{x, y}` given by these logarithms.

## Main results

* `Braid.LKCover.continuous_lowerSec`: the section depends continuously on the pair.
-/

open Metric

namespace Braid

namespace LKCover

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- The branch of the logarithm on the plane cut along the closed positive imaginary axis whose
imaginary part lies in `(-3 π / 2, π / 2)`: it is real on the positive real numbers and has
imaginary part `-π` on the negative real numbers. -/
noncomputable def lowerLog (w : ℂ) : ℂ :=
  Complex.log (Complex.I * w) - (Real.pi / 2 : ℝ) * Complex.I

/-- The branch `lowerLog` is a logarithm. -/
theorem exp_lowerLog {w : ℂ} (hw : w ≠ 0) : Complex.exp (lowerLog w) = w := by
  have h1 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    exact Complex.exp_pi_div_two_mul_I
  rw [lowerLog, Complex.exp_sub, Complex.exp_log (mul_ne_zero Complex.I_ne_zero hw), h1,
    mul_div_cancel_left₀ _ Complex.I_ne_zero]

/-- The branch `lowerLog` is continuous away from the closed positive imaginary axis. -/
theorem continuousAt_lowerLog {w : ℂ} (hw : ¬(w.re = 0 ∧ 0 ≤ w.im)) :
    ContinuousAt lowerLog w := by
  have h1 : Complex.I * w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.mul_im, zero_mul, one_mul,
      zero_sub, zero_add]
    by_cases h : w.re = 0
    · exact Or.inl (by have := not_le.1 fun h' => hw ⟨h, h'⟩; linarith)
    · exact Or.inr h
  exact ((continuousAt_const.mul continuousAt_id).clog h1).sub continuousAt_const

/-- The composition of `lowerLog` with a continuous function that avoids the closed positive
imaginary axis is continuous. -/
theorem continuous_lowerLog_comp {Z : Type*} [TopologicalSpace Z] {f : Z → ℂ} (hf : Continuous f)
    (h : ∀ z, ¬((f z).re = 0 ∧ 0 ≤ (f z).im)) : Continuous fun z => lowerLog (f z) :=
  continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (f := f) (g := lowerLog) (continuousAt_lowerLog (h z)) hf.continuousAt

/-- On the positive real numbers `lowerLog` is the real logarithm. -/
theorem lowerLog_ofReal_of_pos {r : ℝ} (hr : 0 < r) : lowerLog (r : ℂ) = (Real.log r : ℂ) := by
  have h1 : Complex.log (Complex.I * (r : ℂ)) = (Real.log r : ℂ) + Complex.log Complex.I := by
    rw [Complex.log_mul_ofReal r hr Complex.I Complex.I_ne_zero]
  rw [lowerLog, h1, Complex.log_I]
  push_cast
  ring

/-- On the negative real numbers `lowerLog` is the real logarithm of the absolute value minus
`π i`. -/
theorem lowerLog_ofReal_of_neg {r : ℝ} (hr : r < 0) :
    lowerLog (r : ℂ) = (Real.log (-r) : ℂ) - Real.pi * Complex.I := by
  have h0 : Complex.I * (r : ℂ) = (-Complex.I) * ((-r : ℝ) : ℂ) := by push_cast; ring
  have h1 : Complex.log (Complex.I * (r : ℂ)) =
      (Real.log (-r) : ℂ) + Complex.log (-Complex.I) := by
    rw [h0, Complex.log_mul_ofReal (-r) (by linarith) (-Complex.I)
      (neg_ne_zero.2 Complex.I_ne_zero)]
  rw [lowerLog, h1, Complex.log_neg_I]
  push_cast
  ring

variable (P)

/-- The ordered pairs `(x, y)` of points of the closed unit disc at which the lower section is
defined: neither point lies on the closed vertical ray going up from a marked point (so neither
point is marked), and the two points have different real parts. -/
structure IsLowerPair (x y : ℂ) : Prop where
  /-- The first point lies in the closed unit disc. -/
  norm_left : ‖x‖ ≤ 1
  /-- The second point lies in the closed unit disc. -/
  norm_right : ‖y‖ ≤ 1
  /-- The first point does not lie on the closed ray going up from a marked point. -/
  left_off : ∀ p ∈ P, ¬((x - (p : ℂ)).re = 0 ∧ 0 ≤ (x - (p : ℂ)).im)
  /-- The second point does not lie on the closed ray going up from a marked point. -/
  right_off : ∀ p ∈ P, ¬((y - (p : ℂ)).re = 0 ∧ 0 ≤ (y - (p : ℂ)).im)
  /-- The two points have different real parts. -/
  re_ne : x.re ≠ y.re

/-- The logarithm of `∏_{p ∈ P} (x - p) (y - p)` on the lower section: the sum of the values of
`lowerLog` at the differences. -/
noncomputable def lowerProdLog (x y : ℂ) : ℂ :=
  ∑ p ∈ P, (lowerLog (x - (p : ℂ)) + lowerLog (y - (p : ℂ)))

/-- The logarithm of `(x - y) ^ 2` on the lower section: the principal one.  For
`x.re < y.re` it is twice the principal logarithm of `y - x`. -/
noncomputable def sepLog (x y : ℂ) : ℂ :=
  Complex.log ((x - y) ^ 2)

variable {P}

/-- The pair in the other order is a lower pair as well. -/
theorem IsLowerPair.symm {x y : ℂ} (h : IsLowerPair P x y) : IsLowerPair P y x :=
  ⟨h.norm_right, h.norm_left, h.right_off, h.left_off, h.re_ne.symm⟩

/-- The first point of a lower pair is not marked. -/
theorem IsLowerPair.left_notMem {x y : ℂ} (h : IsLowerPair P x y) : x ∉ punctures P := by
  rintro ⟨p, hp, rfl⟩
  exact h.left_off p hp (by simp)

/-- The second point of a lower pair is not marked. -/
theorem IsLowerPair.right_notMem {x y : ℂ} (h : IsLowerPair P x y) : y ∉ punctures P :=
  h.symm.left_notMem

/-- The two points of a lower pair are distinct. -/
theorem IsLowerPair.ne {x y : ℂ} (h : IsLowerPair P x y) : x ≠ y := fun hxy =>
  h.re_ne (congrArg Complex.re hxy)

/-- The two logarithms of the lower section are logarithms of the two functions of the cover. -/
theorem IsLowerPair.isPairData {x y : ℂ} (h : IsLowerPair P x y) :
    IsPairData P x y (lowerProdLog P x y) (sepLog x y) where
  norm_left := h.norm_left
  norm_right := h.norm_right
  left_notMem := h.left_notMem
  right_notMem := h.right_notMem
  exp_fst := by
    rw [lowerProdLog, Complex.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Complex.exp_add, exp_lowerLog, exp_lowerLog]
    · exact sub_ne_zero.2 fun e => h.right_notMem ⟨p, hp, e.symm⟩
    · exact sub_ne_zero.2 fun e => h.left_notMem ⟨p, hp, e.symm⟩
  exp_snd := Complex.exp_log (pow_ne_zero 2 (sub_ne_zero.2 h.ne))

/-- **The lower section.**  The point of the cover above the configuration `{x, y}` whose first
logarithm is the sum of the values of `lowerLog` at the differences of the two points with the
marked points and whose second logarithm is the principal logarithm of `(x - y) ^ 2`. -/
noncomputable def lowerSec {x y : ℂ} (h : IsLowerPair P x y) : LKCover P :=
  ofPair h.isPairData

/-- The lower section lies above the configuration `{x, y}`. -/
theorem proj_lowerSec {x y : ℂ} (h : IsLowerPair P x y) :
    proj P (lowerSec h) = PairConfig.mk P ⟨x, mem_closedBall_zero_iff.2 h.norm_left⟩
      ⟨y, mem_closedBall_zero_iff.2 h.norm_right⟩ h.left_notMem h.right_notMem
      (fun hxy => h.ne (congrArg Subtype.val hxy)) :=
  rfl

/-- The lower section depends only on the two points. -/
theorem lowerSec_congr {x y x' y' : ℂ} (h : IsLowerPair P x y) (h' : IsLowerPair P x' y')
    (hx : x = x') (hy : y = y') : lowerSec h = lowerSec h' := by
  subst hx hy
  rfl

/-- The first logarithm of the lower section depends continuously on the pair. -/
theorem continuous_lowerProdLog {Z : Type*} [TopologicalSpace Z] {a b : Z → ℂ}
    (ha : Continuous a) (hb : Continuous b) (h : ∀ z, IsLowerPair P (a z) (b z)) :
    Continuous fun z => lowerProdLog P (a z) (b z) := by
  unfold lowerProdLog
  refine continuous_finsetSum _ fun p hp => ?_
  exact (continuous_lowerLog_comp (ha.sub continuous_const) fun z => (h z).left_off p hp).add
    (continuous_lowerLog_comp (hb.sub continuous_const) fun z => (h z).right_off p hp)

/-- The second logarithm of the lower section depends continuously on the pair. -/
theorem continuous_sepLog {Z : Type*} [TopologicalSpace Z] {a b : Z → ℂ}
    (ha : Continuous a) (hb : Continuous b) (h : ∀ z, (a z).re ≠ (b z).re) :
    Continuous fun z => sepLog (a z) (b z) := by
  unfold sepLog
  refine ((ha.sub hb).pow 2).clog fun z => ?_
  rw [Complex.mem_slitPlane_iff]
  have h1 : ((a z - b z) ^ 2).re = (a z - b z).re ^ 2 - (a z - b z).im ^ 2 := by
    rw [pow_two, Complex.mul_re]
    ring
  have h2 : ((a z - b z) ^ 2).im = 2 * (a z - b z).re * (a z - b z).im := by
    rw [pow_two, Complex.mul_im]
    ring
  have h3 : (a z - b z).re ≠ 0 := by
    rw [Complex.sub_re]
    exact sub_ne_zero.2 (h z)
  by_cases h4 : (a z - b z).im = 0
  · left
    show 0 < ((a z - b z) ^ 2).re
    rw [h1, h4]
    have := sq_pos_of_ne_zero h3
    simpa using this
  · right
    show ((a z - b z) ^ 2).im ≠ 0
    rw [h2]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h3) h4

/-- **Continuity of the lower section**: along a continuous family of lower pairs the lower
section is a continuous family of points of the cover. -/
theorem continuous_lowerSec {Z : Type*} [TopologicalSpace Z] {a b : Z → ℂ}
    (ha : Continuous a) (hb : Continuous b) (h : ∀ z, IsLowerPair P (a z) (b z)) :
    Continuous fun z => lowerSec (h z) :=
  continuous_ofPair ha hb (continuous_lowerProdLog ha hb h)
    (continuous_sepLog ha hb fun z => (h z).re_ne) fun z => (h z).isPairData

/-- Two real numbers of `[-1, 1]` that are distinct and not marked, for marked points on the real
axis, form a lower pair. -/
theorem isLowerPair_ofReal (hP : ∀ p ∈ P, (p : ℂ).im = 0) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) :
    IsLowerPair P x y where
  norm_left := by rwa [Complex.norm_real, Real.norm_eq_abs]
  norm_right := by rwa [Complex.norm_real, Real.norm_eq_abs]
  left_off p hp h := by
    refine hxP ⟨p, hp, Complex.ext ?_ ?_⟩
    · have := h.1
      rw [Complex.sub_re] at this
      linarith
    · rw [hP p hp, Complex.ofReal_im]
  right_off p hp h := by
    refine hyP ⟨p, hp, Complex.ext ?_ ?_⟩
    · have := h.1
      rw [Complex.sub_re] at this
      linarith
    · rw [hP p hp, Complex.ofReal_im]
  re_ne := by simpa using hxy

/-- On real pairs the second logarithm of the lower section is real: it is `2 log |x - y|`. -/
theorem sepLog_ofReal (x y : ℝ) :
    sepLog (x : ℂ) (y : ℂ) = ((2 * Real.log |x - y| : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) - (y : ℂ)) ^ 2 = (((x - y) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [sepLog, h1, ← Complex.ofReal_log (sq_nonneg _), Real.log_pow, ← Real.log_abs]
  push_cast
  ring

end LKCover

end Braid
