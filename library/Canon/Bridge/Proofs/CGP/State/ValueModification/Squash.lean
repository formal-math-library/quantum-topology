/-
Increasing maps of the line onto bounded intervals that fix a given interval.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Squashing the line onto an interval

The map `t ↦ t / (1 + t * expNegInvGlue t)` is smooth, has positive derivative, is the identity
on `t ≤ 0` and stays below `1`. Applied at both ends of an interval it gives a map of the line
into a neighbourhood of the interval that fixes the interval.

## Main definitions

* `CGP.squashAbove`: the map that fixes `t ≤ 0` and stays below `1`.
* `CGP.squash`: the map that fixes `[a, b]` and has values in `(a - L, b + L)`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace CGP

/-- The denominator of the squashing map is positive. -/
private theorem one_add_mul_glue_pos (t : ℝ) : 0 < 1 + t * expNegInvGlue t := by
  rcases le_total t 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h, mul_zero, add_zero]
    exact one_pos
  · nlinarith [expNegInvGlue.nonneg t]

/-- The map of the line that fixes `t ≤ 0` and stays below `1`. -/
def squashAbove (t : ℝ) : ℝ :=
  t / (1 + t * expNegInvGlue t)

/-- The squashing map fixes the nonpositive numbers. -/
theorem squashAbove_of_nonpos {t : ℝ} (h : t ≤ 0) : squashAbove t = t := by
  rw [squashAbove, expNegInvGlue.zero_of_nonpos h, mul_zero, add_zero, div_one]

/-- The squashing map is smooth. -/
theorem contDiff_squashAbove : ContDiff ℝ ∞ squashAbove :=
  contDiff_id.div (contDiff_const.add (contDiff_id.mul expNegInvGlue.contDiff))
    fun t => (one_add_mul_glue_pos t).ne'

/-- The glue function is less than `1`. -/
private theorem glue_lt_one (t : ℝ) : expNegInvGlue t < 1 := by
  rcases le_or_gt t 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact one_pos
  · simp only [expNegInvGlue, h.not_ge, if_false]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (inv_pos.2 h))

/-- The squashing map has positive derivative. -/
theorem deriv_squashAbove_pos (t : ℝ) : 0 < deriv squashAbove t := by
  have hg : HasDerivAt expNegInvGlue (t⁻¹ ^ 2 * expNegInvGlue t) t := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  have hd : HasDerivAt squashAbove
      ((1 * (1 + t * expNegInvGlue t) -
        t * (1 * expNegInvGlue t + t * (t⁻¹ ^ 2 * expNegInvGlue t))) /
        (1 + t * expNegInvGlue t) ^ 2) t :=
    (hasDerivAt_id t).div (((hasDerivAt_id t).mul hg).const_add 1) (one_add_mul_glue_pos t).ne'
  rw [hd.deriv]
  refine div_pos ?_ (pow_pos (one_add_mul_glue_pos t) 2)
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · have hu : t * (t * t⁻¹ ^ 2) = 1 := by field_simp
    have he : t * (t * (t⁻¹ ^ 2 * expNegInvGlue t)) = expNegInvGlue t := by
      calc t * (t * (t⁻¹ ^ 2 * expNegInvGlue t)) = t * (t * t⁻¹ ^ 2) * expNegInvGlue t := by ring
        _ = expNegInvGlue t := by rw [hu, one_mul]
    nlinarith [glue_lt_one t, he]

/-- The squashing map stays below `1`. -/
theorem squashAbove_lt_one (t : ℝ) : squashAbove t < 1 := by
  rcases le_or_gt t 0 with h | h
  · rw [squashAbove_of_nonpos h]
    linarith
  · rw [squashAbove, div_lt_one (one_add_mul_glue_pos t)]
    have he : 1 - t⁻¹ < expNegInvGlue t := by
      simp only [expNegInvGlue, h.not_ge, if_false]
      have := Real.add_one_lt_exp (x := -t⁻¹) (neg_ne_zero.2 (inv_ne_zero h.ne'))
      linarith
    have hi : t * t⁻¹ = 1 := mul_inv_cancel₀ h.ne'
    nlinarith [mul_lt_mul_of_pos_left he h]

/-- The squashing map is increasing. -/
theorem strictMono_squashAbove : StrictMono squashAbove :=
  strictMono_of_deriv_pos deriv_squashAbove_pos

/-- The map of the line that fixes `[a, b]` and has values in `(a - L, b + L)`. -/
def squash (a b L u : ℝ) : ℝ :=
  a - L * squashAbove ((a - (b + L * squashAbove ((u - b) / L))) / L)

variable {a b L u : ℝ}

/-- The map fixes its interval. -/
theorem squash_of_mem (hL : 0 < L) (hu : u ∈ Icc a b) : squash a b L u = u := by
  unfold squash
  rw [squashAbove_of_nonpos (t := (u - b) / L) (div_nonpos_of_nonpos_of_nonneg
    (by linarith [hu.2]) hL.le), mul_div_cancel₀ _ hL.ne', add_sub_cancel,
    squashAbove_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) hL.le),
    mul_div_cancel₀ _ hL.ne', sub_sub_cancel]

/-- The values of the map lie in the neighbourhood of its interval. -/
theorem squash_mem (hL : 0 < L) (hab : a ≤ b) (u : ℝ) :
    squash a b L u ∈ Ioo (a - L) (b + L) := by
  unfold squash
  set v := b + L * squashAbove ((u - b) / L)
  have hv : v < b + L := by
    simp only [v]
    nlinarith [squashAbove_lt_one ((u - b) / L)]
  refine ⟨by nlinarith [squashAbove_lt_one ((a - v) / L)], ?_⟩
  rcases le_or_gt v a with h | h
  · have : 0 ≤ squashAbove ((a - v) / L) := by
      rw [← squashAbove_of_nonpos le_rfl]
      exact strictMono_squashAbove.monotone (div_nonneg (by linarith) hL.le)
    nlinarith
  · rw [squashAbove_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le),
      mul_div_cancel₀ _ hL.ne']
    linarith

/-- The map is smooth. -/
theorem contDiff_squash (a b L : ℝ) : ContDiff ℝ ∞ (squash a b L) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_squashAbove.comp
    ((contDiff_const.sub (contDiff_const.add (contDiff_const.mul (contDiff_squashAbove.comp
      ((contDiff_id.sub contDiff_const).div_const L))))).div_const L)))

/-- The map has positive derivative. -/
theorem deriv_squash_pos (hL : 0 < L) (a b u : ℝ) : 0 < deriv (squash a b L) u := by
  have hd : ∀ t, HasDerivAt squashAbove (deriv squashAbove t) t := fun t =>
    ((contDiff_squashAbove.differentiable (by simp)) t).hasDerivAt
  set v := b + L * squashAbove ((u - b) / L)
  have h1 : HasDerivAt (fun u => b + L * squashAbove ((u - b) / L))
      (L * (deriv squashAbove ((u - b) / L) * (1 / L))) u :=
    (((hd _).comp u (((hasDerivAt_id u).sub_const b).div_const L)).const_mul L).const_add b
  have h2 : HasDerivAt (squash a b L)
      (-(L * (deriv squashAbove ((a - v) / L) *
        (-(L * (deriv squashAbove ((u - b) / L) * (1 / L))) / L)))) u :=
    (((hd _).comp u ((h1.const_sub a).div_const L)).const_mul L).const_sub a
  rw [h2.deriv]
  have p1 := deriv_squashAbove_pos ((u - b) / L)
  have p2 := deriv_squashAbove_pos ((a - v) / L)
  rw [show -(L * (deriv squashAbove ((a - v) / L) *
      (-(L * (deriv squashAbove ((u - b) / L) * (1 / L))) / L))) =
    deriv squashAbove ((a - v) / L) * deriv squashAbove ((u - b) / L) * (L * L) / (L * L) by ring,
    mul_div_cancel_right₀ _ (mul_ne_zero hL.ne' hL.ne')]
  exact mul_pos p2 p1

/-- The map is increasing. -/
theorem strictMono_squash (hL : 0 < L) (a b : ℝ) : StrictMono (squash a b L) :=
  strictMono_of_deriv_pos (deriv_squash_pos hL a b)

end CGP

end
