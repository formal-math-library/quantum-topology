/-
The loop of the two-point drawing on the disc.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The loop of the two-point drawing

A smooth loop around the centre of the unit disc, star-shaped, with a straight segment `x = 1/20`
for `|y| ≤ √3 / 20`, whose height `y` is monotone on each quarter.  It is given in polar
coordinates: the squared radius at sine squared `u` is `(gauge u)⁻¹`.

## Main definitions

* `DefectTQFT.TwoPointDisc.gauge`: the inverse squared radius.
* `DefectTQFT.TwoPointDisc.loopSq`: the squared radius.

## Main results

* `DefectTQFT.TwoPointDisc.gauge_of_le`: the segment.
* `DefectTQFT.TwoPointDisc.strictMonoOn_mul_loopSq`: the height is monotone.
-/

open Set
open scoped ContDiff

noncomputable section

namespace DefectTQFT.TwoPointDisc

/-- The bend of the loop away from the segment. -/
def bulge (u : ℝ) : ℝ :=
  expNegInvGlue (4 * (u - 3 / 4))

/-- The inverse squared radius of the loop in the directions of sine squared `u`. -/
def gauge (u : ℝ) : ℝ :=
  400 * (1 - u) + 90 * bulge u

/-- The squared radius of the loop in the directions of sine squared `u`. -/
def loopSq (u : ℝ) : ℝ :=
  (gauge u)⁻¹

theorem bulge_of_le {u : ℝ} (h : u ≤ 3 / 4) : bulge u = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

theorem bulge_nonneg (u : ℝ) : 0 ≤ bulge u := expNegInvGlue.nonneg _

theorem bulge_of_lt {u : ℝ} (h : 3 / 4 < u) : bulge u = Real.exp (-(4 * (u - 3 / 4))⁻¹) := by
  rw [bulge, expNegInvGlue, if_neg (by linarith)]

theorem bulge_le_one (u : ℝ) : bulge u ≤ 1 := by
  rcases le_or_gt u (3 / 4) with h | h
  · rw [bulge_of_le h]
    exact zero_le_one
  · rw [bulge_of_lt h, Real.exp_le_one_iff]
    exact neg_nonpos.2 (inv_nonneg.2 (by linarith))

theorem contDiff_bulge : ContDiff ℝ ∞ bulge :=
  expNegInvGlue.contDiff.comp (by fun_prop)

theorem contDiff_gauge : ContDiff ℝ ∞ gauge :=
  (contDiff_const.mul (contDiff_const.sub contDiff_id)).add (contDiff_const.mul contDiff_bulge)

/-- The segment `x = 1 / 20`. -/
theorem gauge_of_le {u : ℝ} (h : u ≤ 3 / 4) : gauge u = 400 * (1 - u) := by
  simp [gauge, bulge_of_le h]

theorem inv_four_le_bulge {u : ℝ} (h : 15 / 16 ≤ u) : (45 / 200 : ℝ) ≤ bulge u := by
  rw [bulge_of_lt (by linarith)]
  have h1 : (4 * (u - 3 / 4))⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h2 : Real.exp (-(4 / 3)) ≤ Real.exp (-(4 * (u - 3 / 4))⁻¹) :=
    Real.exp_le_exp.2 (neg_le_neg h1)
  refine le_trans ?_ h2
  have h3 : Real.exp (1 / 3) ≤ 3 / 2 := by
    have h := Real.exp_bound' (x := 1 / 3) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h ⊢
    linarith
  have h4 : Real.exp (4 / 3) ≤ 408 / 100 := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 3), Real.exp_pos 1]
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

theorem twenty_le_gauge {u : ℝ} (hu : u ≤ 1) : 20 ≤ gauge u := by
  rcases le_or_gt u (15 / 16) with h | h
  · nlinarith [bulge_nonneg u, show gauge u = 400 * (1 - u) + 90 * bulge u from rfl]
  · nlinarith [inv_four_le_bulge h.le, show gauge u = 400 * (1 - u) + 90 * bulge u from rfl]

theorem gauge_le {u : ℝ} (hu : 0 ≤ u) : gauge u ≤ 490 := by
  have := bulge_le_one u
  unfold gauge
  linarith

theorem gauge_pos {u : ℝ} (hu : u ≤ 1) : 0 < gauge u := by linarith [twenty_le_gauge hu]

theorem loopSq_le {u : ℝ} (hu : u ≤ 1) : loopSq u ≤ 1 / 20 := by
  rw [loopSq, inv_le_comm₀ (gauge_pos hu) (by norm_num)]
  norm_num [twenty_le_gauge hu]

theorem le_loopSq {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : 1 / 490 ≤ loopSq u := by
  rw [loopSq, le_inv_comm₀ (by norm_num) (gauge_pos hu')]
  norm_num [gauge_le hu]

theorem loopSq_pos {u : ℝ} (hu : u ≤ 1) : 0 < loopSq u := inv_pos.2 (gauge_pos hu)

theorem loopSq_of_le {u : ℝ} (h : u ≤ 3 / 4) : loopSq u = (1 / 20) ^ 2 / (1 - u) := by
  rw [loopSq, gauge_of_le h, mul_inv]
  ring

theorem deriv_bulge_le (u : ℝ) : deriv bulge u ≤ 11 / 5 := by
  rcases le_or_gt u (3 / 4) with h | h
  · have h0 : deriv bulge u = 0 := by
      rcases h.lt_or_eq with h' | rfl
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
        filter_upwards [eventually_lt_nhds h'] with v hv using bulge_of_le hv.le
      · exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun v => by
          rw [bulge_of_le le_rfl]
          exact bulge_nonneg v)
    linarith
  · set t := 4 * (u - 3 / 4) with ht
    have ht0 : 0 < t := by linarith
    have hd : HasDerivAt (fun v => Real.exp (-(4 * (v - 3 / 4))⁻¹))
        (Real.exp (-t⁻¹) * (4 / t ^ 2)) u := by
      have h1 : HasDerivAt (fun v : ℝ => 4 * (v - 3 / 4)) 4 u := by
        simpa using ((hasDerivAt_id u).sub_const (3 / 4)).const_mul 4
      exact ((h1.fun_inv ht0.ne').fun_neg.exp).congr_deriv (by rw [ht]; ring)
    have he : (fun v => Real.exp (-(4 * (v - 3 / 4))⁻¹)) =ᶠ[nhds u] bulge := by
      filter_upwards [eventually_gt_nhds h] with v hv using (bulge_of_lt hv).symm
    rw [← he.deriv_eq, hd.deriv]
    set x := t⁻¹ with hx
    have hx0 : 0 < x := inv_pos.2 ht0
    rw [show Real.exp (-x) = Real.exp (-(x / 2)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
      show (4 : ℝ) / t ^ 2 = 4 * x ^ 2 by rw [hx, inv_pow, div_eq_mul_inv]]
    have hb : x / 2 * Real.exp (-(x / 2)) ≤ 37 / 100 := by
      have h1 := Real.add_one_le_exp (x / 2 - 1)
      rw [Real.exp_sub] at h1
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h2 : x / 2 * Real.exp 1 ≤ Real.exp (x / 2) := by
        have := (le_div_iff₀ (Real.exp_pos 1)).1 h1
        linarith
      nlinarith [Real.exp_one_gt_d9, Real.exp_pos (x / 2)]
    have h0 : 0 ≤ x / 2 * Real.exp (-(x / 2)) := by positivity
    nlinarith

/-- Along a quarter of the loop the squared height is strictly monotone. -/
theorem strictMonoOn_mul_loopSq : StrictMonoOn (fun u => u * loopSq u) (Icc 0 1) := by
  have hg : Differentiable ℝ gauge := contDiff_gauge.differentiable (by simp)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun u hu => ?_
  · exact continuousOn_id.mul (hg.continuous.continuousOn.inv₀ fun u hu => (gauge_pos hu.2).ne')
  · rw [interior_Icc] at hu
    have hd : HasDerivAt (fun u => u * loopSq u)
        (1 * (gauge u)⁻¹ + u * (-(deriv gauge u) / gauge u ^ 2)) u :=
      (hasDerivAt_id u).mul ((hg u).hasDerivAt.fun_inv (gauge_pos hu.2.le).ne')
    rw [hd.deriv]
    have hdg : deriv gauge u = -400 + 90 * deriv bulge u := by
      have h := ((((hasDerivAt_id u).const_sub 1).const_mul 400).add
        (((contDiff_bulge.differentiable (by simp)) u).hasDerivAt.const_mul 90)).deriv
      simp only [mul_neg, mul_one] at h
      exact h
    have := gauge_pos hu.2.le
    rw [show 1 * (gauge u)⁻¹ + u * (-deriv gauge u / gauge u ^ 2) =
      (gauge u - u * deriv gauge u) / gauge u ^ 2 by field_simp; ring]
    refine div_pos ?_ (by positivity)
    rw [hdg]
    have h1 : gauge u = 400 * (1 - u) + 90 * bulge u := rfl
    nlinarith [bulge_nonneg u, deriv_bulge_le u, hu.1, hu.2]

/-- The extreme squared height. -/
theorem loopSq_one_lt : loopSq 1 < 31 / 1000 := by
  rw [loopSq, gauge, bulge_of_lt (by norm_num), inv_lt_comm₀ (by positivity) (by norm_num)]
  norm_num
  rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
  nlinarith [Real.exp_one_lt_d9]

/-- The squared height of a point of the loop. -/
theorem mul_loopSq_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : u * loopSq u ≤ loopSq 1 := by
  simpa using strictMonoOn_mul_loopSq.monotoneOn ⟨hu, hu'⟩ ⟨zero_le_one, le_rfl⟩ hu'

end DefectTQFT.TwoPointDisc

end
