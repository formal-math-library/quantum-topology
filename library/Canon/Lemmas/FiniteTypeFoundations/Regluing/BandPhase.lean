/-
The angle by which the turn of a twist model rotates the band over a point of the band rectangle.
-/
import Canon.Lemmas.Surface.AnnulusTwist
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The phase of the turn over a band rectangle

The rectangle of a band and a level interval is read in the coordinate `v` centred at the knot,
with the positive real direction pointing to the surface.  The phase is a circle-valued function
of `v ≠ 0`: near the knot the inverse power of the direction of `v`, on the top edge the twist of
the annulus, and one near the other three edges.

## Main definitions

* `bandPhase k v`: the phase for `k` turns.

## Main results

* `contMDiffAt_bandPhase`, `bandPhase_top`, `bandPhase_eq_one`, `bandPhase_tube`.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FiniteTypeFoundations.Regluing

open Surface.AnnulusTwist (profile profile_of_le profile_of_ge contDiff_profile)

/-- The number of turns towards the point `v`: the profile of the foot on the top edge of the ray
from the centre, continued by its end values. -/
def turnsTowards (v : ℂ) : ℝ :=
  if 0 < v.re then profile (1 / 2 - v.im / (2 * v.re)) else if v.im < 0 then 1 else 0

/-- Off the downward ray, the real lift of the quotient of the two circle maps of degree one. -/
def phaseLift (v : ℂ) : ℝ := 2 * π * turnsTowards v + Complex.arg v

/-- The weight of the edges of the rectangle against the centre. -/
def edgeWeight (v : ℂ) : ℝ := Real.smoothTransition (16 * ‖v‖ ^ 2 - 1)

/-- The angle of rotation over the point `v`, for `k` turns. -/
def bandPhase (k : ℤ) (v : ℂ) : Circle :=
  Circle.exp (k * (edgeWeight v * phaseLift v - Complex.arg v))

/-- The weight is smooth. -/
theorem contDiff_edgeWeight : ContDiff ℝ ∞ edgeWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub
    contDiff_const)

/-- To the right of the cone the number of turns is one. -/
theorem turnsTowards_eq_one {v : ℂ} (h : v.im < 0) (h' : v.re ≤ -(3 * v.im)) :
    turnsTowards v = 1 := by
  unfold turnsTowards
  split_ifs with h0
  · refine profile_of_ge ?_
    have hd : v.im / (2 * v.re) ≤ -(1 / 6) := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · rfl

/-- To the left of the cone the number of turns is zero. -/
theorem turnsTowards_eq_zero {v : ℂ} (h : 0 < v.im) (h' : v.re ≤ 3 * v.im) :
    turnsTowards v = 0 := by
  unfold turnsTowards
  split_ifs with h0
  · refine profile_of_le ?_
    have hd : 1 / 6 ≤ v.im / (2 * v.re) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  · linarith
  · rfl

/-- The number of turns is smooth off the downward ray. -/
theorem contDiffAt_turnsTowards {v : ℂ} (hv : v ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ turnsTowards v := by
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  by_cases h0 : 0 < v.re
  · refine ((contDiff_profile.contDiffAt (x := 1 / 2 - v.im / (2 * v.re))).comp v
      (contDiffAt_const.sub (him.contDiffAt.div (contDiffAt_const.mul hre.contDiffAt)
        (by positivity)))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.preimage Complex.continuous_re).mem_nhds h0] with z hz
    exact if_pos (show 0 < z.re from hz)
  · rcases lt_or_gt_of_ne ((Complex.mem_slitPlane_iff.1 hv).resolve_left h0) with hi | hi
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      have h1 : v.re < -(3 * v.im) := by linarith [not_lt.1 h0]
      filter_upwards [(isOpen_Iio.preimage Complex.continuous_im).mem_nhds hi,
        (isOpen_lt Complex.continuous_re
          (continuous_const.mul Complex.continuous_im).neg).mem_nhds h1] with z hz hz'
      exact turnsTowards_eq_one hz (le_of_lt hz')
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h1 : v.re < 3 * v.im := by linarith [not_lt.1 h0]
      filter_upwards [(isOpen_Ioi.preimage Complex.continuous_im).mem_nhds hi,
        (isOpen_lt Complex.continuous_re
          (continuous_const.mul Complex.continuous_im)).mem_nhds h1] with z hz hz'
      exact turnsTowards_eq_zero hz (le_of_lt hz')

/-- The argument is smooth off the negative real axis. -/
theorem contDiffAt_arg {v : ℂ} (hv : v ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg v := by
  refine (Complex.imCLM.contDiff.contDiffAt.comp v
    ((Complex.contDiffAt_log hv).restrict_scalars ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
  simp [Complex.log_im]

/-- On the lower half plane the phase lift is `π` more than the argument of the opposite
point. -/
theorem phaseLift_of_re_neg {v : ℂ} (hv : v.re < 0) :
    phaseLift v = π + Complex.arg (-v) := by
  unfold phaseLift turnsTowards
  rw [if_neg (not_lt.2 hv.le)]
  rcases lt_trichotomy v.im 0 with hi | hi | hi
  · rw [if_pos hi, Complex.arg_neg_eq_arg_add_pi_of_im_neg hi]
    ring
  · rw [if_neg (by simp [hi]), Complex.arg_eq_pi_iff.2 ⟨hv, hi⟩,
      Complex.arg_eq_zero_iff.2 (show 0 ≤ (-v).re ∧ (-v).im = 0 by simp [hi, hv.le])]
    ring
  · rw [if_neg (not_lt.2 hi.le), Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi]
    ring

/-- The phase is smooth away from the centre. -/
theorem contMDiffAt_bandPhase (k : ℤ) {v : ℂ} (hv : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (bandPhase k) v := by
  by_cases h : v ∈ Complex.slitPlane
  · have hl : ContDiffAt ℝ ∞ phaseLift v :=
      (contDiffAt_const.mul (contDiffAt_turnsTowards h)).add (contDiffAt_arg h)
    exact contMDiff_circleExp.contMDiffAt.comp v (contDiffAt_const.mul
      ((contDiff_edgeWeight.contDiffAt.mul hl).sub (contDiffAt_arg h))).contMDiffAt
  · obtain ⟨hre, him⟩ : v.re ≤ 0 ∧ v.im = 0 := by
      simpa [Complex.mem_slitPlane_iff, not_or] using h
    have hre' : v.re < 0 := lt_of_le_of_ne hre fun e => hv (Complex.ext e him)
    have hneg : -v ∈ Complex.slitPlane := Or.inl (by simpa using hre')
    have ha : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.arg (-z)) v :=
      (contDiffAt_arg hneg).comp v contDiff_neg.contDiffAt
    have hsm : ContDiffAt ℝ ∞ (fun z => (k : ℝ) *
        (edgeWeight z * (π + Complex.arg (-z)) - (Complex.arg (-z) + π))) v :=
      contDiffAt_const.mul ((contDiff_edgeWeight.contDiffAt.mul (contDiffAt_const.add ha)).sub
        (ha.add contDiffAt_const))
    refine (contMDiff_circleExp.contMDiffAt.comp v hsm.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.preimage Complex.continuous_re).mem_nhds hre'] with z hz
    simp only [Function.comp_apply, bandPhase, phaseLift_of_re_neg (show z.re < 0 from hz)]
    rw [Circle.exp_eq_exp]
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi]
      exact ⟨k, by ring⟩
    · rw [Complex.arg_eq_pi_iff.2 ⟨hz, hi⟩, Complex.arg_eq_zero_iff.2
        (show 0 ≤ (-z).re ∧ (-z).im = 0 by simp [hi, (show z.re < 0 from hz).le])]
      exact ⟨0, by push_cast; ring⟩
    · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi]
      exact ⟨0, by push_cast; ring⟩

/-- The opposite number of turns gives the inverse phase. -/
theorem bandPhase_neg (k : ℤ) (v : ℂ) : bandPhase (-k) v = (bandPhase k v)⁻¹ := by
  rw [bandPhase, bandPhase, ← Circle.exp_neg]
  congr 1
  push_cast
  ring

/-- Far from the centre the phase is the number of turns. -/
theorem bandPhase_of_le_norm_sq (k : ℤ) {v : ℂ} (h : 1 / 8 ≤ ‖v‖ ^ 2) :
    bandPhase k v = Circle.exp (2 * π * k * turnsTowards v) := by
  rw [bandPhase, edgeWeight, Real.smoothTransition.one_of_one_le (by linarith), phaseLift]
  congr 1
  ring

/-- Near the centre the phase is the inverse power of the direction. -/
theorem bandPhase_of_norm_sq_le (k : ℤ) {v : ℂ} (h : ‖v‖ ^ 2 ≤ 1 / 16) :
    bandPhase k v = Circle.exp (-(k * Complex.arg v)) := by
  rw [bandPhase, edgeWeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul,
    zero_sub, mul_neg]

/-- On the top edge the phase is the twist of the annulus. -/
theorem bandPhase_top (k : ℤ) (s : ℝ) :
    bandPhase k ⟨1 / 2, 1 / 2 - s⟩ = Circle.exp (2 * π * k * profile s) := by
  rw [bandPhase_of_le_norm_sq]
  · rw [turnsTowards, if_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    congr 3
    norm_num
  · rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [mul_self_nonneg (1 / 2 - s)]

/-- Near the other three edges the phase is one. -/
theorem bandPhase_eq_one (k : ℤ) {v : ℂ} (hre : v.re ≤ 1 / 2)
    (h : 2 / 5 ≤ v.im ∨ v.im ≤ -(2 / 5) ∨ v.re ≤ -(2 / 5)) : bandPhase k v = 1 := by
  have hn : 1 / 8 ≤ ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases h with h | h | h <;> nlinarith [mul_self_nonneg v.re, mul_self_nonneg v.im]
  rw [bandPhase_of_le_norm_sq k hn]
  obtain h0 | h1 : turnsTowards v = 0 ∨ turnsTowards v = 1 := by
    rcases h with h | h | h
    · exact Or.inl (turnsTowards_eq_zero (by linarith) (by linarith))
    · exact Or.inr (turnsTowards_eq_one (by linarith) (by linarith))
    · unfold turnsTowards
      rw [if_neg (show ¬ 0 < v.re by linarith)]
      split_ifs <;> simp
  · rw [h0, mul_zero, Circle.exp_zero]
  · rw [h1, Circle.exp_eq_one]
    exact ⟨k, by ring⟩

/-- The round disc of radius `1/4` about the centre. -/
def phaseDisc (w : ℂ) : ℂ := OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 4) w

/-- The disc is a positive multiple of the point. -/
theorem exists_phaseDisc_eq (w : ℂ) :
    ∃ r : ℝ, 0 < r ∧ r * ‖w‖ < 1 / 4 ∧ phaseDisc w = (r : ℂ) * w := by
  have hpos : 0 < √(1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨(1 / 4) * (√(1 + ‖w‖ ^ 2))⁻¹, by positivity, ?_, ?_⟩
  · rw [mul_assoc, ← div_eq_inv_mul]
    refine mul_lt_of_lt_one_right (by norm_num) ((div_lt_one hpos).2 ?_)
    exact Real.lt_sqrt_of_sq_lt (lt_one_add _)
  · rw [phaseDisc, OpenPartialHomeomorph.univBall, dif_pos (by norm_num)]
    simp [OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.unitBallBall,
      IsometryEquiv.vaddConst, Complex.real_smul]
    ring

/-- On the disc the phase turns backwards with the direction. -/
theorem bandPhase_tube (k : ℤ) (u θ : ℝ) :
    bandPhase k (phaseDisc (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      Circle.exp (-(k * θ)) := by
  obtain ⟨r, hr, hlt, e⟩ := exists_phaseDisc_eq (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))
  rw [e, bandPhase_of_norm_sq_le, Complex.arg_real_mul _ hr, Circle.exp_eq_exp]
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, Complex.arg (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        θ + m * (2 * π) := by
      rw [← Circle.exp_eq_exp]
      ext
      rw [Circle.coe_exp, Circle.coe_exp]
      have hne := Complex.exp_ne_zero ((u : ℂ) + (θ : ℂ) * Complex.I)
      have h1 := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))
      rw [Complex.norm_exp] at h1
      have hre : ((u : ℂ) + (θ : ℂ) * Complex.I).re = u := by simp
      rw [hre, Complex.ofReal_exp] at h1
      nth_rw 2 [Complex.exp_add] at h1
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) h1
    exact ⟨-(k * m), by rw [hm]; push_cast; ring⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith [mul_nonneg hr.le (norm_nonneg (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))]

end FiniteTypeFoundations.Regluing
