/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Manifold.CircleVelocity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A curve that turns once around a circle, and a height with a dip

The curves of this file are the strands of the examples of string links in the thickened torus.

* `TorusStrand.ramp`: a smooth function that is `0` up to `1 / 4`, `1` from `3 / 4` on, and
  strictly increasing in between.
* `TorusStrand.turn z`: the curve `t ↦ z * exp (2π i ramp t)` on the unit circle; it rests at
  `z` up to the time `1 / 4` and from the time `3 / 4` on, and turns once around the circle in
  between, with nonzero velocity.
* `TorusStrand.bump`: a smooth function with values in `[0, 1]` that vanishes outside the
  interval from `3 / 8` to `5 / 8` and is `1` at `1 / 2`.
* `TorusStrand.dip c`: the height function `t ↦ t - c * bump t`.

## Main statements

* `TorusStrand.eq_of_turn_eq`: the curve `t ↦ (turn z t, dip c t)` is injective.
* `TorusStrand.mfderiv_torus_ne_zero`: the velocity of `t ↦ (turn z t, w)` on the torus does not
  vanish between the times `1 / 4` and `3 / 4`.
* `TorusStrand.exists_deriv_dip_eq_zero`: the height `dip (1 / 8)` has a critical point.
-/

open Set
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace TorusStrand

/-! ### The ramp -/

/-- A smooth function that is `0` up to `1 / 4` and `1` from `3 / 4` on. -/
def ramp (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

/-- The function `ramp` is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The function `ramp` vanishes at every `t ≤ 1 / 4`. -/
theorem ramp_of_le {t : ℝ} (h : t ≤ 1 / 4) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The function `ramp` has the value `1` at every `t ≥ 3 / 4`. -/
theorem ramp_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : ramp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The function `ramp` has the value `1 / 2` at `1 / 2`. -/
theorem ramp_half : ramp (1 / 2) = 1 / 2 := by
  rw [ramp, show (2 : ℝ) * (1 / 2) - 1 / 2 = 1 / 2 by norm_num, Real.smoothTransition_half]

/-- The values of `ramp` are nonnegative. -/
theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp t := Real.smoothTransition.nonneg _

/-- The values of `ramp` are at most `1`. -/
theorem ramp_le_one (t : ℝ) : ramp t ≤ 1 := Real.smoothTransition.le_one _

/-- The function `ramp` is positive at every `t > 1 / 4`. -/
theorem ramp_pos {t : ℝ} (h : 1 / 4 < t) : 0 < ramp t :=
  Real.smoothTransition.pos_of_pos (by linarith)

/-- The function `ramp` is less than `1` at every `t < 3 / 4`. -/
theorem ramp_lt_one {t : ℝ} (h : t < 3 / 4) : ramp t < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by linarith)

/-- The function `ramp` is strictly increasing between `1 / 4` and `3 / 4`: `ramp t < ramp t'` for
`1 / 4 ≤ t < t' ≤ 3 / 4`. -/
theorem ramp_lt_ramp {t t' : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t' ≤ 3 / 4) (h : t < t') :
    ramp t < ramp t' :=
  Real.smoothTransition_lt_of_lt (by linarith) (by linarith) (by linarith)

/-- The derivative of `ramp` at `t` is twice that of `Real.smoothTransition` at `2 * t - 1 / 2`. -/
theorem hasDerivAt_ramp (t : ℝ) :
    HasDerivAt ramp (deriv Real.smoothTransition (2 * t - 1 / 2) * 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const (1 / 2)
  exact (((Real.smoothTransition.contDiff (n := 1)).differentiable
    one_ne_zero).differentiableAt.hasDerivAt (x := 2 * t - 1 / 2)).comp t h1

/-- The derivative of `ramp` is positive at every `t` with `1 / 4 < t < 3 / 4`. -/
theorem deriv_ramp_pos {t : ℝ} (h1 : 1 / 4 < t) (h2 : t < 3 / 4) : 0 < deriv ramp t := by
  rw [(hasDerivAt_ramp t).deriv]
  exact mul_pos (Real.deriv_smoothTransition_pos (by linarith) (by linarith)) two_pos

/-! ### The bump and the dip -/

/-- A smooth function with values in `[0, 1]` that vanishes outside the interval from `3 / 8` to
`5 / 8` and is `1` at `1 / 2`. -/
def bump (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 3) * Real.smoothTransition (5 - 8 * t)

/-- The function `bump` is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The function `bump` vanishes at every `t ≤ 3 / 8`. -/
theorem bump_of_le {t : ℝ} (h : t ≤ 3 / 8) : bump t = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The function `bump` vanishes at every `t ≥ 5 / 8`. -/
theorem bump_of_ge {t : ℝ} (h : 5 / 8 ≤ t) : bump t = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith : 5 - 8 * t ≤ 0), mul_zero]

/-- The function `bump` has the value `1` at `1 / 2`. -/
theorem bump_half : bump (1 / 2) = 1 := by
  rw [bump, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

/-- The values of `bump` are nonnegative. -/
theorem bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The values of `bump` are at most `1`. -/
theorem bump_le_one (t : ℝ) : bump t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The height function `t ↦ t - c * bump t`: the height `t`, lowered by `c` at `t = 1 / 2`. -/
def dip (c t : ℝ) : ℝ := t - c * bump t

/-- The height function `dip c` is smooth. -/
theorem contDiff_dip (c : ℝ) : ContDiff ℝ ∞ (dip c) :=
  contDiff_id.sub (contDiff_const.mul contDiff_bump)

/-- For `c = 0` the height function `dip c` is the identity. -/
theorem dip_zero (t : ℝ) : dip 0 t = t := by rw [dip, zero_mul, sub_zero]

/-- The height `dip c t` is `t` for `t ≤ 3 / 8`. -/
theorem dip_of_le (c : ℝ) {t : ℝ} (h : t ≤ 3 / 8) : dip c t = t := by
  rw [dip, bump_of_le h, mul_zero, sub_zero]

/-- The height `dip c t` is `t` for `t ≥ 5 / 8`. -/
theorem dip_of_ge (c : ℝ) {t : ℝ} (h : 5 / 8 ≤ t) : dip c t = t := by
  rw [dip, bump_of_ge h, mul_zero, sub_zero]

/-- The height `dip c` at `1 / 2` is `1 / 2 - c`. -/
theorem dip_half (c : ℝ) : dip c (1 / 2) = 1 / 2 - c := by rw [dip, bump_half, mul_one]

/-- The derivative of `dip c` is `1` at every `t < 3 / 8`. -/
theorem deriv_dip_of_lt (c : ℝ) {t : ℝ} (h : t < 3 / 8) : deriv (dip c) t = 1 := by
  have e : dip c =ᶠ[𝓝 t] fun u => u := by
    filter_upwards [gt_mem_nhds h] with u hu using dip_of_le c hu.le
  rw [e.deriv_eq, deriv_id'']

/-- The derivative of `dip c` is `1` at every `t > 5 / 8`. -/
theorem deriv_dip_of_gt (c : ℝ) {t : ℝ} (h : 5 / 8 < t) : deriv (dip c) t = 1 := by
  have e : dip c =ᶠ[𝓝 t] fun u => u := by
    filter_upwards [lt_mem_nhds h] with u hu using dip_of_ge c hu.le
  rw [e.deriv_eq, deriv_id'']

/-- For `0 ≤ c < 3 / 8` the height `dip c t` lies strictly between `0` and `1` for `0 < t < 1`. -/
theorem dip_mem_Ioo {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 3 / 8) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < dip c t ∧ dip c t < 1 := by
  rcases le_or_gt t (3 / 8) with h | h
  · rw [dip_of_le c h]
    exact ⟨h0, h1⟩
  · have hb := mul_le_mul_of_nonneg_left (bump_le_one t) hc0
    have hb' := mul_nonneg hc0 (bump_nonneg t)
    rw [dip]
    constructor <;> linarith

/-- The height `dip (1 / 8)` has a critical point: it is no strictly rising height. -/
theorem exists_deriv_dip_eq_zero : ∃ t : ℝ, deriv (dip (1 / 8)) t = 0 := by
  obtain ⟨t, -, ht⟩ := exists_deriv_eq_slope bump (by norm_num : (3 / 8 : ℝ) < 1 / 2)
    contDiff_bump.continuous.continuousOn
    (contDiff_bump.differentiable (by simp)).differentiableOn
  rw [bump_half, bump_of_le le_rfl] at ht
  have hb : HasDerivAt bump (deriv bump t) t :=
    (contDiff_bump.differentiable (by simp)).differentiableAt.hasDerivAt
  have hd : HasDerivAt (dip (1 / 8)) (1 - 1 / 8 * deriv bump t) t :=
    (hasDerivAt_id t).sub (hb.const_mul (1 / 8))
  refine ⟨t, ?_⟩
  rw [hd.deriv, ht]
  norm_num

/-! ### The turn -/

/-- The curve `t ↦ z * exp (2π i ramp t)` on the unit circle: it rests at `z` up to the time
`1 / 4` and from the time `3 / 4` on, and turns once around the circle in between. -/
def turn (z : Circle) (t : ℝ) : Circle := z * Circle.exp (2 * π * ramp t)

/-- The curve `turn` that starts at `Circle.exp a` is at `Circle.exp (a + 2 * π * ramp t)` at the
time `t`. -/
theorem turn_exp (a t : ℝ) : turn (Circle.exp a) t = Circle.exp (a + 2 * π * ramp t) := by
  rw [turn, Circle.exp_add]

/-- The curve `turn z` rests at `z` up to the time `1 / 4`. -/
theorem turn_of_le (z : Circle) {t : ℝ} (h : t ≤ 1 / 4) : turn z t = z := by
  rw [turn, ramp_of_le h, mul_zero, Circle.exp_zero, mul_one]

/-- The curve `turn z` rests at `z` from the time `3 / 4` on. -/
theorem turn_of_ge (z : Circle) {t : ℝ} (h : 3 / 4 ≤ t) : turn z t = z := by
  rw [turn, ramp_of_ge h, mul_one, Circle.exp_two_pi, mul_one]

/-- At the time `1 / 2` the curve `turn z` is not at `z`. -/
theorem turn_half_ne (z : Circle) : turn z (1 / 2) ≠ z := by
  rw [turn, ramp_half, show 2 * π * (1 / 2) = π by ring]
  intro h
  exact Circle.exp_pi_ne_one (mul_left_cancel (h.trans (mul_one z).symm))

/-- The curve `turn z` on the circle is smooth. -/
theorem contMDiff_turn (z : Circle) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (turn z) := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  have h : turn (Circle.exp a) = Circle.exp ∘ fun t => a + 2 * π * ramp t :=
    funext fun t => turn_exp a t
  rw [h]
  exact contMDiff_circleExp.comp
    (contDiff_const.add (contDiff_const.mul contDiff_ramp)).contMDiff

/-- Between the times `1 / 4` and `3 / 4` the velocity of the turn does not vanish. -/
theorem mfderiv_turn_ne_zero (z : Circle) {t : ℝ} (h1 : 1 / 4 < t) (h2 : t < 3 / 4) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (turn z) t ≠ 0 := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  have h : turn (Circle.exp a) = Circle.exp ∘ fun t => a + 2 * π * ramp t :=
    funext fun t => turn_exp a t
  have hθ : HasDerivAt (fun t => a + 2 * π * ramp t) (2 * π * deriv ramp t) t :=
    (((contDiff_ramp.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul
      (2 * π)).const_add a
  have hθ' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => a + 2 * π * ramp t) t
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * π * deriv ramp t)) :=
    hθ.hasFDerivAt.hasMFDerivAt
  have hexp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp ((fun t => a + 2 * π * ramp t) t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (a + 2 * π * ramp t)) :=
    (Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt
  rw [h, (hexp.comp t hθ').mfderiv]
  intro h0
  have h3 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => L 1) h0
  change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (a + 2 * π * ramp t)
    (ContinuousLinearMap.toSpanSingleton ℝ (2 * π * deriv ramp t) (1 : ℝ)) :
      EuclideanSpace ℝ (Fin 1)) = 0 at h3
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Manifold.mfderiv_circleExp_apply] at h3
  have hpos : 0 < 2 * π * deriv ramp t := mul_pos (by positivity) (deriv_ramp_pos h1 h2)
  exact smul_ne_zero hpos.ne' (Manifold.circleExpVelocity_ne_zero _) h3

/-- The curve `t ↦ (turn z t, dip c t)` in the circle times the line is injective. -/
theorem eq_of_turn_eq (z : Circle) (c : ℝ) {t t' : ℝ} (h : turn z t = turn z t')
    (hd : dip c t = dip c t') : t = t' := by
  have key : ∀ {u v : ℝ}, u < v → ramp u = ramp v → dip c u = dip c v → False := by
    intro u v huv hr hdip
    rcases le_or_gt v (1 / 4) with hv | hv
    · rw [dip_of_le c (by linarith), dip_of_le c (by linarith)] at hdip
      linarith
    rcases le_or_gt (3 / 4) u with hu | hu
    · rw [dip_of_ge c (by linarith), dip_of_ge c (by linarith)] at hdip
      linarith
    have h1 : ramp (max u (1 / 4)) = ramp u := by
      rcases le_total u (1 / 4) with h | h
      · rw [max_eq_right h, ramp_of_le h, ramp_of_le le_rfl]
      · rw [max_eq_left h]
    have h2 : ramp (min v (3 / 4)) = ramp v := by
      rcases le_total v (3 / 4) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, ramp_of_ge h, ramp_of_ge le_rfl]
    have h3 := ramp_lt_ramp (le_max_right u (1 / 4)) (min_le_right v (3 / 4))
      (max_lt (lt_min huv hu) (lt_min hv (by norm_num)))
    rw [h1, h2] at h3
    exact h3.ne hr
  have jump : ∀ {u v : ℝ}, ramp u = ramp v + 1 → dip c u = dip c v → False := by
    intro u v hr hdip
    have hu : 3 / 4 ≤ u := by
      by_contra hu
      linarith [ramp_lt_one (not_le.1 hu), ramp_nonneg v]
    have hv : v ≤ 1 / 4 := by
      by_contra hv
      linarith [ramp_pos (not_le.1 hv), ramp_le_one u]
    rw [dip_of_ge c (by linarith), dip_of_le c (by linarith)] at hdip
    linarith
  rw [turn, turn] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel h)
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hm' : ramp t = ramp t' + m := by
    have : 2 * π * (ramp t - ramp t' - m) = 0 := by linear_combination hm
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hπ.ne'
    · linarith
  have hm1 : (m : ℝ) < 2 := by linarith [ramp_le_one t, ramp_nonneg t']
  have hm2 : (-2 : ℝ) < m := by linarith [ramp_le_one t', ramp_nonneg t]
  have hm1' : m < 2 := by exact_mod_cast hm1
  have hm2' : -2 < m := by exact_mod_cast hm2
  interval_cases m
  · exact (jump (by push_cast at hm'; linarith) hd.symm).elim
  · rw [Int.cast_zero, add_zero] at hm'
    rcases lt_trichotomy t t' with htt | htt | htt
    · exact (key htt hm' hd).elim
    · exact htt
    · exact (key htt hm'.symm hd.symm).elim
  · exact (jump (by push_cast at hm'; linarith) hd).elim

/-! ### The strand on the torus -/

/-- The torus has no boundary. -/
theorem interior_torus : ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) = univ :=
  ModelWithCorners.interior_eq_univ

/-- Every point of the torus is an interior point. -/
theorem mem_interior_torus (p : Circle × Circle) :
    p ∈ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) := by
  rw [interior_torus]
  exact mem_univ p

/-- The curve `t ↦ (turn p.1 t, p.2)` on the torus is smooth. -/
theorem contMDiff_torus (p : Circle × Circle) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun t => (turn p.1 t, p.2) :=
  (contMDiff_turn p.1).prodMk contMDiff_const

/-- Between the times `1 / 4` and `3 / 4` the velocity of the curve `t ↦ (turn z t, w)` on the
torus does not vanish. -/
theorem mfderiv_torus_ne_zero (p : Circle × Circle) {t : ℝ} (h1 : 1 / 4 < t) (h2 : t < 3 / 4) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun t => (turn p.1 t, p.2)) t ≠ 0 := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (turn p.1) t :=
    (contMDiff_turn p.1).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun _ : ℝ => p.2) t := mdifferentiableAt_const
  rw [mfderiv_prodMk hf hg]
  intro h0
  apply mfderiv_turn_ne_zero p.1 h1 h2
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg Prod.fst (congrArg (fun L => L v) h0)

end TorusStrand
