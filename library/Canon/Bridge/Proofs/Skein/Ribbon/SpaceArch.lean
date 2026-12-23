/-
Arches in space with given horizontal ends.
-/
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Arches in space

An arch is a curve in space given in cylindrical coordinates about the third axis, with parameter
in `(-4, 4)`. Its distance from the axis is one fixed function, which is `4 - |σ|` away from the
middle and decreases strictly in `|σ|`. Towards each end the arch runs horizontally along a radius,
at the height and in the direction of that end; it descends to a height of its own and turns there
in the middle. Arches with different directions at all their ends and with different heights of
turning are disjoint, and so every graph is drawn in space with all its vertices on the axis.

## Main definitions

* `RibbonSkein.OtherBridge.SpaceArch`, `RibbonSkein.OtherBridge.SpaceArch.curve`: arches.
* `RibbonSkein.OtherBridge.SpaceArch.tubeMap`: a map of space that is a positive local
  diffeomorphism along an arch.

## Main results

* `RibbonSkein.OtherBridge.SpaceArch.eq_of_curve_eq`: arches meet only in themselves.
* `RibbonSkein.OtherBridge.SpaceArch.preservesOrientationAt_tubeMap`: positivity along an arch.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology
open Canon Canon.GraphSplitting

namespace RibbonSkein.OtherBridge

/-- The even function that is the absolute value away from the middle and increases strictly with
it. -/
def archDip (σ : ℝ) : ℝ := σ * (smoothTransition (16 * σ) - smoothTransition (-(16 * σ)))

/-- The share of the turn made by an arch: `0` up to `-1/16` and `1` from `1/16` on. -/
def archTurn (σ : ℝ) : ℝ := smoothTransition (8 * σ + 1 / 2)

/-- The share of the height of an end: `0` up to `1/16` and `1` from `1/8` on. -/
def archLevel (σ : ℝ) : ℝ := smoothTransition (16 * σ - 1)

theorem contDiff_archDip : ContDiff ℝ ∞ archDip := by
  unfold archDip
  fun_prop

theorem contDiff_archTurn : ContDiff ℝ ∞ archTurn := by
  unfold archTurn
  fun_prop

theorem contDiff_archLevel : ContDiff ℝ ∞ archLevel := by
  unfold archLevel
  fun_prop

theorem archDip_neg (σ : ℝ) : archDip (-σ) = archDip σ := by
  simp only [archDip, mul_neg, neg_neg]
  ring

theorem archDip_of_nonneg {σ : ℝ} (hσ : 0 ≤ σ) :
    archDip σ = σ * smoothTransition (16 * σ) := by
  simp [archDip, smoothTransition.zero_of_nonpos (show -(16 * σ) ≤ 0 by linarith)]

theorem archDip_abs (σ : ℝ) : archDip |σ| = archDip σ := by
  rcases abs_choice σ with h | h <;> rw [h]
  exact archDip_neg σ

theorem archDip_eq_abs {σ : ℝ} (h : 1 / 16 ≤ |σ|) : archDip σ = |σ| := by
  rw [← archDip_abs, archDip_of_nonneg (abs_nonneg σ),
    smoothTransition.one_of_one_le (by linarith), mul_one]

theorem archDip_lt {σ : ℝ} (h : |σ| < 4) : archDip σ < 4 := by
  rw [← archDip_abs, archDip_of_nonneg (abs_nonneg σ)]
  calc |σ| * smoothTransition (16 * |σ|) ≤ |σ| * 1 :=
        mul_le_mul_of_nonneg_left (smoothTransition.le_one _) (abs_nonneg _)
    _ < 4 := by linarith

theorem abs_eq_of_archDip_eq {σ τ : ℝ} (h : archDip σ = archDip τ) : |σ| = |τ| := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a < b → archDip a < archDip b := fun {a b} ha hab => by
    rw [archDip_of_nonneg ha, archDip_of_nonneg (ha.trans hab.le)]
    exact (mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith)) ha).trans_lt
      (mul_lt_mul_of_pos_right hab (smoothTransition.pos_of_pos (by linarith)))
  rcases lt_trichotomy |σ| |τ| with h' | h' | h'
  · have := key (abs_nonneg σ) h'
    rw [archDip_abs, archDip_abs] at this
    linarith
  · exact h'
  · have := key (abs_nonneg τ) h'
    rw [archDip_abs, archDip_abs] at this
    linarith

theorem deriv_archDip_ne_zero {σ : ℝ} (h : 1 / 16 ≤ |σ|) : deriv archDip σ ≠ 0 := by
  have hd : HasDerivAt archDip
      (1 * (smoothTransition (16 * σ) - smoothTransition (-(16 * σ))) +
        σ * (deriv smoothTransition (16 * σ) * (16 * 1) -
          deriv smoothTransition (-(16 * σ)) * -(16 * 1))) σ :=
    (hasDerivAt_id σ).mul
      (((hasDerivAt_smoothTransition _).comp σ ((hasDerivAt_id σ).const_mul 16)).sub
        ((hasDerivAt_smoothTransition _).comp σ ((hasDerivAt_id σ).const_mul 16).neg))
  rw [hd.deriv]
  rcases le_abs.1 h with h | h
  · rw [smoothTransition.one_of_one_le (show 1 ≤ 16 * σ by linarith),
      smoothTransition.zero_of_nonpos (show -(16 * σ) ≤ 0 by linarith),
      deriv_smoothTransition_eq_zero (Or.inr (show 1 ≤ 16 * σ by linarith)),
      deriv_smoothTransition_eq_zero (Or.inl (show -(16 * σ) ≤ 0 by linarith))]
    norm_num
  · rw [smoothTransition.zero_of_nonpos (show 16 * σ ≤ 0 by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ -(16 * σ) by linarith),
      deriv_smoothTransition_eq_zero (Or.inl (show 16 * σ ≤ 0 by linarith)),
      deriv_smoothTransition_eq_zero (Or.inr (show 1 ≤ -(16 * σ) by linarith))]
    norm_num

theorem archTurn_of_le {σ : ℝ} (h : σ ≤ -(1 / 16)) : archTurn σ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem archTurn_of_ge {σ : ℝ} (h : 1 / 16 ≤ σ) : archTurn σ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem strictMonoOn_archTurn : StrictMonoOn archTurn (Icc (-(1 / 16)) (1 / 16)) :=
  fun a ha b hb hab => smoothTransition_strictMonoOn ⟨by linarith [ha.1], by linarith [ha.2]⟩
    ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)

theorem deriv_archTurn_pos {σ : ℝ} (h : |σ| < 1 / 16) : 0 < deriv archTurn σ := by
  have hd : HasDerivAt archTurn (deriv smoothTransition (8 * σ + 1 / 2) * (8 * 1)) σ :=
    (hasDerivAt_smoothTransition _).comp σ (((hasDerivAt_id σ).const_mul 8).add_const _)
  rw [hd.deriv]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact mul_pos (deriv_smoothTransition_pos (by linarith) (by linarith)) (by norm_num)

theorem archLevel_of_le {σ : ℝ} (h : σ ≤ 1 / 16) : archLevel σ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem archLevel_of_ge {σ : ℝ} (h : 1 / 8 ≤ σ) : archLevel σ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- An arch: the directions and the heights of its two ends, `false` for the initial one, and the
height at which it turns. -/
structure SpaceArch where
  /-- The direction of an end. -/
  angle : Bool → ℝ
  /-- The height of an end. -/
  height : Bool → ℝ
  /-- The height of the middle. -/
  level : ℝ

namespace SpaceArch

variable (A : SpaceArch)

/-- The direction along an arch. -/
def direction (σ : ℝ) : ℝ := A.angle false + (A.angle true - A.angle false) * archTurn σ

/-- The height along an arch. -/
def altitude (σ : ℝ) : ℝ :=
  A.level + (A.height true - A.level) * archLevel σ + (A.height false - A.level) * archLevel (-σ)

/-- The curve of an arch. -/
def curve (σ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(4 - archDip σ) * cos (A.direction σ), (4 - archDip σ) * sin (A.direction σ), A.altitude σ]

theorem contDiff_direction : ContDiff ℝ ∞ A.direction :=
  contDiff_const.add (contDiff_const.mul contDiff_archTurn)

theorem contDiff_altitude : ContDiff ℝ ∞ A.altitude :=
  (contDiff_const.add (contDiff_const.mul contDiff_archLevel)).add
    (contDiff_const.mul (contDiff_archLevel.comp contDiff_neg))

theorem contDiff_curve : ContDiff ℝ ∞ A.curve := by
  have hr : ContDiff ℝ ∞ fun σ => 4 - archDip σ := contDiff_const.sub contDiff_archDip
  refine (contDiff_piLp 2).2 fun l => ?_
  fin_cases l
  · exact hr.mul A.contDiff_direction.cos
  · exact hr.mul A.contDiff_direction.sin
  · exact A.contDiff_altitude

theorem direction_of_abs {σ : ℝ} (h : 1 / 16 ≤ |σ|) :
    A.direction σ = A.angle (decide (0 < σ)) := by
  rcases le_abs.1 h with h | h
  · rw [decide_eq_true (show 0 < σ by linarith), direction, archTurn_of_ge h]
    ring
  · rw [decide_eq_false (show ¬0 < σ by linarith), direction, archTurn_of_le (by linarith)]
    ring

theorem altitude_of_abs_le {σ : ℝ} (h : |σ| ≤ 1 / 16) : A.altitude σ = A.level := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [altitude, archLevel_of_le h2, archLevel_of_le (show -σ ≤ 1 / 16 by linarith)]

/-- Near an end the arch runs along a radius. -/
theorem curve_end (s : Bool) {σ : ℝ} (h : 1 / 8 ≤ Canon.Skein.endSign s * σ) :
    A.curve σ = (4 - Canon.Skein.endSign s * σ) • Canon.Skein.radialVector (A.angle s) +
      !₂[0, 0, A.height s] := by
  have habs : |σ| = Canon.Skein.endSign s * σ := by
    cases s <;> simp only [Canon.Skein.endSign, Bool.false_eq_true, if_false, if_true] at h ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hd : A.direction σ = A.angle s := by
    rw [A.direction_of_abs (by linarith)]
    cases s <;> simp only [Canon.Skein.endSign, Bool.false_eq_true, if_false, if_true] at h
    · rw [decide_eq_false (by linarith : ¬0 < σ)]
    · rw [decide_eq_true (by linarith : 0 < σ)]
  have ha : A.altitude σ = A.height s := by
    cases s <;> simp only [Canon.Skein.endSign, Bool.false_eq_true, if_false, if_true] at h
    · simp [altitude, archLevel_of_le (show σ ≤ 1 / 16 by linarith),
        archLevel_of_ge (show 1 / 8 ≤ -σ by linarith)]
    · simp [altitude, archLevel_of_ge (show 1 / 8 ≤ σ by linarith),
        archLevel_of_le (show -σ ≤ 1 / 16 by linarith)]
  rw [curve, hd, ha, archDip_eq_abs (by linarith), habs]
  ext l
  fin_cases l <;> simp [Canon.Skein.radialVector]

theorem sq_add_sq_curve (σ : ℝ) :
    A.curve σ 0 ^ 2 + A.curve σ 1 ^ 2 = (4 - archDip σ) ^ 2 := by
  simp [curve]
  linear_combination (4 - archDip σ) ^ 2 * cos_sq_add_sin_sq (A.direction σ)

/-- An arch stays away from the axis. -/
theorem curve_ne_axis {σ : ℝ} (h : |σ| < 4) (z : ℝ) : A.curve σ ≠ !₂[0, 0, z] := fun e => by
  have h' := A.sq_add_sq_curve σ
  rw [e] at h'
  simp at h'
  nlinarith [archDip_lt h]

theorem direction_mem {s : Set ℝ} (hs : Convex ℝ s) (h : ∀ b, A.angle b ∈ s) (σ : ℝ) :
    A.direction σ ∈ s := by
  have := hs (h false) (h true) (sub_nonneg.2 (smoothTransition.le_one (8 * σ + 1 / 2)))
    (smoothTransition.nonneg _) (sub_add_cancel _ _)
  convert this using 1
  simp only [direction, archTurn, smul_eq_mul]
  ring

end SpaceArch

/-- Angles in `[0, 2π)` with the same cosine and sine are equal. -/
theorem eq_of_cos_eq_of_sin_eq {a b : ℝ} (ha : a ∈ Ico 0 (2 * π)) (hb : b ∈ Ico 0 (2 * π))
    (hc : cos a = cos b) (hs : sin a = sin b) : a = b := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have h1 : (k : ℝ) < 1 := by nlinarith [pi_pos, ha.1, ha.2, hb.1, hb.2]
  have h2 : (-1 : ℝ) < k := by nlinarith [pi_pos, ha.1, ha.2, hb.1, hb.2]
  have : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  subst this
  simp at hk
  linarith

/-- Arches with all their directions different and with different middles meet only in
themselves. -/
theorem SpaceArch.eq_of_curve_eq {ι : Type*} {A : ι → SpaceArch}
    (hA : ∀ e s, (A e).angle s ∈ Ico 0 (2 * π))
    (hangle : Function.Injective fun a : ι × Bool => (A a.1).angle a.2)
    (hlevel : Function.Injective fun e => (A e).level) {e e' : ι} {σ σ' : ℝ} (hσ : |σ| < 4)
    (hσ' : |σ'| < 4) (h : (A e).curve σ = (A e').curve σ') : e = e' ∧ σ = σ' := by
  have hr : archDip σ = archDip σ' := by
    have h1 := (A e).sq_add_sq_curve σ
    rw [h, (A e').sq_add_sq_curve σ'] at h1
    nlinarith [archDip_lt hσ, archDip_lt hσ']
  have habs := abs_eq_of_archDip_eq hr
  have hpos : (4 - archDip σ) ≠ 0 := by linarith [archDip_lt hσ]
  have hdir : (A e).direction σ = (A e').direction σ' := by
    refine eq_of_cos_eq_of_sin_eq ((A e).direction_mem (convex_Ico _ _) (hA e) σ)
      ((A e').direction_mem (convex_Ico _ _) (hA e') σ') ?_ ?_
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      simp [curve, ← hr] at this
      exact this.resolve_right hpos
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp [curve, ← hr] at this
      exact this.resolve_right hpos
  have hsign : ∀ {τ τ' : ℝ}, |τ| = |τ'| → decide (0 < τ) = decide (0 < τ') → τ = τ' :=
    fun {τ τ'} h h' => by
      rcases abs_eq_abs.1 h with h | h
      · exact h
      · simp only [decide_eq_decide, h] at h'
        rcases lt_trichotomy 0 τ' with h0 | h0 | h0
        · linarith [h'.2 h0]
        · rw [h, ← h0, neg_zero]
        · linarith [h'.1 (by linarith)]
  rcases le_or_gt (1 / 16) |σ| with hmid | hmid
  · rw [(A e).direction_of_abs hmid, (A e').direction_of_abs (habs ▸ hmid)] at hdir
    obtain ⟨rfl, hs⟩ := Prod.ext_iff.1 (hangle (a₁ := (e, _)) (a₂ := (e', _)) hdir)
    exact ⟨rfl, hsign habs hs⟩
  · obtain rfl : e = e' := hlevel (by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simpa [curve, (A e).altitude_of_abs_le hmid.le,
        (A e').altitude_of_abs_le (habs ▸ hmid.le)] using this)
    refine ⟨rfl, ?_⟩
    have hne : (A e).angle true - (A e).angle false ≠ 0 := sub_ne_zero.2 fun h =>
      by simpa using hangle (a₁ := (e, true)) (a₂ := (e, false)) h
    have := mul_left_cancel₀ hne (add_left_cancel hdir)
    exact strictMonoOn_archTurn.injOn (abs_le.1 hmid.le) (abs_le.1 (habs ▸ hmid.le)) this

namespace SpaceArch

variable (A : SpaceArch)

/-- The velocity of an arch has a horizontal part. -/
theorem horizontal_velocity_ne_zero (h : A.angle true ≠ A.angle false) {σ : ℝ} (hσ : |σ| < 4) :
    deriv A.curve σ 0 ^ 2 + deriv A.curve σ 1 ^ 2 ≠ 0 := by
  have hcoord : ∀ l : Fin 3, deriv A.curve σ l = deriv (fun τ => A.curve τ l) σ := fun l =>
    (((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt σ
      ((A.contDiff_curve.differentiable (by simp)) σ).hasDerivAt).deriv).symm
  have hr : HasDerivAt (fun τ => 4 - archDip τ) (-deriv archDip σ) σ :=
    ((contDiff_archDip.differentiable (by simp)) σ).hasDerivAt.const_sub 4
  have hθ : HasDerivAt A.direction ((A.angle true - A.angle false) * deriv archTurn σ) σ :=
    (((contDiff_archTurn.differentiable (by simp)) σ).hasDerivAt.const_mul _).const_add _
  rw [hcoord 0, hcoord 1, show deriv (fun τ => A.curve τ 0) σ = _ from (hr.mul hθ.cos).deriv,
    show deriv (fun τ => A.curve τ 1) σ = _ from (hr.mul hθ.sin).deriv]
  set a := -deriv archDip σ with ha
  set b := (A.angle true - A.angle false) * deriv archTurn σ with hb
  set r := 4 - archDip σ
  have hrpos : 0 < r := by linarith [archDip_lt hσ]
  have key : (a * cos (A.direction σ) + r * (-sin (A.direction σ) * b)) ^ 2 +
      (a * sin (A.direction σ) + r * (cos (A.direction σ) * b)) ^ 2 = a ^ 2 + r ^ 2 * b ^ 2 := by
    linear_combination (a ^ 2 + r ^ 2 * b ^ 2) * cos_sq_add_sin_sq (A.direction σ)
  rw [key]
  rcases le_or_gt (1 / 16) |σ| with hmid | hmid
  · have : a ≠ 0 := neg_ne_zero.2 (deriv_archDip_ne_zero hmid)
    positivity
  · have : b ≠ 0 := mul_ne_zero (sub_ne_zero.2 h) (deriv_archTurn_pos hmid).ne'
    positivity

/-- The horizontal vector of a horizontal velocity turned by a quarter. -/
def side (σ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-deriv A.curve σ 1, deriv A.curve σ 0, 0]

/-- The map of space that follows an arch along the first axis, sideways and upwards. -/
def tubeMap (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  A.curve (y 0) + y 1 • A.side (y 0) + y 2 • !₂[0, 0, 1]

theorem tubeMap_axisPoint (σ : ℝ) : A.tubeMap (axisPoint σ) = A.curve σ := by
  simp [tubeMap, axisPoint]

theorem contDiff_side : ContDiff ℝ ∞ A.side := by
  have h : ∀ l : Fin 3, ContDiff ℝ ∞ fun σ => deriv A.curve σ l := fun l =>
    (contDiff_piLp_apply (p := 2) (i := l)).comp
      (contDiff_infty_iff_deriv.1 A.contDiff_curve).2
  refine (contDiff_piLp 2).2 fun l => ?_
  fin_cases l
  · exact (h 1).neg
  · exact h 0
  · exact contDiff_const

theorem contDiff_tubeMap : ContDiff ℝ ∞ A.tubeMap := by
  have hp : ∀ l : Fin 3, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y l := fun l =>
    contDiff_piLp_apply (p := 2) (i := l)
  exact ((A.contDiff_curve.comp (hp 0)).add ((hp 1).smul (A.contDiff_side.comp (hp 0)))).add
    ((hp 2).smul contDiff_const)

/-- Along an arch its map preserves the orientation of space. -/
theorem preservesOrientationAt_tubeMap (h : A.angle true ≠ A.angle false) {σ : ℝ}
    (hσ : |σ| < 4) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) A.tubeMap
      (axisPoint σ) := by
  rw [preservesOrientationAt_iff_det_pos]
  have hj : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) (axisPoint σ) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have e0 : (axisPoint σ) 0 = σ := by simp [axisPoint]
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => A.curve (y 0))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (deriv A.curve σ)) (axisPoint σ) :=
    (HasFDerivAt.comp (g := A.curve) (axisPoint σ)
      (g' := (1 : ℝ →L[ℝ] ℝ).smulRight (deriv A.curve σ)) (by
        rw [e0]; exact ((A.contDiff_curve.differentiable (by simp)) σ).hasDerivAt.hasFDerivAt)
      (hj 0)).congr_fderiv (by ext v; simp)
  have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => A.side (y 0))
      ((fderiv ℝ A.side σ).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) (axisPoint σ) :=
    HasFDerivAt.comp (g := A.side) (g' := fderiv ℝ A.side σ) (axisPoint σ)
      (by rw [e0]; exact ((A.contDiff_side.differentiable (by simp)) σ).hasFDerivAt) (hj 0)
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (deriv A.curve σ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (A.side σ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight !₂[0, 0, 1]
  have hD : HasFDerivAt A.tubeMap D (axisPoint σ) :=
    ((hc.add ((hj 1).smul hs)).add ((hj 2).smul_const !₂[0, 0, 1])).congr_fderiv
      (by ext v; simp [D, axisPoint])
  rw [hD.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  have hne := A.horizontal_velocity_ne_zero h hσ
  simp [LinearMap.toMatrix_apply, D, side]
  nlinarith [sq_nonneg (deriv A.curve σ 0), sq_nonneg (deriv A.curve σ 1),
    lt_of_le_of_ne (add_nonneg (sq_nonneg (deriv A.curve σ 0)) (sq_nonneg (deriv A.curve σ 1)))
      hne.symm]

end SpaceArch

end RibbonSkein.OtherBridge
