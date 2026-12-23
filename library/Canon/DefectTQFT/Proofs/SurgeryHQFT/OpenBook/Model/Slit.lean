/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Configuration
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Opening the slits to round holes

In coordinates along a slit the closing multiplies the ordinate by a factor that depends on the
distance from the centre only, vanishes on the hole and is one from twice its radius on.  For
centres that are apart these closings do not interfere, so together they are one smooth map, which
closes all holes.  Off the holes its inverse is the opening, smooth off the slits; a point of a
slit itself has two images, told apart by a side.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.frame`: the coordinates along a slit.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.push`, `collapse`: the opening and the closing.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.collapse_push`, `push_collapse`: they are inverse.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.continuous_push`: continuity on each side.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.contDiff_collapse`, `det_fderiv_collapse_pos`,
  `contDiffAt_push`, `det_fderiv_push_pos`: smooth with positive Jacobian off holes and slits.
-/

open Set Filter Topology
open Complex (I)
open scoped ContDiff

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Model

variable {n : ℕ}

/-- The coordinates of a point along the slit about `a`. -/
def frame (a z : ℂ) : ℂ :=
  (z - a) / slitDir

theorem slitDir_ne_zero : slitDir ≠ 0 := fun h => by
  have := norm_slitDir
  simp [h] at this

theorem add_slitDir_mul_frame (a z : ℂ) : a + slitDir * frame a z = z := by
  rw [frame, mul_div_cancel₀ _ slitDir_ne_zero, add_sub_cancel]

theorem norm_frame (a z : ℂ) : ‖frame a z‖ = ‖z - a‖ := by
  rw [frame, norm_div, norm_slitDir, div_one]

theorem frame_shift (a z : ℂ) (δ : ℝ) :
    frame a (z + δ • (I * slitDir)) = frame a z + δ * I := by
  rw [frame, frame, Complex.real_smul, add_sub_right_comm, add_div, mul_div_assoc,
    mul_div_cancel_right₀ _ slitDir_ne_zero]

theorem continuous_frame {T : Type*} [TopologicalSpace T] {a z : T → ℂ} (ha : Continuous a)
    (hz : Continuous z) : Continuous fun t => frame (a t) (z t) :=
  (hz.sub ha).div_const _

/-! ### One slit -/

/-- Half of the chord at the abscissa `x` of the circle on a slit. -/
def chord (x : ℝ) : ℝ :=
  √(1 / 400 - x ^ 2)

theorem chord_le (x : ℝ) : chord x ≤ 1 / 20 := by
  rw [chord, Real.sqrt_le_iff]
  exact ⟨by norm_num, by nlinarith [sq_nonneg x]⟩

theorem chord_nonneg (x : ℝ) : 0 ≤ chord x :=
  Real.sqrt_nonneg _

theorem continuous_chord : Continuous chord :=
  (continuous_const.sub (continuous_pow 2)).sqrt

theorem chord_ne_zero {x : ℝ} : chord x ≠ 0 ↔ |x| < 1 / 20 := by
  rw [chord, ne_eq, Real.sqrt_eq_zero', not_le, sub_pos,
    show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, sq_lt_sq, abs_of_pos (a := (1 / 20 : ℝ))
    (by norm_num)]

theorem sq_chord {x : ℝ} (h : |x| ≤ 1 / 20) : chord x ^ 2 = 1 / 400 - x ^ 2 := by
  rw [chord, Real.sq_sqrt]
  nlinarith [abs_le.1 h]

/-- The factor of the closing: zero on the hole, one from twice its radius on. -/
def holeScale (ρ : ℝ) : ℝ :=
  Real.smoothTransition (20 * ρ - 1)

theorem contDiff_holeScale : ContDiff ℝ ∞ holeScale :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem monotone_holeScale : Monotone holeScale := fun a b h =>
  Real.smoothTransition.monotone (by linarith)

theorem holeScale_of_le {ρ : ℝ} (h : ρ ≤ 1 / 20) : holeScale ρ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem holeScale_pos {ρ : ℝ} (h : 1 / 20 < ρ) : 0 < holeScale ρ :=
  Real.smoothTransition.pos_of_pos (by linarith)

theorem holeScale_of_ge {ρ : ℝ} (h : 1 / 10 ≤ ρ) : holeScale ρ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The new ordinate of a point closed up. -/
def closed (o : ℂ) : ℝ :=
  holeScale ‖o‖ * o.im

theorem continuous_closed : Continuous closed :=
  (contDiff_holeScale.continuous.comp continuous_norm).mul Complex.continuous_im

theorem contDiff_closed : ContDiff ℝ ∞ closed := contDiff_iff_contDiffAt.2 fun o => by
  rcases eq_or_ne o 0 with rfl | ho
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 20 by norm_num)] with v hv
    rw [mem_ball_zero_iff] at hv
    rw [closed, holeScale_of_le hv.le, zero_mul]
  · exact (contDiff_holeScale.contDiffAt.comp o (contDiffAt_norm ℝ ho)).mul
      Complex.imCLM.contDiff.contDiffAt

theorem closed_of_far {o : ℂ} (ho : 1 / 10 ≤ ‖o‖) : closed o = o.im := by
  rw [closed, holeScale_of_ge ho, one_mul]

theorem closed_neg (x y : ℝ) : closed ⟨x, -y⟩ = -closed ⟨x, y⟩ := by
  rw [closed, closed, show ‖(⟨x, -y⟩ : ℂ)‖ = ‖(⟨x, y⟩ : ℂ)‖ by
    simp [Complex.norm_def, Complex.normSq_apply]]
  ring

theorem norm_mk_le {x y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) : ‖(⟨x, y⟩ : ℂ)‖ ≤ ‖(⟨x, z⟩ : ℂ)‖ := by
  simp only [Complex.norm_def, Complex.normSq_apply]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem closed_le {x y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) : closed ⟨x, y⟩ ≤ closed ⟨x, z⟩ :=
  mul_le_mul (monotone_holeScale (norm_mk_le hy h)) h hy (Real.smoothTransition.nonneg _)

/-- Above the hole the closed ordinate is positive. -/
theorem closed_pos {x y : ℝ} (h : chord x < y) : 0 < closed ⟨x, y⟩ := by
  have hy := (chord_nonneg x).trans_lt h
  refine mul_pos (holeScale_pos ?_) hy
  rcases le_or_gt |x| (1 / 20) with hx | hx
  · have hsq : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [sq_chord hx, norm_nonneg (⟨x, y⟩ : ℂ), chord_nonneg x]
  · exact hx.trans_le (Complex.abs_re_le_norm (⟨x, y⟩ : ℂ))

theorem closed_chord (x : ℝ) : closed ⟨x, chord x⟩ = 0 := by
  rcases eq_or_ne (chord x) 0 with h | h
  · simp [closed, h]
  have hx := (chord_ne_zero.1 h).le
  rw [closed, holeScale_of_le, zero_mul]
  have hsq : ‖(⟨x, chord x⟩ : ℂ)‖ ^ 2 = x ^ 2 + chord x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [sq_chord hx, norm_nonneg (⟨x, chord x⟩ : ℂ)]

theorem closed_lt {x y z : ℝ} (hy : chord x ≤ y) (h : y < z) : closed ⟨x, y⟩ < closed ⟨x, z⟩ := by
  have hy₀ := (chord_nonneg x).trans hy
  rcases hy.lt_or_eq with hy' | rfl
  · have hpos := closed_pos hy'
    have hq : 0 < holeScale ‖(⟨x, y⟩ : ℂ)‖ := (mul_pos_iff_of_pos_right
      ((chord_nonneg x).trans_lt hy')).1 hpos
    exact mul_lt_mul' (monotone_holeScale (norm_mk_le hy₀ h.le)) h hy₀
      (hq.trans_le (monotone_holeScale (norm_mk_le hy₀ h.le)))
  · rw [closed_chord]
    exact closed_pos h

theorem exists_closed_eq (x : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ∃ y ∈ Ici (chord x), closed ⟨x, y⟩ = v := by
  have hfar : closed ⟨x, v + 1⟩ = v + 1 := closed_of_far <| by
    have := Complex.abs_im_le_norm (⟨x, v + 1⟩ : ℂ)
    linarith [le_abs_self (v + 1)]
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc (f := fun y : ℝ => closed ⟨x, y⟩)
    (show chord x ≤ v + 1 by linarith [chord_le x])
    (continuous_closed.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn
    (show v ∈ Icc _ _ from ⟨(closed_chord x).trans_le hv, by rw [hfar]; linarith⟩)
  exact ⟨y, hy.1, e⟩

/-- The ordinate above the hole that closes up to the larger of `0` and `v`. -/
def rise (x v : ℝ) : ℝ :=
  Function.invFunOn (fun y => closed ⟨x, y⟩) (Ici (chord x)) (max 0 v)

theorem chord_le_rise (x v : ℝ) : chord x ≤ rise x v :=
  Function.invFunOn_mem (exists_closed_eq x (le_max_left 0 v))

theorem closed_rise (x v : ℝ) : closed ⟨x, rise x v⟩ = max 0 v :=
  Function.invFunOn_eq (f := fun y => closed ⟨x, y⟩) (exists_closed_eq x (le_max_left 0 v))

theorem rise_eq {x v y : ℝ} (hy : chord x ≤ y) (h : closed ⟨x, y⟩ = max 0 v) : rise x v = y := by
  rcases lt_trichotomy (rise x v) y with l | e | l
  · exact absurd (closed_lt (chord_le_rise x v) l) (by rw [closed_rise, h]; exact lt_irrefl _)
  · exact e
  · exact absurd (closed_lt hy l) (by rw [closed_rise, h]; exact lt_irrefl _)

theorem rise_zero (x : ℝ) : rise x 0 = chord x :=
  rise_eq le_rfl (by rw [closed_chord, max_self])

theorem rise_of_far {x v : ℝ} (hv : 0 ≤ v) (h : 1 / 10 ≤ ‖(⟨x, v⟩ : ℂ)‖) : rise x v = v := by
  refine rise_eq ?_ (by rw [closed_of_far h, max_eq_right hv])
  rcases eq_or_ne (chord x) 0 with e | e
  · exact e.trans_le hv
  have hx := (chord_ne_zero.1 e).le
  have hsq : ‖(⟨x, v⟩ : ℂ)‖ ^ 2 = x ^ 2 + v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [sq_chord hx, chord_nonneg x, abs_le.1 hx]

/-- The opening depends continuously on both coordinates. -/
theorem continuous_rise {T : Type*} [TopologicalSpace T] {x v : T → ℝ} (hx : Continuous x)
    (hv : Continuous v) : Continuous fun t => rise (x t) (v t) := by
  have hg : ∀ y : ℝ, Continuous fun t => closed ⟨x t, y⟩ := fun y =>
    continuous_closed.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (hx.prodMk continuous_const))
  have hm : Continuous fun t => max 0 (v t) := continuous_const.max hv
  refine continuous_iff_continuousAt.2 fun t => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a (chord (x t)) with hc | hc
    · filter_upwards [(continuous_chord.comp hx).continuousAt.eventually_const_lt hc] with s hs
      exact hs.trans_le (chord_le_rise _ _)
    · have hlt : closed ⟨x t, a⟩ < max 0 (v t) := closed_rise (x t) (v t) ▸ closed_lt hc ha
      filter_upwards [(hg a).continuousAt.eventually_lt hm.continuousAt hlt] with s hs
      by_contra hle
      have := closed_le ((chord_nonneg _).trans (chord_le_rise _ _)) (not_lt.1 hle) (x := x s)
      rw [closed_rise] at this
      linarith
  · have hgt : max 0 (v t) < closed ⟨x t, a⟩ :=
      closed_rise (x t) (v t) ▸ closed_lt (chord_le_rise _ _) ha
    filter_upwards [hm.continuousAt.eventually_lt (hg a).continuousAt hgt] with s hs
    by_contra hle
    have := closed_le ((chord_nonneg (x t)).trans ((chord_le_rise _ _).trans ha.le))
      (not_lt.1 hle) (x := x s)
    rw [closed_rise] at this
    linarith

/-- The new ordinate of a point opened on the side `b`. -/
def opened (b : Bool) (o : ℂ) : ℝ :=
  if 0 < o.im ∨ o.im = 0 ∧ b = true then rise o.re o.im else -rise o.re (-o.im)

theorem closed_opened (b : Bool) (o : ℂ) : closed ⟨o.re, opened b o⟩ = o.im := by
  rw [opened]
  split_ifs with c
  · rw [closed_rise, max_eq_right (c.elim le_of_lt fun e => e.1.ge)]
  · push Not at c
    rw [closed_neg, closed_rise, max_eq_right (by linarith [c.1]), neg_neg]

theorem opened_closed (b : Bool) (o : ℂ) (hu : chord o.re ≤ |o.im|)
    (hb : chord o.re ≠ 0 → closed o = 0 → (b = true ↔ 0 ≤ o.im)) :
    opened b ⟨o.re, closed o⟩ = o.im := by
  rcases le_total 0 o.im with hy | hy
  · rw [abs_of_nonneg hy] at hu
    have e : rise o.re (closed o) = o.im :=
      rise_eq hu (max_eq_right (mul_nonneg (Real.smoothTransition.nonneg _) hy)).symm
    rcases (show 0 ≤ closed o from mul_nonneg (Real.smoothTransition.nonneg _) hy).lt_or_eq
      with c | c
    · rw [opened, if_pos (Or.inl c)]
      exact e
    rw [← c, rise_zero] at e
    simp only [opened, ← c, lt_irrefl, true_and, false_or, neg_zero, rise_zero, e]
    split_ifs with hb'
    · rfl
    · rcases eq_or_ne o.im 0 with z | z
      · rw [z, neg_zero]
      · exact absurd ((hb (e ▸ z) c.symm).2 hy) hb'
  · rw [abs_of_nonpos hy] at hu
    have hc : closed o ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) hy
    have e : rise o.re (-closed o) = -o.im :=
      rise_eq hu (by rw [closed_neg, max_eq_right (neg_nonneg.2 hc)])
    rcases hc.lt_or_eq with c | c
    · rw [opened, if_neg (by
        push Not; exact ⟨c.le, fun h => absurd h c.ne⟩)]
      simp only [e, neg_neg]
    rw [c, neg_zero, rise_zero] at e
    simp only [opened, c, lt_irrefl, true_and, false_or, neg_zero, rise_zero, e, neg_neg]
    split_ifs with hb'
    · rcases eq_or_ne o.im 0 with z | z
      · rw [z, neg_zero]
      · have := (hb (e ▸ neg_ne_zero.2 z) c).1 hb'
        exact absurd (le_antisymm hy this) z
    · rfl

/-- An opened point is off the disc, and on the circle only from the slit. -/
theorem norm_opened (b : Bool) (o : ℂ) :
    1 / 20 ≤ ‖(⟨o.re, opened b o⟩ : ℂ)‖ ∧
      (‖(⟨o.re, opened b o⟩ : ℂ)‖ = 1 / 20 ↔ o.im = 0 ∧ |o.re| ≤ 1 / 20) := by
  set w : ℂ := ⟨o.re, opened b o⟩ with hw
  rcases lt_or_ge (1 / 20) |o.re| with hx | hx
  · have : 1 / 20 < ‖w‖ := hx.trans_le (Complex.abs_re_le_norm w)
    exact ⟨this.le, ⟨fun h => absurd h this.ne', fun h => absurd h.2 hx.not_ge⟩⟩
  obtain ⟨v, hv, hv', ho⟩ : ∃ v, 0 ≤ v ∧ (v = 0 ↔ o.im = 0) ∧ |opened b o| = rise o.re v := by
    rw [opened]
    split_ifs with c
    · exact ⟨o.im, c.elim le_of_lt fun e => e.1.ge, Iff.rfl,
        abs_of_nonneg ((chord_nonneg _).trans (chord_le_rise _ _))⟩
    · push Not at c
      exact ⟨-o.im, by linarith [c.1], neg_eq_zero,
        by rw [abs_neg, abs_of_nonneg ((chord_nonneg _).trans (chord_le_rise _ _))]⟩
  have hsq : ‖w‖ ^ 2 = o.re ^ 2 + |opened b o| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, hw]
    ring
  have hc := sq_chord hx
  have hge := chord_le_rise o.re v
  have hn := chord_nonneg o.re
  rw [ho] at hsq
  refine ⟨by nlinarith [norm_nonneg w], fun e => ⟨hv'.1 ?_, hx⟩, fun e => ?_⟩
  · have he : rise o.re v = chord o.re := by nlinarith
    have := closed_rise o.re v
    rw [he, closed_chord, max_eq_right hv] at this
    exact this.symm
  · rw [hv'.2 e.1, rise_zero] at hsq
    nlinarith [norm_nonneg w]

theorem opened_of_far (b : Bool) {o : ℂ} (ho : 1 / 10 ≤ ‖o‖) : opened b o = o.im := by
  rw [opened]
  split_ifs with c
  · exact rise_of_far (c.elim le_of_lt fun e => e.1.ge) ho
  · push Not at c
    rw [rise_of_far (by linarith [c.1]), neg_neg]
    rwa [show ‖(⟨o.re, -o.im⟩ : ℂ)‖ = ‖o‖ by simp [Complex.norm_def, Complex.normSq_apply]]

theorem opened_near (b : Bool) {o : ℂ} (ho : ‖o‖ < 1 / 10) :
    ‖(⟨o.re, opened b o⟩ : ℂ)‖ < 1 / 10 := by
  by_contra hc
  push Not at hc
  have e := closed_opened b o
  rw [closed_of_far hc] at e
  change opened b o = o.im at e
  rw [e] at hc
  exact absurd ho hc.not_gt

theorem closed_near {o : ℂ} (ho : ‖o‖ < 1 / 10) : ‖(⟨o.re, closed o⟩ : ℂ)‖ < 1 / 10 := by
  refine lt_of_le_of_lt ?_ ho
  have hle : |closed o| ≤ |o.im| := by
    rw [closed, abs_mul, abs_of_nonneg (a := holeScale _) (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
  simp only [Complex.norm_def, Complex.normSq_apply]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (closed o), sq_abs o.im, abs_nonneg (closed o)])

/-- Off the hole the ordinate grows. -/
theorem fderiv_closed_pos {o : ℂ} (ho : 1 / 20 < ‖o‖) : 0 < fderiv ℝ closed o I := by
  have hne : o ≠ 0 := fun h => by rw [h, norm_zero] at ho; norm_num at ho
  have hline : HasDerivAt (fun y : ℝ => (⟨o.re, y⟩ : ℂ)) I o.im := by
    simp only [Complex.mk_eq_add_mul_I]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := o.im)).mul_const I).const_add (o.re : ℂ)
  have hd : HasDerivAt (fun y : ℝ => closed ⟨o.re, y⟩) (fderiv ℝ closed o I) o.im :=
    ((contDiff_closed.differentiable (by simp)) o).hasFDerivAt.comp_hasDerivAt_of_eq o.im hline
      rfl
  have hn : HasDerivAt (fun y : ℝ => ‖(⟨o.re, y⟩ : ℂ)‖) (o.im / ‖o‖) o.im := by
    have hne' : o.re ^ 2 + o.im ^ 2 ≠ 0 := fun h => hne (Complex.ext
      (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg o.re, sq_nonneg o.im]))
      (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg o.re, sq_nonneg o.im])))
    have h := (((hasDerivAt_id o.im).pow 2).const_add (o.re ^ 2)).sqrt hne'
    have e : ∀ y : ℝ, ‖(⟨o.re, y⟩ : ℂ)‖ = √(o.re ^ 2 + y ^ 2) := fun y => by
      simp [Complex.norm_def, Complex.normSq_apply, sq]
    rw [← Complex.eta o] at hne ⊢
    simp only [e]
    exact h.congr_deriv (by simp; field_simp)
  have hq := (contDiff_holeScale.differentiable (by simp) _).hasDerivAt.comp o.im hn
  rw [hd.unique (hq.mul (hasDerivAt_id o.im))]
  simp only [Function.comp_apply, mul_one]
  have h0 : 0 ≤ deriv holeScale ‖(⟨o.re, o.im⟩ : ℂ)‖ := monotone_holeScale.deriv_nonneg
  rw [mul_assoc, show o.im / ‖o‖ * o.im = o.im ^ 2 / ‖o‖ by ring]
  linarith [holeScale_pos ho, mul_nonneg h0 (show 0 ≤ o.im ^ 2 / ‖o‖ by positivity)]

/-! ### All slits -/

variable (c : Fin n → ℂ)

/-- The opening of the slits, a point of the `k`th going to the side `b k`. -/
def push (b : Fin n → Bool) (z : ℂ) : ℂ :=
  z + ∑ k, (opened (b k) (frame (c k) z) - (frame (c k) z).im) • (I * slitDir)

/-- The closing of the holes. -/
def collapse (z : ℂ) : ℂ :=
  z + ∑ k, (closed (frame (c k) z) - (frame (c k) z).im) • (I * slitDir)

variable {c}

theorem frame_push_self (hc : IsCentres c) (b : Fin n → Bool) {z : ℂ} {k : Fin n}
    (hz : ‖z - c k‖ < 1 / 10) :
    frame (c k) (push c b z) = ⟨(frame (c k) z).re, opened (b k) (frame (c k) z)⟩ := by
  rw [push, Finset.sum_eq_single k (fun j _ hj => ?_) (by simp), frame_shift]
  · apply Complex.ext <;> simp
  · rw [opened_of_far, sub_self, zero_smul]
    rw [norm_frame]
    have := hc.apart j k hj
    have := norm_sub_le_norm_sub_add_norm_sub (c j) z (c k)
    rw [norm_sub_rev (c j) z] at this
    linarith

theorem frame_collapse_self (hc : IsCentres c) {z : ℂ} {k : Fin n} (hz : ‖z - c k‖ < 1 / 10) :
    frame (c k) (collapse c z) = ⟨(frame (c k) z).re, closed (frame (c k) z)⟩ := by
  rw [collapse, Finset.sum_eq_single k (fun j _ hj => ?_) (by simp), frame_shift]
  · apply Complex.ext <;> simp
  · rw [closed_of_far, sub_self, zero_smul]
    rw [norm_frame]
    have := hc.apart j k hj
    have := norm_sub_le_norm_sub_add_norm_sub (c j) z (c k)
    rw [norm_sub_rev (c j) z] at this
    linarith

/-- The pushes move nothing outside the discs of radius `1 / 10` about the slits. -/
theorem push_of_far (b : Fin n → Bool) {z : ℂ} (hz : ∀ k, 1 / 10 ≤ ‖z - c k‖) :
    push c b z = z := by
  simp only [push, add_eq_left]
  exact Finset.sum_eq_zero fun k _ => by
    rw [opened_of_far _ (by rw [norm_frame]; exact hz k), sub_self, zero_smul]

/-- The closing moves nothing outside the discs of radius `1 / 10` about the holes. -/
theorem collapse_of_far {z : ℂ} (hz : ∀ k, 1 / 10 ≤ ‖z - c k‖) : collapse c z = z := by
  simp only [collapse, add_eq_left]
  exact Finset.sum_eq_zero fun k _ => by
    rw [closed_of_far (by rw [norm_frame]; exact hz k), sub_self, zero_smul]

theorem norm_push_sub_lt (hc : IsCentres c) (b : Fin n → Bool) {z : ℂ} {k : Fin n}
    (hz : ‖z - c k‖ < 1 / 10) : ‖push c b z - c k‖ < 1 / 10 := by
  rw [← norm_frame, frame_push_self hc b hz]
  exact opened_near _ (by rwa [norm_frame])

theorem norm_collapse_sub_lt (hc : IsCentres c) {z : ℂ} {k : Fin n}
    (hz : ‖z - c k‖ < 1 / 10) : ‖collapse c z - c k‖ < 1 / 10 := by
  rw [← norm_frame, frame_collapse_self hc hz]
  exact closed_near (by rwa [norm_frame])

/-- **The closing undoes the opening.** -/
theorem collapse_push (hc : IsCentres c) (b : Fin n → Bool) (z : ℂ) :
    collapse c (push c b z) = z := by
  by_cases h : ∃ k, ‖z - c k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    rw [← add_slitDir_mul_frame (c k) (collapse c _),
      frame_collapse_self hc (norm_push_sub_lt hc b hk), frame_push_self hc b hk, closed_opened]
    exact add_slitDir_mul_frame (c k) z
  · push Not at h
    rw [push_of_far b h, collapse_of_far h]

/-- The opened points are off the holes. -/
theorem norm_push_sub (hc : IsCentres c) (b : Fin n → Bool) (z : ℂ) (k : Fin n) :
    1 / 20 ≤ ‖push c b z - c k‖ ∧ (‖push c b z - c k‖ = 1 / 20 ↔
      (frame (c k) z).im = 0 ∧ |(frame (c k) z).re| ≤ 1 / 20) := by
  rcases lt_or_ge ‖z - c k‖ (1 / 10) with hz | hz
  · rw [← norm_frame, frame_push_self hc b hz]
    exact norm_opened _ _
  have hfar : 1 / 10 ≤ ‖push c b z - c k‖ := by
    by_contra hlt
    push Not at hlt
    have := norm_collapse_sub_lt hc hlt
    rw [collapse_push hc b z] at this
    exact absurd this hz.not_gt
  refine ⟨by linarith, fun e => by linarith, fun e => ?_⟩
  have := Complex.norm_le_abs_re_add_abs_im (frame (c k) z)
  rw [norm_frame, e.1, abs_zero, add_zero] at this
  linarith [e.2]

/-- **The opening undoes the closing** on the sides chosen by the points of the circles. -/
theorem push_collapse (hc : IsCentres c) (b : Fin n → Bool) {w : ℂ}
    (hw : ∀ k, 1 / 20 ≤ ‖w - c k‖)
    (hb : ∀ k, (frame (c k) (collapse c w)).im = 0 → |(frame (c k) (collapse c w)).re| < 1 / 20 →
      (b k = true ↔ 0 ≤ (frame (c k) w).im)) :
    push c b (collapse c w) = w := by
  by_cases h : ∃ k, ‖w - c k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    have hb' := hb k
    rw [frame_collapse_self hc hk] at hb'
    rw [← add_slitDir_mul_frame (c k) (push c b _),
      frame_push_self hc b (norm_collapse_sub_lt hc hk), frame_collapse_self hc hk, opened_closed]
    · exact add_slitDir_mul_frame (c k) w
    · rcases lt_or_ge |(frame (c k) w).re| (1 / 20) with hx | hx
      · have hsq : ‖frame (c k) w‖ ^ 2 = (frame (c k) w).re ^ 2 + |(frame (c k) w).im| ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]; ring
        rw [norm_frame] at hsq
        nlinarith [hw k, sq_chord hx.le, chord_nonneg (frame (c k) w).re,
          abs_nonneg (frame (c k) w).im]
      · rw [chord, Real.sqrt_eq_zero'.2 (by nlinarith [sq_abs (frame (c k) w).re])]
        positivity
    · exact fun hne h0 => hb' h0 (chord_ne_zero.1 hne)
  · push Not at h
    rw [collapse_of_far h, push_of_far b h]

/-- Points of a slit have two images; the others one. -/
theorem push_eq_push_iff (hc : IsCentres c) (b b' : Fin n → Bool) (z z' : ℂ) :
    push c b z = push c b' z' ↔ z = z' ∧
      ∀ k, (frame (c k) z).im = 0 → |(frame (c k) z).re| < 1 / 20 → b k = b' k := by
  constructor
  · intro e
    have hz : z = z' := by rw [← collapse_push hc b z, e, collapse_push hc b' z']
    subst hz
    refine ⟨rfl, fun k h₀ h₁ => ?_⟩
    have hz : ‖z - c k‖ < 1 / 10 := by
      rw [← norm_frame]
      have := Complex.norm_le_abs_re_add_abs_im (frame (c k) z)
      rw [h₀, abs_zero, add_zero] at this
      linarith
    have := congrArg (frame (c k)) e
    rw [frame_push_self hc b hz, frame_push_self hc b' hz] at this
    have hh := congrArg Complex.im this
    have hpos := (chord_nonneg (frame (c k) z).re).lt_of_ne (chord_ne_zero.2 h₁).symm
    cases hb : b k <;> cases hb' : b' k <;> simp [opened, rise_zero, h₀, hb, hb'] at hh <;>
      first | rfl | linarith
  · rintro ⟨rfl, h⟩
    simp only [push, add_right_inj]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    rcases eq_or_ne (chord (frame (c k) z).re) 0 with e | e
    · by_cases h₀ : (frame (c k) z).im = 0 <;> simp [opened, e, h₀, rise_zero]
    simp only [opened]
    by_cases h₀ : (frame (c k) z).im = 0
    · rw [h k h₀ (chord_ne_zero.1 e)]
    · simp [h₀]

theorem notMem_frontier_of_ne_zero {T : Type*} [TopologicalSpace T] {y : T → ℝ} {p : Prop}
    (hy : Continuous y) {t : T} (hne : y t ≠ 0) :
    t ∉ frontier {t | 0 < y t ∨ y t = 0 ∧ p} := fun ht => by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcl : closure {t | 0 < y t ∨ y t = 0 ∧ p} ⊆ {t | 0 ≤ y t} :=
      closure_minimal (fun s hs => hs.elim le_of_lt fun e => e.1.ge)
        (isClosed_le continuous_const hy)
    exact absurd (hcl ht.1) (not_le.2 hlt)
  · exact ht.2 (interior_maximal (fun s hs => Or.inl hs) (isOpen_lt continuous_const hy) hgt)

/-- **The opening is continuous** where no slit is crossed. -/
theorem continuous_push {T : Type*} [TopologicalSpace T] {c : T → Fin n → ℂ} {z : T → ℂ}
    (hc : Continuous c) (hz : Continuous z) (b : Fin n → Bool)
    (hside : ∀ k, (b k = true ∧ ∀ t, 0 ≤ (frame (c t k) (z t)).im) ∨
      (b k = false ∧ ∀ t, (frame (c t k) (z t)).im ≤ 0) ∨
      ∀ t, (frame (c t k) (z t)).im = 0 → 1 / 20 ≤ |(frame (c t k) (z t)).re|) :
    Continuous fun t => push (c t) b (z t) := by
  refine hz.add (continuous_finsetSum _ fun k _ => ?_)
  have ho := continuous_frame ((continuous_apply k).comp hc) hz
  have hy := Complex.continuous_im.comp ho
  refine (Continuous.sub ?_ hy).smul continuous_const
  have hx := Complex.continuous_re.comp ho
  have hup : Continuous fun t => rise (frame (c t k) (z t)).re (frame (c t k) (z t)).im :=
    continuous_rise hx hy
  have hdown : Continuous fun t => -rise (frame (c t k) (z t)).re (-(frame (c t k) (z t)).im) :=
    (continuous_rise hx hy.neg).neg
  rcases hside k with ⟨hb, h⟩ | ⟨hb, h⟩ | h
  · refine hup.congr fun t => ?_
    rw [opened, if_pos ((h t).lt_or_eq.imp id fun e => ⟨e.symm, hb⟩)]
  · refine hdown.congr fun t => ?_
    rw [opened, if_neg (by simp [hb, (h t).not_gt])]
  · unfold opened
    refine continuous_if (fun t ht => ?_) hup.continuousOn hdown.continuousOn
    have h₀ : (frame (c t k) (z t)).im = 0 := by
      by_contra hne
      exact notMem_frontier_of_ne_zero hy hne ht
    have := h t h₀
    rw [h₀, neg_zero, rise_zero, show chord (frame (c t k) (z t)).re = 0 from by
      by_contra hne; exact absurd (chord_ne_zero.1 hne) this.not_gt, neg_zero]

theorem continuous_collapse (c : Fin n → ℂ) : Continuous (collapse c) :=
  continuous_id.add (continuous_finsetSum _ fun _ _ =>
    (((continuous_closed.comp (continuous_frame continuous_const continuous_id)).sub
      (Complex.continuous_im.comp (continuous_frame continuous_const continuous_id))).smul
        continuous_const))

/-! ### Smoothness -/

/-- A smooth map of the plane with positive Jacobian has smooth local inverses, with positive
Jacobian. -/
theorem contDiffAt_inverse {f g : ℂ → ℂ} {a : ℂ} {U : Set ℂ} (hf : ContDiffAt ℝ ∞ f a)
    (hd : 0 < (fderiv ℝ f a).det) (hU : U ∈ 𝓝 a) (hg : ∀ x ∈ U, g (f x) = x) :
    ContDiffAt ℝ ∞ g (f a) ∧ 0 < (fderiv ℝ g (f a)).det := by
  set e := (fderiv ℝ f a).toContinuousLinearEquivOfDetNeZero hd.ne'
  have hf' : HasFDerivAt f (e : ℂ →L[ℝ] ℂ) a := (hf.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set h := hf.localInverse hf' hn
  have hh : ContDiffAt ℝ ∞ h (f a) := hf.to_localInverse hf' hn
  have ha : h (f a) = a := hf.localInverse_apply_image hf' hn
  have hright : ∀ᶠ z in 𝓝 (f a), f (h z) = z :=
    (hf.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  have hgh : g =ᶠ[𝓝 (f a)] h := by
    filter_upwards [hright, hh.continuousAt.eventually_mem (ha.symm ▸ hU)] with z hz hzU
    exact (congrArg g hz).symm.trans (hg _ hzU)
  have hga : g (f a) = a := hg a (mem_of_mem_nhds hU)
  have hgc := hh.congr_of_eventuallyEq hgh
  refine ⟨hgc, ?_⟩
  have hcomp : fderiv ℝ (f ∘ g) (f a) = ContinuousLinearMap.id ℝ ℂ := by
    refine (Filter.EventuallyEq.fderiv_eq ?_).trans fderiv_id
    filter_upwards [hgh, hright] with z hz hz'
    rw [Function.comp_apply, hz, hz', id_eq]
  rw [fderiv_comp _ (by rw [hga]; exact hf.differentiableAt (by simp))
    (hgc.differentiableAt (by simp)), hga] at hcomp
  have hdet := congrArg ContinuousLinearMap.det hcomp
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at hdet
  exact (pos_iff_pos_of_mul_pos (hdet ▸ one_pos)).1 hd

/-- The determinant of a map of the plane, by the images of `1` and `i`. -/
theorem det_eq (D : ℂ →L[ℝ] ℂ) : D.det = (D 1).re * (D I).im - (D I).re * (D 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

theorem contDiff_frame (a : ℂ) : ContDiff ℝ ∞ (frame a) :=
  (contDiff_id.sub contDiff_const).div_const _

theorem contDiff_collapse (c : Fin n → ℂ) : ContDiff ℝ ∞ (collapse c) :=
  contDiff_id.add (ContDiff.sum fun k _ =>
    ((contDiff_closed.comp (contDiff_frame (c k))).sub
      (Complex.imCLM.contDiff.comp (contDiff_frame (c k)))).smul contDiff_const)

/-- A hole is kept away from by the closing of the others. -/
theorem le_norm_collapse_sub (hc : IsCentres c) {w : ℂ} {k : Fin n}
    (hw : 1 / 10 ≤ ‖w - c k‖) : 1 / 10 ≤ ‖collapse c w - c k‖ := by
  by_cases h : ∃ j, ‖w - c j‖ < 1 / 10
  · obtain ⟨j, hj⟩ := h
    have := norm_collapse_sub_lt hc hj
    have := norm_sub_le_norm_sub_add_norm_sub (c j) (collapse c w) (c k)
    rw [norm_sub_rev (c j) (collapse c w)] at this
    linarith [hc.apart j k (by rintro rfl; linarith)]
  · push Not at h
    rwa [collapse_of_far h]

/-- One closing in its own coordinates. -/
theorem det_fderiv_closing_pos {o : ℂ} (ho : 1 / 20 < ‖o‖) :
    ContDiffAt ℝ ∞ (fun v => (⟨v.re, closed v⟩ : ℂ)) o ∧
      0 < (fderiv ℝ (fun v => (⟨v.re, closed v⟩ : ℂ)) o).det := by
  set φ : ℂ → ℂ := fun v => v + ((closed v - v.im : ℝ) : ℂ) * I
  have e : (fun v => (⟨v.re, closed v⟩ : ℂ)) = φ := funext fun v =>
    Complex.ext (by simp [φ]) (by simp [φ])
  rw [e]
  refine ⟨(contDiff_id.add ((Complex.ofRealCLM.contDiff.comp
    (contDiff_closed.sub Complex.imCLM.contDiff)).mul contDiff_const)).contDiffAt, ?_⟩
  have hφ : HasFDerivAt φ (ContinuousLinearMap.id ℝ ℂ +
      I • Complex.ofRealCLM.comp (fderiv ℝ closed o - Complex.imCLM)) o :=
    (hasFDerivAt_id o).add ((Complex.ofRealCLM.hasFDerivAt.comp o
      (((contDiff_closed.differentiable (by simp)) o).hasFDerivAt.sub
        Complex.imCLM.hasFDerivAt)).mul_const I)
  rw [hφ.fderiv, det_eq]
  simpa using fderiv_closed_pos ho

/-- **One opening in its own coordinates is smooth off the slit**, with positive Jacobian. -/
theorem contDiffAt_opened (b : Bool) {o : ℂ} (ho : o.im = 0 → 1 / 20 < |o.re|) :
    ContDiffAt ℝ ∞ (fun v => (⟨v.re, opened b v⟩ : ℂ)) o ∧
      0 < (fderiv ℝ (fun v => (⟨v.re, opened b v⟩ : ℂ)) o).det := by
  set a : ℂ := ⟨o.re, opened b o⟩
  have ha : 1 / 20 < ‖a‖ := (norm_opened b o).1.lt_of_ne' fun e => by
    obtain ⟨h₀, h₁⟩ := (norm_opened b o).2.1 e
    exact h₁.not_gt (ho h₀)
  have hfa : (⟨a.re, closed a⟩ : ℂ) = o := Complex.ext rfl (closed_opened b o)
  have h := contDiffAt_inverse (det_fderiv_closing_pos ha).1 (det_fderiv_closing_pos ha).2
    (U := {x : ℂ | 1 / 20 < ‖x‖}) (g := fun v => (⟨v.re, opened b v⟩ : ℂ))
    ((isOpen_lt continuous_const continuous_norm).mem_nhds ha) fun x hx =>
      Complex.ext rfl (opened_closed b x (by
        rcases le_or_gt |x.re| (1 / 20) with h | h
        · have hsq : ‖x‖ ^ 2 = x.re ^ 2 + |x.im| ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]; ring
          have hx' : 1 / 20 < ‖x‖ := hx
          nlinarith [sq_chord h, chord_nonneg x.re, abs_nonneg x.im]
        · by_contra hlt
          exact h.not_gt (chord_ne_zero.1 fun e => hlt (e.trans_le (abs_nonneg _))))
        fun hne h0 => by
          exfalso
          rcases mul_eq_zero.1 h0 with h | h
          · exact (holeScale_pos hx).ne' h
          · have hre : ‖x‖ = |x.re| := by
              rw [← Complex.re_add_im x, h]; simp
            have hx' : 1 / 20 < ‖x‖ := hx
            linarith [chord_ne_zero.1 hne])
  rwa [hfa] at h

/-- **Off the holes the closing is orientation preserving.** -/
theorem det_fderiv_collapse_pos (hc : IsCentres c) {w : ℂ} (hw : ∀ k, 1 / 20 < ‖w - c k‖) :
    0 < (fderiv ℝ (collapse c) w).det := by
  by_cases h : ∃ k, ‖w - c k‖ ≤ 1 / 10
  swap
  · push Not at h
    have e : collapse c =ᶠ[𝓝 w] id := by
      filter_upwards [eventually_all.2 fun k => (continuous_id.sub continuous_const).norm
        |>.continuousAt.eventually_const_lt (h k)] with z hz
      exact collapse_of_far fun k => (hz k).le
    rw [e.fderiv_eq, fderiv_id, det_eq]
    simp
  obtain ⟨k, hk⟩ := h
  set φ : ℂ → ℂ := fun o => (⟨o.re, closed o⟩ : ℂ)
  have hoth : ∀ j, j ≠ k → 1 / 10 < ‖w - c j‖ := fun j hj => by
    have := norm_sub_le_norm_sub_add_norm_sub (c j) w (c k)
    rw [norm_sub_rev (c j) w] at this
    linarith [hc.apart j k hj]
  have e : collapse c =ᶠ[𝓝 w] fun z => c k + slitDir * φ (frame (c k) z) := by
    filter_upwards [eventually_all.2 fun j => (eventually_imp_distrib_left.2 fun hj =>
      (continuous_id.sub continuous_const).norm.continuousAt.eventually_const_lt (hoth j hj) :
        ∀ᶠ z in 𝓝 w, j ≠ k → 1 / 10 < ‖z - c j‖)] with z hz
    rw [collapse, Finset.sum_eq_single k (fun j _ hj => by
      rw [closed_of_far (by rw [norm_frame]; exact (hz j hj).le), sub_self, zero_smul]) (by simp)]
    conv_lhs => rw [← add_slitDir_mul_frame (c k) z]
    simp only [φ, add_slitDir_mul_frame, Complex.real_smul, Complex.mk_eq_add_mul_I,
      Complex.ofReal_sub]
    linear_combination (add_slitDir_mul_frame (c k) z).symm -
      slitDir * Complex.re_add_im (frame (c k) z)
  set o := frame (c k) w
  obtain ⟨hsm, hdet⟩ := det_fderiv_closing_pos (show 1 / 20 < ‖o‖ by rw [norm_frame]; exact hw k)
  set D' := fderiv ℝ φ o
  have hφ : HasFDerivAt φ D' o := (hsm.differentiableAt (by simp)).hasFDerivAt
  have hframe : HasFDerivAt (frame (c k)) (slitDir⁻¹ • ContinuousLinearMap.id ℝ ℂ) w := by
    show HasFDerivAt (fun z => (z - c k) / slitDir) _ w
    simpa only [div_eq_mul_inv, id] using
      ((hasFDerivAt_id (𝕜 := ℝ) w).sub_const (c k)).mul_const slitDir⁻¹
  have hcol := (((hφ.comp w hframe).const_mul slitDir).const_add (c k)).congr_of_eventuallyEq e
  have hs : ∀ a : ℂ, (a • ContinuousLinearMap.id ℝ ℂ).det = Complex.normSq a := fun a => by
    rw [det_eq]
    simp [Complex.normSq_apply]
  have hsd : Complex.normSq slitDir = 1 := by rw [Complex.normSq_eq_norm_sq, norm_slitDir, one_pow]
  rw [hcol.fderiv, show slitDir • D'.comp (slitDir⁻¹ • ContinuousLinearMap.id ℝ ℂ) =
      (slitDir • ContinuousLinearMap.id ℝ ℂ).comp
        (D'.comp (slitDir⁻¹ • ContinuousLinearMap.id ℝ ℂ)) by ext; simp]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    at hs ⊢
  rw [hs, hs, Complex.normSq_inv, hsd, inv_one, one_mul, mul_one]
  exact hdet

/-- **Off the slits the opening is smooth and orientation preserving.** -/
theorem contDiffAt_push (hc : IsCentres c) (b : Fin n → Bool) {z : ℂ}
    (hz : ∀ k, (frame (c k) z).im = 0 → 1 / 20 < |(frame (c k) z).re|) :
    ContDiffAt ℝ ∞ (push c b) z ∧ 0 < (fderiv ℝ (push c b) z).det := by
  set U := {x : ℂ | ∀ k, 1 / 20 < ‖x - c k‖}
  have ha : push c b z ∈ U := fun k => (norm_push_sub hc b z k).1.lt_of_ne' fun e => by
    obtain ⟨h₀, h₁⟩ := (norm_push_sub hc b z k).2.1 e
    exact h₁.not_gt (hz k h₀)
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)
  have hg : ∀ x ∈ U, push c b (collapse c x) = x := fun x hx =>
    push_collapse hc b (fun k => (hx k).le) fun k h₀ h₁ => by
      exfalso
      rcases lt_or_ge ‖x - c k‖ (1 / 10) with hk | hk
      · rw [frame_collapse_self hc hk] at h₀ h₁
        simp only at h₀ h₁
        have := hx k
        rw [← norm_frame] at this
        have hpos := mul_eq_zero.1 h₀
        rw [or_iff_right (holeScale_pos this).ne'] at hpos
        rw [← Complex.re_add_im (frame (c k) x), hpos] at this
        simp at this
        linarith
      · have := le_norm_collapse_sub hc hk
        rw [← norm_frame, ← Complex.re_add_im (frame (c k) (collapse c x)), h₀] at this
        simp at this
        linarith
  have h := contDiffAt_inverse (contDiff_collapse c).contDiffAt
    (det_fderiv_collapse_pos hc ha) (hU.mem_nhds ha) hg
  rwa [collapse_push hc b z] at h

end DefectTQFT.SurgeryHQFT.OpenBook.Model

end
