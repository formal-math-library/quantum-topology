/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ColumnEnds
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ColumnSquash
import Canon.Lemmas.Analysis.SmoothSaturation
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The column of five bands

The five coupons of a move lie at five heights.  Around each the place from left to right is read
by a constant direction, which changes only in the four gaps between, and the depth by the
direction at a right angle.  Next to a coupon both readings lean with the height and the depth
with the place, so that the coupon stands upright in the plane of the centres; next to the two
ends of the column three given verticals lie in that plane.

## Main definitions

* `DefectTQFT.MoveBall.Bands`: the directions, the leanings and the three places at either end.
* `DefectTQFT.MoveBall.Bands.shape`: the column.

## Main results

* `DefectTQFT.MoveBall.Bands.dirAt_of_mem`: the direction around a band.
* `DefectTQFT.MoveBall.Bands.read_band`: the reading next to a coupon.
* `DefectTQFT.MoveBall.Bands.read_end`, `DefectTQFT.MoveBall.Bands.fderiv_read_end`: the reading
  of the verticals at the ends.
* `DefectTQFT.MoveBall.Bands.read_mem_openCube`: the reading between the ends is in the cube.
* `DefectTQFT.MoveBall.Bands.turnedRead_end`: the verticals at the ends after the turns.
-/

open Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

/-- The height of a band. -/
def bandHeight : Fin 5 → ℝ :=
  ![1 / 2, 1, 2, 3, 7 / 2]

/-- The lower ends of the gaps. -/
def gapLow : Fin 4 → ℝ :=
  ![3 / 5, 13 / 10, 23 / 10, 31 / 10]

/-- The upper ends of the gaps. -/
def gapHigh : Fin 4 → ℝ :=
  ![3 / 4, 17 / 10, 27 / 10, 17 / 5]

/-- The window around a band. -/
def bandWindow (k : Fin 5) (z : ℝ) : ℝ :=
  smoothStep (-(1 / 25)) (-(1 / 50)) (z - bandHeight k) *
    (1 - smoothStep (1 / 50) (1 / 25) (z - bandHeight k))

/-- The window around the bottom, or the top, of the column. -/
def endWindow (top : Bool) (z : ℝ) : ℝ :=
  bif top then smoothStep (177 / 50) (357 / 100) z else 1 - smoothStep (43 / 100) (23 / 50) z

/-- The half width of the heights next to a coupon at which the readings lean affinely. -/
def leanWidth : ℝ :=
  1 / 1000

theorem bandWindow_of_mem {k : Fin 5} {z : ℝ} (h : |z - bandHeight k| ≤ 1 / 50) :
    bandWindow k z = 1 := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 h
  rw [bandWindow, smoothStep_of_ge (by norm_num) h₀, smoothStep_of_le (by norm_num) h₁]
  norm_num

theorem bandWindow_of_far {k : Fin 5} {z : ℝ} (h : 1 / 25 ≤ |z - bandHeight k|) :
    bandWindow k z = 0 := by
  rcases le_abs'.1 h with h | h
  · rw [bandWindow, smoothStep_of_le (by norm_num) h, zero_mul]
  · rw [bandWindow, smoothStep_of_ge (a := 1 / 50) (by norm_num) h, sub_self, mul_zero]

theorem endWindow_bottom {z : ℝ} :
    (z ≤ 43 / 100 → endWindow false z = 1) ∧ (23 / 50 ≤ z → endWindow false z = 0) := by
  constructor <;> intro h
  · simp [endWindow, smoothStep_of_le (show (43 / 100 : ℝ) < 23 / 50 by norm_num) h]
  · simp [endWindow, smoothStep_of_ge (show (43 / 100 : ℝ) < 23 / 50 by norm_num) h]

theorem endWindow_top {z : ℝ} :
    (357 / 100 ≤ z → endWindow true z = 1) ∧ (z ≤ 177 / 50 → endWindow true z = 0) := by
  constructor <;> intro h
  · simp [endWindow, smoothStep_of_ge (show (177 / 50 : ℝ) < 357 / 100 by norm_num) h]
  · simp [endWindow, smoothStep_of_le (show (177 / 50 : ℝ) < 357 / 100 by norm_num) h]

/-- The interpolation of three values at three places. -/
def interpolate (r v : Fin 3 → ℝ) (l : ℝ) : ℝ :=
  ∑ i, v i * ∏ j ∈ Finset.univ.erase i, ((l - r j) / (r i - r j)) ^ 2

/-- The interpolation of three values at three places, level at each of them. -/
def holdValues (r v : Fin 3 → ℝ) (l : ℝ) : ℝ :=
  interpolate r v l + bend r (fun i => -deriv (interpolate r v) (r i)) l

theorem interpolate_root {r : Fin 3 → ℝ} (hr : Function.Injective r) (v : Fin 3 → ℝ) (k : Fin 3) :
    interpolate r v (r k) = v k := by
  rw [interpolate, Finset.sum_eq_single k (fun i _ hik => ?_) (by simp)]
  · rw [Finset.prod_eq_one fun j hj => by
      rw [div_self (sub_ne_zero.2 (hr.ne (Finset.ne_of_mem_erase hj).symm)), one_pow], mul_one]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩) (by simp),
      mul_zero]

theorem contDiff_interpolate (r v : Fin 3 → ℝ) : ContDiff ℝ ∞ (interpolate r v) := by
  unfold interpolate
  fun_prop

theorem contDiff_holdValues (r v : Fin 3 → ℝ) : ContDiff ℝ ∞ (holdValues r v) :=
  (contDiff_interpolate r v).add (contDiff_bend _ _)

theorem holdValues_root {r : Fin 3 → ℝ} (hr : Function.Injective r) (v : Fin 3 → ℝ) (k : Fin 3) :
    holdValues r v (r k) = v k := by
  rw [holdValues, interpolate_root hr, bend_root, add_zero]

theorem hasDerivAt_holdValues {r : Fin 3 → ℝ} (hr : Function.Injective r) (v : Fin 3 → ℝ)
    (k : Fin 3) : HasDerivAt (holdValues r v) 0 (r k) :=
  (((contDiff_interpolate r v).differentiable (by simp) (r k)).hasDerivAt.add
    (hasDerivAt_bend hr (fun i => -deriv (interpolate r v) (r i)) k)).congr_deriv (add_neg_cancel _)

/-- **The data of a column of five bands.** -/
structure Bands where
  /-- The direction of the place from left to right in a band. -/
  dir : Fin 5 → ℝ × ℝ
  dir_ne : ∀ k : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
    (1 - t) • dir k.castSucc + t • dir k.succ ≠ 0
  /-- The place of the coupon in a band. -/
  centre : Fin 5 → ℝ × ℝ
  /-- How the place from left to right leans with the height next to a coupon. -/
  leanSide : Fin 5 → ℝ
  /-- How the depth leans with the height next to a coupon. -/
  leanDepth : Fin 5 → ℝ
  /-- How the depth leans with the place from left to right next to a coupon. -/
  slant : Fin 5 → ℝ
  /-- The places of the verticals at either end. -/
  spot : Bool → Fin 3 → ℝ × ℝ

namespace Bands

variable (b : Bands)

/-- The direction at a height. -/
def dirAt (z : ℝ) : ℝ × ℝ :=
  b.dir 0 + ∑ k : Fin 4, smoothStep (gapLow k) (gapHigh k) z • (b.dir k.succ - b.dir k.castSucc)

theorem dirAt_of_mem {k : Fin 5} {z : ℝ}
    (h₀ : ∀ i : Fin 4, i.castSucc < k → gapHigh i ≤ z)
    (h₁ : ∀ i : Fin 4, k ≤ i.castSucc → z ≤ gapLow i) : b.dirAt z = b.dir k := by
  have hlt : ∀ i, gapLow i < gapHigh i := fun i => by
    fin_cases i <;> norm_num [gapLow, gapHigh]
  have hs : ∀ i : Fin 4, smoothStep (gapLow i) (gapHigh i) z =
      if i.castSucc < k then 1 else 0 := fun i => by
    split_ifs with h
    exacts [smoothStep_of_ge (hlt i) (h₀ i h), smoothStep_of_le (hlt i) (h₁ i (not_lt.1 h))]
  simp only [dirAt, hs, Fin.sum_univ_four]
  fin_cases k <;> simp

/-- The direction around the height of a band. -/
theorem dirAt_band {k : Fin 5} {z : ℝ} (h : |z - bandHeight k| ≤ 1 / 25) :
    b.dirAt z = b.dir k := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 h
  refine b.dirAt_of_mem (fun i hi => ?_) fun i hi => ?_ <;>
    fin_cases k <;> fin_cases i <;> simp [bandHeight, gapLow, gapHigh] at hi h₀ h₁ ⊢ <;> linarith

theorem exists_dirAt_eq (z : ℝ) : ∃ k : Fin 4, ∃ t ∈ Icc (0 : ℝ) 1,
    b.dirAt z = (1 - t) • b.dir k.castSucc + t • b.dir k.succ := by
  have hm := fun a c : ℝ => (⟨smoothStep_nonneg a c z, smoothStep_le_one a c z⟩ :
    smoothStep a c z ∈ Icc (0 : ℝ) 1)
  have key : ∀ k : Fin 4, (∀ i, i < k → gapHigh i ≤ z) → (∀ i, k < i → z ≤ gapLow i) →
      b.dirAt z = (1 - smoothStep (gapLow k) (gapHigh k) z) • b.dir k.castSucc +
        smoothStep (gapLow k) (gapHigh k) z • b.dir k.succ := by
    intro k h₀ h₁
    have hlt : ∀ i, gapLow i < gapHigh i := fun i => by
      fin_cases i <;> norm_num [gapLow, gapHigh]
    have hs : ∀ i, i ≠ k → smoothStep (gapLow i) (gapHigh i) z = if i < k then 1 else 0 := by
      intro i hi
      split_ifs with h
      exacts [smoothStep_of_ge (hlt i) (h₀ i h),
        smoothStep_of_le (hlt i) (h₁ i ((not_lt.1 h).lt_of_ne hi.symm))]
    simp only [dirAt, Fin.sum_univ_four]
    fin_cases k <;>
      simp [hs 0, hs 1, hs 2, hs 3, show ((2 : Fin 4).castSucc : Fin 5) = 2 from rfl] <;>
      module
  rcases le_or_gt z (gapHigh 0) with h | h
  · exact ⟨0, _, hm _ _, key 0 (fun i hi => absurd hi (not_lt.2 (Fin.zero_le i))) fun i hi => by
      fin_cases i <;> simp [gapLow, gapHigh] at hi h ⊢ <;> linarith⟩
  rcases le_or_gt z (gapHigh 1) with h' | h'
  · exact ⟨1, _, hm _ _, key 1 (fun i hi => by
      fin_cases i <;> simp [gapHigh] at hi h ⊢
      all_goals linarith) fun i hi => by
      fin_cases i <;> simp [gapLow, gapHigh] at hi h' ⊢ <;> linarith⟩
  rcases le_or_gt z (gapHigh 2) with h'' | h''
  · exact ⟨2, _, hm _ _, key 2 (fun i hi => by
      fin_cases i <;> simp [gapHigh] at hi h h' ⊢ <;> linarith) fun i hi => by
      fin_cases i <;> simp [gapLow, gapHigh] at hi h'' ⊢
      all_goals linarith⟩
  · exact ⟨3, _, hm _ _, key 3 (fun i hi => by
      fin_cases i <;> simp [gapHigh] at hi h h' h'' ⊢ <;> linarith) fun i hi => by
      fin_cases i <;> simp at hi⟩

/-- The square of the length of the direction at a height. -/
def dirSq (z : ℝ) : ℝ :=
  (b.dirAt z).1 ^ 2 + (b.dirAt z).2 ^ 2

theorem dirSq_pos (z : ℝ) : 0 < b.dirSq z := by
  obtain ⟨k, t, ht, e⟩ := b.exists_dirAt_eq z
  have hne : b.dirAt z ≠ 0 := e ▸ b.dir_ne k t ht
  rw [dirSq]
  rcases not_and_or.1 fun h : (b.dirAt z).1 = 0 ∧ (b.dirAt z).2 = 0 => hne (Prod.ext h.1 h.2)
    with h | h <;> positivity

/-- The pairing of a vector with the direction at a height. -/
def along (z : ℝ) (v : ℝ × ℝ) : ℝ :=
  (b.dirAt z).1 * v.1 + (b.dirAt z).2 * v.2

/-- The pairing of a vector with the direction at a right angle. -/
def aside (z : ℝ) (v : ℝ × ℝ) : ℝ :=
  (b.dirAt z).2 * v.1 - (b.dirAt z).1 * v.2

/-- The place from left to right of a plane point at a height, the leanings left out. -/
def port (z : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / 2 + b.along z (p - (4 / 5, 0)) / 32

/-- The leaning of the place from left to right at a height. -/
def sway (z : ℝ) : ℝ :=
  ∑ k, bandWindow k z * b.leanSide k * Real.smoothSaturation leanWidth (z - bandHeight k)

/-- The depth added at a place from left to right and a height. -/
def depthAt (q : ℝ × ℝ) : ℝ :=
  1 / 2 + ∑ k, bandWindow k q.2 *
      (-(b.aside (bandHeight k) (b.centre k - (4 / 5, 0)) / 256) -
        b.slant k * (q.1 - b.port (bandHeight k) (b.centre k)) -
        b.leanDepth k * Real.smoothSaturation leanWidth (q.2 - bandHeight k)) +
    ∑ top : Bool, endWindow top q.2 *
      holdValues (fun i => b.port (bif top then 4 else 0) (b.spot top i))
        (fun i => -(b.aside (bif top then 4 else 0) (b.spot top i - (4 / 5, 0)) / 256)) q.1

theorem contDiff_dirAt : ContDiff ℝ ∞ b.dirAt :=
  contDiff_const.add (ContDiff.sum fun _ _ =>
    (contDiff_smoothStep _ _).smul contDiff_const)

theorem contDiff_bandWindow (k : Fin 5) : ContDiff ℝ ∞ (bandWindow k) :=
  ((contDiff_smoothStep _ _).comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub ((contDiff_smoothStep _ _).comp (contDiff_id.sub contDiff_const)))

theorem contDiff_endWindow (top : Bool) : ContDiff ℝ ∞ (endWindow top) := by
  have h₁ := contDiff_smoothStep (177 / 50) (357 / 100)
  have h₂ := contDiff_smoothStep (43 / 100) (23 / 50)
  cases top
  · exact contDiff_const.sub h₂
  · exact h₁

theorem contDiff_sway : ContDiff ℝ ∞ b.sway :=
  ContDiff.sum fun k _ => ((contDiff_bandWindow k).mul contDiff_const).mul
    ((Real.smoothSaturation.contDiff _).comp (contDiff_id.sub contDiff_const))

theorem contDiff_depthAt : ContDiff ℝ ∞ b.depthAt := by
  have hw : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => bandWindow k q.2 := fun k =>
    (contDiff_bandWindow k).comp contDiff_snd
  have he : ∀ top, ContDiff ℝ ∞ fun q : ℝ × ℝ => endWindow top q.2 := fun top =>
    (contDiff_endWindow top).comp contDiff_snd
  have hs : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      Real.smoothSaturation leanWidth (q.2 - bandHeight k) := fun k =>
    (Real.smoothSaturation.contDiff _).comp (contDiff_snd.sub contDiff_const)
  have hb : ∀ r v, ContDiff ℝ ∞ fun q : ℝ × ℝ => holdValues r v q.1 := fun r v =>
    (contDiff_holdValues r v).comp contDiff_fst
  unfold depthAt
  fun_prop

/-- **The column of the bands.** -/
def shape : ColumnShape where
  front z := ((b.dirAt z).2 / 256, -(b.dirAt z).1 / 256)
  across z := ((b.dirAt z).1 / 32, (b.dirAt z).2 / 32)
  shift z := (4 / 5 + (b.sway z - 16) / b.dirSq z * (b.dirAt z).1,
    (b.sway z - 16) / b.dirSq z * (b.dirAt z).2)
  depth := b.depthAt
  level := columnLevel
  contDiff_front := (b.contDiff_dirAt.snd.div_const _).prodMk
    (b.contDiff_dirAt.fst.neg.div_const _)
  contDiff_across := (b.contDiff_dirAt.fst.div_const _).prodMk
    (b.contDiff_dirAt.snd.div_const _)
  contDiff_shift := by
    have hq : ContDiff ℝ ∞ b.dirSq :=
      (b.contDiff_dirAt.fst.pow 2).add (b.contDiff_dirAt.snd.pow 2)
    have hc : ContDiff ℝ ∞ fun z => (b.sway z - 16) / b.dirSq z :=
      (b.contDiff_sway.sub contDiff_const).div hq fun z => (b.dirSq_pos z).ne'
    exact (contDiff_const.add (hc.mul b.contDiff_dirAt.fst)).prodMk
      (hc.mul b.contDiff_dirAt.snd)
  contDiff_depth := b.contDiff_depthAt
  contDiff_level := contDiff_columnLevel
  det_pos z := by
    have := b.dirSq_pos z
    simp only [dirSq] at this
    dsimp only
    linear_combination this / 8192
  deriv_level_pos := deriv_columnLevel_pos
  level_surjective := columnLevel_surjective

/-- The place from left to right in the column. -/
theorem sidePlace_shape (x : ℝ × ℝ × ℝ) :
    b.shape.sidePlace x = b.port x.2.2 (x.1, x.2.1) - b.sway x.2.2 / 32 := by
  have := (b.dirSq_pos x.2.2).ne'
  simp only [ColumnShape.sidePlace, shape, port, along, Prod.fst_sub, Prod.snd_sub, sub_zero]
  field_simp
  simp only [dirSq]
  ring

/-- **The reading.** -/
theorem read_shape (x : ℝ × ℝ × ℝ) : b.shape.read x =
    (b.aside x.2.2 ((x.1, x.2.1) - (4 / 5, 0)) / 256 + b.depthAt (b.shape.sidePlace x, x.2.2),
      b.shape.sidePlace x, columnLevel x.2.2) := by
  refine Prod.ext ?_ rfl
  simp only [ColumnShape.read, shape, aside, Prod.fst_sub, Prod.snd_sub, sub_zero]
  ring

theorem sum_bandWindow {k : Fin 5} {z : ℝ} (h : |z - bandHeight k| ≤ 1 / 50) (f : Fin 5 → ℝ) :
    ∑ i, bandWindow i z * f i = f k := by
  rw [Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), bandWindow_of_mem h, one_mul]
  rw [bandWindow_of_far, zero_mul]
  obtain ⟨h₀, h₁⟩ := abs_le.1 h
  rw [le_abs']
  fin_cases k <;> fin_cases i <;> simp [bandHeight] at hi h₀ h₁ ⊢ <;>
    first
      | (left; linarith)
      | (right; linarith)

/-- **The reading next to a coupon** is affine. -/
theorem read_band {k : Fin 5} {x : ℝ × ℝ × ℝ} (h : |x.2.2 - bandHeight k| ≤ leanWidth) :
    b.shape.read x =
      (1 / 2 + b.aside (bandHeight k) ((x.1, x.2.1) - b.centre k) / 256 -
          b.slant k * (b.along (bandHeight k) ((x.1, x.2.1) - b.centre k) -
            b.leanSide k * (x.2.2 - bandHeight k)) / 32 -
          b.leanDepth k * (x.2.2 - bandHeight k),
        b.port (bandHeight k) (x.1, x.2.1) - b.leanSide k * (x.2.2 - bandHeight k) / 32,
        2 / 7 * (x.2.2 - 1 / 4)) := by
  have hδ : (0 : ℝ) < leanWidth := by norm_num [leanWidth]
  have hw : |x.2.2 - bandHeight k| ≤ 1 / 50 := h.trans (by norm_num [leanWidth])
  have hd : b.dirAt x.2.2 = b.dir k := b.dirAt_band (hw.trans (by norm_num))
  have hd' : b.dirAt (bandHeight k) = b.dir k := b.dirAt_band (by simp)
  obtain ⟨h₀, h₁⟩ := abs_le.1 hw
  have hb : 12 / 25 ≤ x.2.2 ∧ x.2.2 ≤ 88 / 25 := by
    constructor <;> fin_cases k <;> simp [bandHeight] at h₀ h₁ <;> linarith
  have hsway : b.sway x.2.2 = b.leanSide k * (x.2.2 - bandHeight k) := by
    simp only [sway, mul_assoc]
    rw [sum_bandWindow hw, Real.smoothSaturation.of_abs_le hδ h]
  have hY : b.shape.sidePlace x = b.port (bandHeight k) (x.1, x.2.1) -
      b.leanSide k * (x.2.2 - bandHeight k) / 32 := by
    rw [sidePlace_shape, hsway]
    simp only [port, along, hd, hd']
  rw [read_shape, hY, columnLevel_of_mem ⟨by linarith [hb.1], by linarith [hb.2]⟩]
  refine Prod.ext ?_ rfl
  simp only [depthAt, Fintype.sum_bool, endWindow_bottom.2 (by linarith [hb.1] : 23 / 50 ≤ x.2.2),
    endWindow_top.2 (by linarith [hb.2] : x.2.2 ≤ 177 / 50)]
  rw [sum_bandWindow hw, Real.smoothSaturation.of_abs_le hδ h]
  simp only [aside, port, along, hd, hd', Prod.fst_sub, Prod.snd_sub, sub_zero]
  ring

/-- The height of an end of the column. -/
def endHeight (top : Bool) : ℝ :=
  bif top then 4 else 0

/-- The places from left to right of the verticals at an end. -/
def endPort (top : Bool) (i : Fin 3) : ℝ :=
  b.port (endHeight top) (b.spot top i)

/-- Towards an end the direction is constant and the depth depends on the place only. -/
theorem end_eq (top : Bool) {z : ℝ} (hz : bif top then 357 / 100 ≤ z else z ≤ 43 / 100) :
    b.dirAt z = b.dirAt (endHeight top) ∧ b.sway z = 0 ∧ ∀ l, b.depthAt (l, z) = 1 / 2 +
      holdValues (b.endPort top)
        (fun i => -(b.aside (endHeight top) (b.spot top i - (4 / 5, 0)) / 256)) l := by
  have hwin : ∀ k, bandWindow k z = 0 := fun k => bandWindow_of_far <| by
    rw [le_abs']
    cases top <;> fin_cases k <;> simp [bandHeight] at hz ⊢ <;>
      first
        | (left; linarith)
        | (right; linarith)
  refine ⟨?_, by simp [sway, hwin], fun l => ?_⟩
  · cases top
    · rw [b.dirAt_of_mem (k := 0) (z := z) (by simp) fun i _ => by
          fin_cases i <;> simp [gapLow] at hz ⊢ <;> linarith,
        b.dirAt_of_mem (k := 0) (z := endHeight false) (by simp) fun i _ => by
          fin_cases i <;> norm_num [gapLow, endHeight]]
    · rw [b.dirAt_of_mem (k := 4) (z := z) (fun i _ => by
          fin_cases i <;> simp [gapHigh] at hz ⊢ <;> linarith) (fun i hi => by
          fin_cases i <;> simp at hi),
        b.dirAt_of_mem (k := 4) (z := endHeight true) (fun i _ => by
          fin_cases i <;> norm_num [gapHigh, endHeight]) (fun i hi => by
          fin_cases i <;> simp at hi)]
  · have hw₁ : endWindow top z = 1 := by
      cases top
      exacts [endWindow_bottom.1 hz, endWindow_top.1 hz]
    have hw₀ : endWindow (!top) z = 0 := by
      cases top
      exacts [endWindow_top.2 (by simp at hz; linarith),
        endWindow_bottom.2 (by simp at hz; linarith)]
    simp only [depthAt, hwin, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_eq_single top (fun t ht => by
      rw [show t = !top by cases t <;> cases top <;> simp at ht ⊢, hw₀, zero_mul]), hw₁, one_mul]
    rfl

theorem sidePlace_end {top : Bool} {z : ℝ} (hz : bif top then 357 / 100 ≤ z else z ≤ 43 / 100)
    (i : Fin 3) :
    b.shape.sidePlace ((b.spot top i).1, (b.spot top i).2, z) = b.endPort top i := by
  obtain ⟨hd, hs, -⟩ := b.end_eq top hz
  rw [sidePlace_shape]
  simp [endPort, port, along, hd, hs]

/-- **The three verticals at an end are in the plane of the centres**, at their ports. -/
theorem read_end {top : Bool} (hr : Function.Injective (b.endPort top)) (i : Fin 3) {z : ℝ}
    (hz : bif top then 357 / 100 ≤ z else z ≤ 43 / 100) :
    b.shape.read ((b.spot top i).1, (b.spot top i).2, z) =
      (1 / 2, b.endPort top i, columnLevel z) := by
  obtain ⟨hd, -, hdep⟩ := b.end_eq top hz
  rw [read_shape, b.sidePlace_end hz i]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [hdep, holdValues_root hr]
  simp only [aside, hd, Prod.fst_sub, Prod.snd_sub, sub_zero]
  ring

/-- **At those verticals the depth is level**: horizontal vectors are read by the two forms. -/
theorem fderiv_read_end {top : Bool} (hr : Function.Injective (b.endPort top)) (i : Fin 3) {z : ℝ}
    (hz : bif top then 357 / 100 ≤ z else z ≤ 43 / 100) (v : ℝ × ℝ) :
    fderiv ℝ b.shape.read ((b.spot top i).1, (b.spot top i).2, z) (v.1, v.2, 0) =
      (b.aside (endHeight top) v / 256, b.along (endHeight top) v / 32, 0) := by
  obtain ⟨hd, -, hdep⟩ := b.end_eq top hz
  have hpath : HasDerivAt (fun l => b.depthAt (l, z))
      (fderiv ℝ b.depthAt (b.endPort top i, z) (1, 0)) (b.endPort top i) :=
    (b.contDiff_depthAt.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' (b.endPort top i)).prodMk (hasDerivAt_const _ z))
  have hflat : HasDerivAt (fun l => b.depthAt (l, z)) 0 (b.endPort top i) :=
    (((hasDerivAt_holdValues hr _ i).const_add (1 / 2 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hdep)
  rw [ColumnShape.fderiv_read_horizontal, b.sidePlace_end hz i]
  simp only [shape, hpath.unique hflat]
  simp only [aside, along, hd]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring

/-- The pairing is at most the product of the lengths. -/
theorem abs_along_le {z : ℝ} {v : ℝ × ℝ} {M N : ℝ} (hd : b.dirSq z ≤ M ^ 2)
    (hv : v.1 ^ 2 + v.2 ^ 2 ≤ N ^ 2) (hMN : 0 ≤ M * N) :
    |b.along z v| ≤ M * N ∧ |b.aside z v| ≤ M * N := by
  have h : b.dirSq z * (v.1 ^ 2 + v.2 ^ 2) ≤ M ^ 2 * N ^ 2 :=
    mul_le_mul hd hv (by positivity) (sq_nonneg _)
  simp only [dirSq] at h
  constructor <;> refine abs_le_of_sq_le_sq ?_ hMN <;> simp only [along, aside] <;>
    nlinarith [sq_nonneg ((b.dirAt z).1 * v.2 - (b.dirAt z).2 * v.1),
      sq_nonneg ((b.dirAt z).1 * v.1 + (b.dirAt z).2 * v.2)]

/-- The length of the direction is at most the greatest of the five. -/
theorem dirSq_le {M : ℝ} (h : ∀ k, (b.dir k).1 ^ 2 + (b.dir k).2 ^ 2 ≤ M) (z : ℝ) :
    b.dirSq z ≤ M := by
  obtain ⟨k, t, ⟨h₀, h₁⟩, e⟩ := b.exists_dirAt_eq z
  simp only [dirSq, e, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [h k.castSucc, h k.succ, sq_nonneg ((b.dir k.castSucc).1 - (b.dir k.succ).1),
    sq_nonneg ((b.dir k.castSucc).2 - (b.dir k.succ).2), mul_nonneg h₀ (sub_nonneg.2 h₁)]

theorem bandWindow_mem (k : Fin 5) (z : ℝ) : bandWindow k z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _)),
    mul_le_one₀ (smoothStep_le_one _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
      (sub_le_self _ (smoothStep_nonneg _ _ _))⟩

/-- At most one window is open at a height. -/
theorem abs_sum_bandWindow_le {z : ℝ} {f : Fin 5 → ℝ} {M : ℝ} (h : ∀ k, |f k| ≤ M) :
    |∑ k, bandWindow k z * f k| ≤ M := by
  by_cases hk : ∃ k, |z - bandHeight k| < 1 / 25
  · obtain ⟨k, hk⟩ := hk
    rw [Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), abs_mul,
      abs_of_nonneg (bandWindow_mem k z).1]
    · exact (mul_le_of_le_one_left (abs_nonneg _) (bandWindow_mem k z).2).trans (h k)
    · rw [bandWindow_of_far, zero_mul]
      obtain ⟨h₀, h₁⟩ := abs_lt.1 hk
      rw [le_abs']
      fin_cases k <;> fin_cases i <;> simp [bandHeight] at hi h₀ h₁ ⊢ <;>
        first
          | (left; linarith)
          | (right; linarith)
  · simp only [not_exists, not_lt] at hk
    simp only [bandWindow_of_far (hk _), zero_mul, Finset.sum_const_zero, abs_zero]
    exact (abs_nonneg _).trans (h 0)

/-- **Over the fixed disc, between the ends, the reading lies in the open cube** if the numbers
of the column are moderate. -/
theorem read_mem_openCube {x : ℝ × ℝ × ℝ} (hx : x ∈ core)
    (hz : x.2.2 ∈ Icc (23 / 50 : ℝ) (177 / 50)) (hdir : ∀ k, (b.dir k).1 ^ 2 + (b.dir k).2 ^ 2 ≤ 29)
    (hcentre : ∀ k, ((b.centre k).1 - 4 / 5) ^ 2 + (b.centre k).2 ^ 2 ≤ 6)
    (hside : ∀ k, |b.leanSide k| ≤ 500) (hslant : ∀ k, |b.slant k| ≤ 3 / 10)
    (hdepth : ∀ k, |b.leanDepth k| ≤ 20) : b.shape.read x ∈ openCube := by
  have hδ : (0 : ℝ) < leanWidth := by norm_num [leanWidth]
  have hM : ∀ z, b.dirSq z ≤ (27 / 5) ^ 2 := fun z =>
    (b.dirSq_le hdir z).trans (by norm_num)
  have hp : (x.1 - 4 / 5) ^ 2 + x.2.1 ^ 2 ≤ (49 / 20) ^ 2 := le_trans hx.le (by norm_num)
  have ha := b.abs_along_le (hM x.2.2) (v := (x.1, x.2.1) - (4 / 5, 0)) (N := 49 / 20)
    (by simpa using hp) (by norm_num)
  have hs : |b.sway x.2.2| ≤ 500 * (2 * leanWidth) := by
    simp only [sway, mul_assoc]
    refine abs_sum_bandWindow_le fun k => ?_
    rw [abs_mul]
    exact mul_le_mul (hside k) (Real.smoothSaturation.abs_le hδ _) (abs_nonneg _) (by norm_num)
  obtain ⟨s₀, s₁⟩ := abs_le.1 hs
  obtain ⟨a₀, a₁⟩ := abs_le.1 ha.1
  obtain ⟨c₀, c₁⟩ := abs_le.1 ha.2
  simp only [leanWidth] at s₀ s₁
  have hY : b.shape.sidePlace x ∈ Ioo (1 / 25 : ℝ) (24 / 25) := by
    rw [sidePlace_shape, port]
    constructor <;> linarith
  have hend : ∀ top, endWindow top x.2.2 = 0 := fun top => by
    cases top
    exacts [endWindow_bottom.2 hz.1, endWindow_top.2 hz.2]
  have hterm : |∑ k, bandWindow k x.2.2 *
      (-(b.aside (bandHeight k) (b.centre k - (4 / 5, 0)) / 256) -
        b.slant k * (b.shape.sidePlace x - b.port (bandHeight k) (b.centre k)) -
        b.leanDepth k * Real.smoothSaturation leanWidth (x.2.2 - bandHeight k))| ≤ 2 / 5 := by
    refine abs_sum_bandWindow_le fun k => ?_
    have hc := b.abs_along_le (hM (bandHeight k)) (v := b.centre k - (4 / 5, 0)) (N := 49 / 20)
      (by simpa using (hcentre k).trans (by norm_num)) (by norm_num)
    obtain ⟨e₀, e₁⟩ := abs_le.1 hc.1
    have hq : |b.shape.sidePlace x - b.port (bandHeight k) (b.centre k)| ≤ 9 / 10 := by
      rw [abs_le, port]
      constructor <;> linarith [hY.1, hY.2]
    have h₁ : |b.slant k * (b.shape.sidePlace x - b.port (bandHeight k) (b.centre k))| ≤
        3 / 10 * (9 / 10) := by
      rw [abs_mul]
      exact mul_le_mul (hslant k) hq (abs_nonneg _) (by norm_num)
    have h₂ : |b.leanDepth k * Real.smoothSaturation leanWidth (x.2.2 - bandHeight k)| ≤
        20 * (2 * leanWidth) := by
      rw [abs_mul]
      exact mul_le_mul (hdepth k) (Real.smoothSaturation.abs_le hδ _) (abs_nonneg _) (by norm_num)
    rw [show 20 * (2 * leanWidth) = (1 : ℝ) / 25 by norm_num [leanWidth]] at h₂
    obtain ⟨f₀, f₁⟩ := abs_le.1 hc.2
    obtain ⟨p₀, p₁⟩ := abs_le.1 h₁
    obtain ⟨q₀, q₁⟩ := abs_le.1 h₂
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨t₀, t₁⟩ := abs_le.1 hterm
  rw [read_shape]
  refine ⟨⟨⟨?_, ?_⟩, ⟨by linarith [hY.1], by linarith [hY.2]⟩⟩, ?_⟩
  · simp only [depthAt, hend, zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  · simp only [depthAt, hend, zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  · rw [columnLevel_of_mem ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    constructor <;> linarith [hz.1, hz.2]

/-- **Over a spot of an end the reading stays in the plane of the centres or near it**: from
the end up to the nearest band the place is the port and the depth is between `1 / 2` and the
level without leanings. -/
theorem read_spot {top : Bool} (hr : Function.Injective (b.endPort top)) (i : Fin 3) {z : ℝ}
    (hz : bif top then 177 / 50 ≤ z else z ≤ 23 / 50) :
    (b.shape.read ((b.spot top i).1, (b.spot top i).2, z)).2.1 = b.endPort top i ∧
      ∃ s ∈ Icc (0 : ℝ) 1, (b.shape.read ((b.spot top i).1, (b.spot top i).2, z)).1 =
        1 / 2 + s * b.aside (endHeight top) (b.spot top i - (4 / 5, 0)) / 256 := by
  have hwin : ∀ k, bandWindow k z = 0 := fun k => bandWindow_of_far <| by
    rw [le_abs']
    cases top <;> fin_cases k <;> simp [bandHeight] at hz ⊢ <;>
      first
        | (left; linarith)
        | (right; linarith)
  have hd : b.dirAt z = b.dirAt (endHeight top) := by
    cases top
    · rw [b.dirAt_of_mem (k := 0) (z := z) (by simp) fun i _ => by
          fin_cases i <;> simp [gapLow] at hz ⊢ <;> linarith,
        b.dirAt_of_mem (k := 0) (z := endHeight false) (by simp) fun i _ => by
          fin_cases i <;> norm_num [gapLow, endHeight]]
    · rw [b.dirAt_of_mem (k := 4) (z := z) (fun i _ => by
          fin_cases i <;> simp [gapHigh] at hz ⊢ <;> linarith) (fun i hi => by
          fin_cases i <;> simp at hi),
        b.dirAt_of_mem (k := 4) (z := endHeight true) (fun i _ => by
          fin_cases i <;> norm_num [gapHigh, endHeight]) (fun i hi => by
          fin_cases i <;> simp at hi)]
  have hY : b.shape.sidePlace ((b.spot top i).1, (b.spot top i).2, z) = b.endPort top i := by
    rw [sidePlace_shape]
    simp [endPort, port, along, hd, sway, hwin]
  have hw : endWindow top z ∈ Icc (0 : ℝ) 1 := by
    cases top
    exacts [⟨sub_nonneg.2 (smoothStep_le_one _ _ _), sub_le_self _ (smoothStep_nonneg _ _ _)⟩,
      ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩]
  have hw₀ : endWindow (!top) z = 0 := by
    cases top
    exacts [endWindow_top.2 (by simp at hz; linarith),
      endWindow_bottom.2 (by simp at hz; linarith)]
  refine ⟨by rw [read_shape, hY], 1 - endWindow top z, ⟨sub_nonneg.2 hw.2, sub_le_self _ hw.1⟩, ?_⟩
  rw [read_shape, hY]
  simp only [depthAt, hwin, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_eq_single top (fun t ht => by
    rw [show t = !top by cases t <;> cases top <;> simp at ht ⊢, hw₀, zero_mul])]
  change b.aside z _ / 256 + (1 / 2 + _ * holdValues (b.endPort top) _ (b.endPort top i)) = _
  rw [holdValues_root hr]
  simp only [aside, hd, endHeight, Prod.fst_sub, Prod.snd_sub, sub_zero]
  ring

/-- **Between the ends the turns do nothing.** -/
theorem turnedRead_middle (E : EndTurns) {x : ℝ × ℝ × ℝ}
    (hz : x.2.2 ∈ Icc (17 / 40 : ℝ) (143 / 40)) :
    b.shape.turnedRead E x = b.shape.read x := by
  refine E.shear_of_mem ?_
  rw [read_shape, columnLevel_of_mem ⟨by linarith [hz.1], by linarith [hz.2]⟩]
  constructor <;> linarith [hz.1, hz.2]

/-- Strictly between the ends the turned reading is the reading near each point. -/
theorem turnedRead_eventuallyEq (E : EndTurns) {x : ℝ × ℝ × ℝ}
    (hz : x.2.2 ∈ Ioo (17 / 40 : ℝ) (143 / 40)) :
    b.shape.turnedRead E =ᶠ[𝓝 x] b.shape.read := by
  filter_upwards [((continuous_snd.comp continuous_snd).continuousAt (x := x)).preimage_mem_nhds
    (isOpen_Ioo.mem_nhds hz)] with y hy
  exact b.turnedRead_middle E (Ioo_subset_Icc_self hy)

/-- **The verticals at an end after the turns**: they stay at their ports in the plane of the
centres, and a horizontal vector is turned by the amount of its port, weighted by the height. -/
theorem turnedRead_end (E : EndTurns) {top : Bool} (hr : Function.Injective (b.endPort top))
    (hE : ∀ i, E.root top i = 1 / 2 + E.ratio top * b.endPort top i) (hρ : E.ratio top ≠ 0)
    (i : Fin 3) {z : ℝ} (hz : bif top then 357 / 100 ≤ z else z ≤ 43 / 100) :
    b.shape.turnedRead E ((b.spot top i).1, (b.spot top i).2, z) =
        (1 / 2, b.endPort top i, columnLevel z) ∧
      ∀ v : ℝ × ℝ,
        fderiv ℝ (b.shape.turnedRead E) ((b.spot top i).1, (b.spot top i).2, z) (v.1, v.2, 0) =
          (b.aside (endHeight top) v / 256 - E.ratio top *
              ((bif top then EndTurns.highWeight (columnLevel z)
                else EndTurns.lowWeight (columnLevel z)) * E.slope top i *
                (b.aside (endHeight top) v / 256 +
                  E.ratio top * (b.along (endHeight top) v / 32))),
            b.along (endHeight top) v / 32 +
              (bif top then EndTurns.highWeight (columnLevel z)
                else EndTurns.lowWeight (columnLevel z)) * E.slope top i *
                (b.aside (endHeight top) v / 256 +
                  E.ratio top * (b.along (endHeight top) v / 32)), 0) := by
  have hinj : Function.Injective (E.root top) := fun i j h =>
    hr (mul_left_cancel₀ hρ (by simpa [hE] using h))
  have hread := b.read_end hr i hz
  have hrd := b.shape.contDiff_read.differentiable (by simp)
    ((b.spot top i).1, (b.spot top i).2, z)
  have hcomp : ∀ v : ℝ × ℝ,
      fderiv ℝ (b.shape.turnedRead E) ((b.spot top i).1, (b.spot top i).2, z) (v.1, v.2, 0) =
        fderiv ℝ E.shear (1 / 2, b.endPort top i, columnLevel z)
          (b.aside (endHeight top) v / 256, b.along (endHeight top) v / 32, 0) := fun v => by
    rw [show fderiv ℝ (b.shape.turnedRead E) _ = _ from
      fderiv_comp _ (E.contDiff_shear.differentiable (by simp) _) hrd]
    rw [ContinuousLinearMap.comp_apply, b.fderiv_read_end hr i hz v, hread]
  have hk : (1 / 2 : ℝ) + E.ratio top * b.endPort top i = E.root top i := (hE i).symm
  have hmono := b.shape.strictMono_level.monotone
  cases top
  · have hh : columnLevel z ≤ 1 / 3 :=
      (hmono hz).trans (by
        show columnLevel (43 / 100) ≤ _
        rw [columnLevel_of_mem ⟨by norm_num, by norm_num⟩]; norm_num)
    obtain ⟨h₁, h₂⟩ := E.shear_bottom hinj (x := (1 / 2, b.endPort false i, columnLevel z)) hh hk
    exact ⟨(congrArg E.shear hread).trans h₁, fun v => by rw [hcomp, h₂]; rfl⟩
  · have hh : 2 / 3 ≤ columnLevel z := le_trans (by
        show (2 / 3 : ℝ) ≤ columnLevel (357 / 100)
        rw [columnLevel_of_mem ⟨by norm_num, by norm_num⟩]; norm_num) (hmono hz)
    obtain ⟨h₁, h₂⟩ := E.shear_top hinj (x := (1 / 2, b.endPort true i, columnLevel z)) hh hk
    exact ⟨(congrArg E.shear hread).trans h₁, fun v => by rw [hcomp, h₂]; rfl⟩

end Bands

end DefectTQFT.MoveBall

end
