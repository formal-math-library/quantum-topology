/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedFraming
import Mathlib.Data.Sign.Basic

/-!
# The angle of a carried framing along a staged leg

With a large ratio a framing carried along a staged line is, between two stages, the image of the
framing under the linear shears so far.  In the zone of a stage it is never horizontal when the two
states are on one side, and else it is horizontal only on the side given by the alignment of the
framing with the leg.  So either it is never turned to the back, or it is only in the zone of one
stage.  A later change of the screen, with a positive rate in depth, keeps these rules.

## Main definitions

* `RibbonGraphB.ScreenShear.carriedCoord`, `stateCoord`: the place across, along a line and at a
  state.
* `RibbonGraphB.ScreenShear.alignment`: the depth of the framing less that of the velocity.
* `RibbonGraphB.ScreenShear.stageZone`: the depths of the zone of a stage.

## Main results

* `RibbonGraphB.ScreenShear.eventually_carriedCoord`: the coordinate zone by zone.
* `RibbonGraphB.ScreenShear.eventually_carriedCoord_front`: no turn to the back.
* `RibbonGraphB.ScreenShear.eventually_carriedCoord_passage`: the back in one zone alone.
* `DefectTQFT.FRS.sign_depthCoord_screenMap`: changes of the screen.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace DefectTQFT.FRS

/-- **A change of the screen with a positive rate in depth keeps the rules**: the side, and where
it is horizontal the sign of the real part. -/
theorem sign_depthCoord_screenMap {k : ℝ} (hk : 0 < k) (α : ℝ × ℝ) {p q : ℝ × ℝ}
    (hdet : 0 < p.1 * q.2 - p.2 * q.1) (T ν : ℝ × ℝ × ℝ) :
    let T' := (k * (screenMap α p q T).1, (screenMap α p q T).2)
    let ν' := (k * (screenMap α p q ν).1, (screenMap α p q ν).2)
    SignType.sign (depthCoord T' ν').im = SignType.sign (depthCoord T ν).im ∧
      ((depthCoord T ν).im = 0 →
        SignType.sign (depthCoord T' ν').re = SignType.sign (depthCoord T ν).re) := by
  intro T' ν'
  have eim : (depthCoord T' ν').im = (depthCoord (screenMap α p q T) (screenMap α p q ν)).im := by
    simp only [im_depthCoord, T', ν']
  have ere : (depthCoord T' ν').re =
      k * (depthCoord (screenMap α p q T) (screenMap α p q ν)).re := by
    simp only [re_depthCoord, T', ν']
    ring
  refine ⟨?_, fun him => ?_⟩
  · rw [eim, im_depthCoord_screenMap, sign_mul, sign_pos hdet, one_mul]
  rw [ere, sign_mul, sign_pos hk, one_mul]
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg T.2.1) (sq_nonneg T.2.2)) with h | hT
  · obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
    simp [re_depthCoord, screenMap, sq_eq_zero_iff.1 h₁, sq_eq_zero_iff.1 h₂]
  have hfwd := re_depthCoord_screenMap_pos_iff α hdet.ne' hT him
  have hneg : ∀ w, screenMap α p q (-w) = -screenMap α p q w := fun w => by
    simp [screenMap, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have hco : ∀ A B : ℝ × ℝ × ℝ, depthCoord A (-B) = -depthCoord A B := fun A B => by
    refine Complex.ext ?_ ?_ <;> simp [re_depthCoord, im_depthCoord] <;> ring
  have hbwd := re_depthCoord_screenMap_pos_iff α hdet.ne' hT (ν := -ν) (by simp [hco, him])
  simp only [hneg, hco, Complex.neg_re, Left.neg_pos_iff] at hbwd
  rcases lt_trichotomy (depthCoord T ν).re 0 with h | h | h
  · rw [sign_neg h, sign_neg (hbwd.2 h)]
  · rw [h, sign_zero, sign_eq_zero_iff]
    exact le_antisymm (not_lt.1 (hfwd.not.2 h.le.not_gt)) (not_lt.1 (hbwd.not.2 h.ge.not_gt))
  · rw [sign_pos h, sign_pos (hfwd.2 h)]

end DefectTQFT.FRS

namespace RibbonGraphB.ScreenShear

open DefectTQFT.FRS (depthCoord im_depthCoord re_depthCoord)

variable (g : ℕ → ℝ × ℝ) (P ξ : ℝ) (v f : ℝ × ℝ × ℝ)

/-- The place across of a framing carried along a staged line. -/
def carriedCoord (s : ℝ) : ℂ :=
  depthCoord (fderiv ℝ (staged g P ξ 1) (s • v) v) (fderiv ℝ (staged g P ξ 1) (s • v) f)

/-- The place across after the first linear shears. -/
def stateCoord (k : ℕ) : ℂ :=
  depthCoord (state g v k) (state g f k)

/-- The depth of the framing less the multiple of that of the velocity that takes away the kept
coordinate. -/
def alignment (i : ℕ) : ℝ :=
  f.1 - kept i (state g f i) / kept i (state g v i) * v.1

/-- The depths of the zone of a stage; that of the first has no upper end. -/
def stageZone (i : ℕ) : Set ℝ :=
  {d | P * (stage g P ξ (i + 1)).reach ≤ |d| ∧ (i = 0 ∨ |d| ≤ P * (stage g P ξ i).reach)}

variable {g P ξ v f} {i : ℕ} {s : ℝ}

/-- The zones and the core cover all depths. -/
theorem exists_mem_stageZone (d : ℝ) :
    |d| ≤ P * (stage g P ξ 4).reach ∨ ∃ i < 4, d ∈ stageZone g P ξ i := by
  rcases le_or_gt |d| (P * (stage g P ξ 4).reach) with h₄ | h₄
  · exact Or.inl h₄
  refine Or.inr ?_
  rcases le_or_gt |d| (P * (stage g P ξ 3).reach) with h₃ | h₃
  · exact ⟨3, by omega, h₄.le, Or.inr h₃⟩
  rcases le_or_gt |d| (P * (stage g P ξ 2).reach) with h₂ | h₂
  · exact ⟨2, by omega, h₃.le, Or.inr h₂⟩
  rcases le_or_gt |d| (P * (stage g P ξ 1).reach) with h₁ | h₁
  · exact ⟨1, by omega, h₂.le, Or.inr h₁⟩
  · exact ⟨0, by omega, h₁.le, Or.inl rfl⟩

/-- Where a shear is faded out the carried vector is that before it. -/
theorem fderiv_staged_of_faded (hP : 0 < P) (hξ : 0 < ξ) (hi : i < 4)
    (hx : ∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width)
    (hfar : ∀ j, i ≤ j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1|) :
    fderiv ℝ (staged g P ξ 1) (s • v) f = state g f i := by
  have hr := reach_pos (g := g) hP hξ i
  have hw : 2 * (stage g P ξ i).reach ≤ |v.1 * s| := by
    exact (hfar i le_rfl hi).trans_eq (by rw [mul_comm s])
  have hd : deriv (fade (stage g P ξ i).reach) (v.1 * s) = 0 :=
    IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [fade_eq_zero hr hw]
      exact (fade_mem _ y).1)
  rw [fderiv_staged_zone hP hξ hi hx hg fun j h => hfar j h.le, fading, weight, hd,
    fade_eq_zero hr hw]
  simp only [zero_mul, add_zero]
  rw [← state_fst (g := g) (v := f) i, screenPoint_self]

/-- Where the place across is horizontal in a zone its real part is a positive multiple of the
alignment. -/
theorem re_carriedCoord_zone (hP : 0 < P) (hξ : 0 < ξ) (hi : i < 4)
    (hx : ∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width)
    (hfar : ∀ j, i < j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1|)
    (hk : kept i (state g v i) ≠ 0) (him : (carriedCoord g P ξ v f s).im = 0) :
    ∃ c > 0, (carriedCoord g P ξ v f s).re = c * alignment g v f i := by
  rw [carriedCoord, im_depthCoord_eq i] at him
  have e := kept_mul_re_depthCoord i (fderiv ℝ (staged g P ξ 1) (s • v) v)
    (fderiv ℝ (staged g P ξ 1) (s • v) f)
  rw [(mul_eq_zero.1 him).resolve_left fun h => by simpa [h] using abs_keptSign i, mul_zero,
    add_zero] at e
  set T := fderiv ℝ (staged g P ξ 1) (s • v) v with hT
  have hkT : kept i T = kept i (state g v i) := by
    rw [hT, fderiv_staged_zone hP hξ hi hx hg hfar, kept_screenPoint]
  have hpos : 0 < T.2.1 ^ 2 + T.2.2 ^ 2 := by
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h => hk ?_
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
    rw [sq_eq_zero_iff] at h₁ h₂
    rw [← hkT]
    unfold kept
    cases i % 2 == 1 <;> simpa
  refine ⟨_, hpos, mul_left_cancel₀ hk ?_⟩
  rw [← hkT]
  refine e.trans ?_
  simp only [depthCross, hT, fderiv_staged_zone hP hξ hi hx hg hfar, kept_screenPoint,
    screenPoint_fst, alignment]
  field_simp

/-- Between two states on one side the place across is on that side. -/
theorem mul_im_carriedCoord_pos (hP : 0 < P) (hξ : 0 < ξ) (hi : i < 4)
    (hx : ∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width)
    (hfar : ∀ j, i < j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1|)
    (hz : IsZoned (stage g P ξ i).width (stage g P ξ i).reach v.1 (moved i (state g v i))
      (gain g v i))
    (hc : 0 < (stateCoord g v f i).im * (stateCoord g v f (i + 1)).im)
    (hslow : 60 * |depthCross i (state g v i) (state g f i)| <
      P ^ 2 * |(stateCoord g v f i).im|) :
    0 < (stateCoord g v f i).im * (carriedCoord g P ξ v f s).im := by
  simp only [stateCoord, im_depthCoord_eq i] at hc hslow ⊢
  rw [abs_mul, abs_keptSign, one_mul] at hslow
  have hsign : keptSign i * keptSign i = 1 := by rw [← abs_mul_abs_self, abs_keptSign, one_mul]
  rw [mul_mul_mul_comm, hsign, one_mul] at hc
  rw [mul_comm (keptSign i) (screenCross i (state g v i) (state g f i))]
  by_cases hb : gain g v i = 0
  · have hw := weight_mem (stage g P ξ i).width (stage g P ξ i).reach v.1 (gain g v i) s
    rw [carriedCoord, im_depthCoord_zone hP hξ hi hx hg hfar]
    have he : fading (stage g P ξ i).width (stage g P ξ i).reach v.1 (gain g v i) s = 0 := by
      rw [fading, hb, zero_mul, Real.smoothSaturation.of_abs_le (width_pos hP hξ i)
        (by simpa using (width_pos hP hξ i).le), mul_zero]
    rw [he, zero_mul, sub_zero]
    set c := screenCross i (state g v i) (state g f i)
    set c' := screenCross i (state g v (i + 1)) (state g f (i + 1))
    set w := weight (stage g P ξ i).width (stage g P ξ i).reach v.1 (gain g v i) s
    rw [show c * keptSign i * (keptSign i * (c + w * (c' - c))) =
      keptSign i * keptSign i * ((1 - w) * (c * c) + w * (c * c')) by ring, hsign, one_mul]
    rcases hw.2.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (mul_self_pos.2 (left_ne_zero_of_mul
        hc.ne'))) (mul_nonneg hw.1 hc.le)
    · simpa [h] using hc
  · exact mul_im_depthCoord_pos hP hξ hi hx hg hfar hz hb hc hslow

/-- **The place across zone by zone**, with a large ratio. -/
theorem eventually_carriedCoord (v f : ℝ × ℝ × ℝ) (hv : v.1 ≠ 0)
    (ha : ∀ i < 4, moved i (state g v i) ≠ 0) :
    ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ →
      (∀ k ≤ 4, ∀ s, |s * v.1| = P * (stage g P ξ k).reach →
        carriedCoord g P ξ v f s = stateCoord g v f k) ∧
      (∀ s, |s * v.1| ≤ P * (stage g P ξ 4).reach →
        carriedCoord g P ξ v f s = stateCoord g v f 4) ∧
      (∀ s, P * (stage g P ξ 0).reach ≤ |s * v.1| →
        carriedCoord g P ξ v f s = stateCoord g v f 0) ∧
      ∀ i < 4, ∀ s, s * v.1 ∈ stageZone g P ξ i →
        (0 < (stateCoord g v f i).im * (stateCoord g v f (i + 1)).im →
          0 < (stateCoord g v f i).im * (carriedCoord g P ξ v f s).im) ∧
        (kept i (state g v i) ≠ 0 → (carriedCoord g P ξ v f s).im = 0 →
          ∃ c > 0, (carriedCoord g P ξ v f s).re = c * alignment g v f i) := by
  have hslow : ∀ᶠ P : ℝ in atTop, ∀ i ∈ Finset.range 4, (stateCoord g v f i).im ≠ 0 →
      60 * |depthCross i (state g v i) (state g f i)| < P ^ 2 * |(stateCoord g v f i).im| :=
    (Finset.eventually_all _).2 fun i _ => by
      by_cases h : (stateCoord g v f i).im = 0
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [((tendsto_pow_atTop two_ne_zero).atTop_mul_const
          (abs_pos.2 h)).eventually_gt_atTop _] with P hP _
        exact hP
  filter_upwards [eventually_ranges (g := g) v hv ha one_pos, eventually_ge_atTop (2 : ℝ), hslow]
    with P hP hP₂ hs ξ hξ
  obtain ⟨hzone, hin, hcore⟩ := hP ξ hξ
  have hP₀ : 0 < P := lt_of_lt_of_le two_pos hP₂
  have hlow : ∀ i, (stage g P ξ i).width / (1 * P) = P * (stage g P ξ (i + 1)).reach := fun i => by
    rw [width_eq hP₀ i]
    field_simp
  have hdec : ∀ i j, i ≤ j → P * (stage g P ξ j).reach ≤ P * (stage g P ξ i).reach := fun i j h =>
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hξ.le (pow_pos hP₀ _)
      (pow_le_pow_right₀ (by linarith) (by omega))) hP₀.le
  have hlin : ∀ i < 4, ∀ s, s * v.1 ∈ stageZone g P ξ i →
      (∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach) ∧
        (∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width) ∧
        ∀ j, i < j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1| := fun i hi s h =>
    hin i hi s ((hlow i).trans_le h.1) (h.2.imp_right fun h' => by rwa [one_mul])
  have hfin : ∀ s, |s * v.1| ≤ P * (stage g P ξ 4).reach →
      carriedCoord g P ξ v f s = stateCoord g v f 4 := fun s h => by
    obtain ⟨hx, hg⟩ := hcore s (by rw [← hlow 3] at h; simpa [one_mul] using h)
    rw [carriedCoord, fderiv_staged_core hP₀ hξ hx hg, fderiv_staged_core hP₀ hξ hx hg, stateCoord]
  have hout : ∀ i < 4, ∀ s, s * v.1 ∈ stageZone g P ξ i →
      P * (stage g P ξ i).reach ≤ |s * v.1| →
      carriedCoord g P ξ v f s = stateCoord g v f i := fun i hi s h h' => by
    obtain ⟨hx, hg, hfar⟩ := hlin i hi s h
    have hfar' : ∀ j, i ≤ j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1| := fun j hij hj => by
      rcases hij.eq_or_lt with rfl | hij
      · exact le_trans (mul_le_mul_of_nonneg_right hP₂ (reach_pos hP₀ hξ _).le) h'
      · exact hfar j hij hj
    rw [carriedCoord, fderiv_staged_of_faded hP₀ hξ hi hx hg hfar',
      fderiv_staged_of_faded hP₀ hξ hi hx hg hfar', stateCoord]
  refine ⟨fun k hk s h => ?_, hfin, fun s h => ?_, fun i hi s h => ⟨fun hc => ?_, fun hk him => ?_⟩⟩
  · rcases hk.eq_or_lt with rfl | hk'
    · exact hfin s h.le
    · exact hout k hk' s ⟨(hdec k (k + 1) k.le_succ).trans_eq h.symm, Or.inr h.le⟩ h.ge
  · exact hout 0 (by omega) s ⟨(hdec 0 1 (by omega)).trans h, Or.inl rfl⟩ h
  · obtain ⟨hx, hg, hfar⟩ := hlin i hi s h
    exact mul_im_carriedCoord_pos hP₀ hξ hi hx hg hfar (hzone i hi) hc
      (hs i (Finset.mem_range.2 hi) (left_ne_zero_of_mul hc.ne'))
  · obtain ⟨hx, hg, hfar⟩ := hlin i hi s h
    exact re_carriedCoord_zone hP₀ hξ hi hx hg hfar hk him

/-- **No turn to the back** when at each stage the states are on one side or the framing is
aligned with the viewer. -/
theorem eventually_carriedCoord_front (v f : ℝ × ℝ × ℝ) (hv : v.1 ≠ 0)
    (ha : ∀ i < 4, moved i (state g v i) ≠ 0) (h₄ : (stateCoord g v f 4).im ≠ 0)
    (hside : ∀ i < 4, 0 < (stateCoord g v f i).im * (stateCoord g v f (i + 1)).im ∨
      kept i (state g v i) ≠ 0 ∧ 0 < alignment g v f i) :
    ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ → ∀ s,
      (carriedCoord g P ξ v f s).im = 0 → 0 < (carriedCoord g P ξ v f s).re := by
  filter_upwards [eventually_carriedCoord (g := g) v f hv ha] with P hP ξ hξ s him
  obtain ⟨-, hcore, -, hzone⟩ := hP ξ hξ
  rcases exists_mem_stageZone (g := g) (P := P) (ξ := ξ) (s * v.1) with h | ⟨i, hi, h⟩
  · exact absurd (hcore s h ▸ him) h₄
  rcases hside i hi with hc | ⟨hk, hpos⟩
  · simpa [him] using (hzone i hi s h).1 hc
  · obtain ⟨c, hc, e⟩ := (hzone i hi s h).2 hk him
    rw [e]
    exact mul_pos hc hpos

/-- **One passage through the back**, in the zone of the stage `i` alone, if there the framing is
aligned away from the viewer and at every other stage as above.  At the ends of the zone the place
across is that of the two states, outside the first stage that of the framing. -/
theorem eventually_carriedCoord_passage (v f : ℝ × ℝ × ℝ) (hv : v.1 ≠ 0)
    (ha : ∀ i < 4, moved i (state g v i) ≠ 0)
    (h₄ : (stateCoord g v f 4).im ≠ 0) (hi : i < 4) (hk : kept i (state g v i) ≠ 0)
    (hback : alignment g v f i < 0)
    (hside : ∀ j < 4, j ≠ i →
      0 < (stateCoord g v f j).im * (stateCoord g v f (j + 1)).im ∨
        kept j (state g v j) ≠ 0 ∧ 0 < alignment g v f j) :
    ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ →
      (∀ a, |a * v.1| = P * (stage g P ξ (i + 1)).reach →
        carriedCoord g P ξ v f a = stateCoord g v f (i + 1)) ∧
      (∀ b, |b * v.1| = P * (stage g P ξ i).reach →
        carriedCoord g P ξ v f b = stateCoord g v f i) ∧
      (∀ s, P * (stage g P ξ 0).reach ≤ |s * v.1| →
        carriedCoord g P ξ v f s = stateCoord g v f 0) ∧
      ∀ s, (carriedCoord g P ξ v f s).im = 0 →
        (s * v.1 ∈ stageZone g P ξ i → (carriedCoord g P ξ v f s).re < 0) ∧
        (s * v.1 ∉ stageZone g P ξ i → 0 < (carriedCoord g P ξ v f s).re) := by
  filter_upwards [eventually_carriedCoord (g := g) v f hv ha] with P hP ξ hξ
  obtain ⟨hjoint, hcore, hout, hzone⟩ := hP ξ hξ
  refine ⟨hjoint (i + 1) (by omega), hjoint i hi.le, hout, fun s him => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨c, hc, e⟩ := (hzone i hi s h).2 hk him
    rw [e]
    exact mul_neg_of_pos_of_neg hc hback
  rcases exists_mem_stageZone (g := g) (P := P) (ξ := ξ) (s * v.1) with h' | ⟨j, hj, h'⟩
  · exact absurd (hcore s h' ▸ him) h₄
  rcases hside j hj (fun e => h (e ▸ h')) with hc | ⟨hk', hpos⟩
  · simpa [him] using (hzone j hj s h').1 hc
  · obtain ⟨c, hc, e⟩ := (hzone j hj s h').2 hk' him
    rw [e]
    exact mul_pos hc hpos

end RibbonGraphB.ScreenShear

end
