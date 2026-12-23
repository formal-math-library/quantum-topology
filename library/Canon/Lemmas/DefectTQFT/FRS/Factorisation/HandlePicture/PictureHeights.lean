/-
The heights of the picture of the two caps fit the handle.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Good
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Heights
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Turn

/-!
# Heights of the picture with legs that turn once at most

With legs that turn once at most, the heights of the picture of the two caps rise and fall on the
same pieces as those of the handle, and keep to their sides of the coupons.

## Main definitions

* `DefectTQFT.FRS.turnPictureHeight r τ i s`: the heights along the ribbons.
* `DefectTQFT.FRS.pictureLow r τ c`, `pictureHigh r τ c`: the levels of the rectangles.

## Main results

* `DefectTQFT.FRS.isHandleHeights_picture`: the heights fit.
-/

open Set Real RibbonGraphB
open MonotoneInterpolation (switch switch_of_le)
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-- The heights along the ribbons of the picture whose legs turn once at most. -/
def turnPictureHeight (r : ℝ → ℝ) (τ : ℝ) (i : Fin 6) (s : ℝ) : ℝ :=
  (picturePoint r turnCot τ i s).2

/-- The bottom levels of the rectangles of the picture. -/
def pictureLow (r : ℝ → ℝ) (τ : ℝ) (c : Fin 3) : ℝ :=
  (pictureBox r 1 τ c).bottom

/-- The top levels of the rectangles of the picture. -/
def pictureHigh (r : ℝ → ℝ) (τ : ℝ) (c : Fin 3) : ℝ :=
  (pictureBox r 1 τ c).bottom + (pictureBox r 1 τ c).height

variable {r : ℝ → ℝ} {τ : ℝ}

theorem archStart_mem : archStart ∈ Ioo (π / 6) (π / 4) := by
  constructor
  · rw [← arctan_inv_sqrt_three, archStart]
    refine arctan_strictMono ?_
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
  · rw [← arctan_one, archStart]
    exact arctan_strictMono (by norm_num)

theorem archFinish_mem : archFinish ∈ Ioo (5 * π / 4) (3 * π / 2) := by
  have h : π / 4 < arctan (5 / 4) := by
    rw [← arctan_one]
    exact arctan_strictMono (by norm_num)
  constructor <;> simp only [archFinish] <;> linarith [arctan_lt_pi_div_two (5 / 4)]

/-- The angle along the line, from the coupons to the end of the picture. -/
theorem archAngle_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    archStart + (archFinish - archStart) * s ∈ Icc archStart archFinish := by
  have h := archStart_mem
  have h' := archFinish_mem
  constructor <;> nlinarith [hs.1, hs.2, pi_pos, h.1, h.2, h'.1, h'.2]

/-- The height over the chord on the line beside the coupons. -/
theorem IsHandleRadius.height_gt (hr : IsHandleRadius r) {φ : ℝ}
    (hφ : φ ∈ Ioc archStart (3 * π / 4)) : 3 / 8 < r φ * sin φ := by
  have hs := archStart_mem
  have h0 : r archStart * sin archStart = 3 / 8 :=
    congrArg Prod.snd hr.toIsLineRadius.archPoint_archStart
  rw [← h0]
  have hπ := pi_pos
  rcases le_total φ (π / 2) with h | h
  · exact hr.strictMonoOn_height ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [hφ.1, hs.1], h⟩ hφ.1
  · have e : r φ * sin φ = r (π - φ) * sin (π - φ) := by rw [hr.mirror, sin_pi_sub]
    rw [e]
    exact hr.strictMonoOn_height ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [hφ.2], by linarith⟩ (by linarith [hs.2, hφ.2])

/-- The line stays above the end of the picture. -/
theorem IsHandleRadius.height_gt_neg (hr : IsHandleRadius r) {φ : ℝ}
    (hφ : φ ∈ Ico archStart archFinish) : -(1 / 2) < r φ * sin φ := by
  have hs := archStart_mem
  have hf := archFinish_mem
  have hπ := pi_pos
  rcases le_total φ π with h | h
  · have : 0 ≤ r φ * sin φ := mul_nonneg ((show (0 : ℝ) ≤ 2 / 5 by norm_num).trans (hr.mem φ).1)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1, hs.1]) h)
    linarith
  · have h0 : r archFinish * sin archFinish = -(1 / 2) :=
      congrArg Prod.snd hr.toIsLineRadius.archPoint_archFinish
    rw [← h0]
    exact hr.strictAntiOn_height ⟨by linarith, by linarith [hφ.2, hf.2]⟩
      ⟨by linarith [hf.1], hf.2.le⟩ hφ.2

/-- Above the pole's line a leg is above the whole line. -/
theorem IsHandleRadius.arch_lt_vertical (hr : IsHandleRadius r) {t φ : ℝ}
    (ht : t < 1) (hφ : φ ∈ Icc (-(π / 2)) (3 * π / 2)) :
    r φ * sin φ < (legPoint r 0 t).2 := by
  rw [legPoint_zero]
  dsimp only
  nlinarith [hr.height_le hφ, (hr.mem (π / 2)).2]

/-- The depths and directions along a leg. -/
theorem leg_mem (b : Bool) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    legDepth b τ s ∈ Ico (0 : ℝ) 1 ∧ 0 ≤ turnCot b (legDepth b τ s) := by
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := legDepth_mem b hτ hs
  exact ⟨⟨hτ.1.le.trans h1, h3⟩, (isLegCot_turnCot b).nonneg _ ⟨hτ.1.le.trans h1, h2⟩⟩

theorem archAngle_flip (s : ℝ) : archFinish + (archStart - archFinish) * s =
    archStart + (archFinish - archStart) * (1 - s) := by
  ring

theorem archAngle_flip_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    archFinish + (archStart - archFinish) * s ∈ Icc archStart archFinish :=
  archAngle_flip s ▸ archAngle_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem turnPictureHeight_one (s : ℝ) : turnPictureHeight r τ 1 s =
    20 - 40 / 3 * (1 - (legPoint r (turnCot false (legDepth false τ s)) (legDepth false τ s)).2)
    := by
  simp [turnPictureHeight, picturePoint, capGrid_false]

theorem turnPictureHeight_three (s : ℝ) : turnPictureHeight r τ 3 s =
    20 + 40 / 3 * (1 - (legPoint r (turnCot true (legDepth true τ s)) (legDepth true τ s)).2) := by
  simp [turnPictureHeight, picturePoint, capGrid_true]

theorem turnPictureHeight_two (s : ℝ) : turnPictureHeight r τ 2 s =
    20 - 40 / 3 * (1 - (capArchPoint r (archStart + (archFinish - archStart) * s)).2) := by
  simp [turnPictureHeight, picturePoint, capGrid_false]

theorem turnPictureHeight_four (s : ℝ) : turnPictureHeight r τ 4 s =
    20 + 40 / 3 * (1 - (capArchPoint r (archFinish + (archStart - archFinish) * s)).2) := by
  simp [turnPictureHeight, picturePoint, capGrid_true]

theorem contDiff_turnPictureHeight (hr : IsHandleRadius r) (i : Fin 6) :
    ContDiff ℝ ∞ (turnPictureHeight r τ i) :=
  (contDiff_picturePoint hr.toIsLineRadius isLegCot_turnCot i).snd

/-- The velocity of a height in a cap. -/
theorem hasDerivAt_capHeight (b : Bool) {z : ℝ → ℝ} {z' s : ℝ} (h : HasDerivAt z z' s) :
    HasDerivAt (fun s => 20 + side b * (40 / 3 * (1 - z s))) (-(side b * (40 / 3) * z')) s :=
  ((((hasDerivAt_const s (1 : ℝ)).sub h).const_mul (40 / 3)).const_mul (side b) |>.const_add
    20).congr_deriv (by ring)

/-- The velocity of a height along a leg. -/
theorem deriv_turnPictureHeight_leg (hr : IsHandleRadius r) (b : Bool) (s : ℝ) :
    deriv (fun s => (capGrid b (legPoint r (turnCot b (legDepth b τ s)) (legDepth b τ s))).2) s =
      -(side b * (40 / 3)) * ((legEnd b - τ) *
        deriv (fun t => (legPoint r (turnCot b t) t).2) (legDepth b τ s)) := by
  have hz := (((isLegCot_turnCot b).contDiff_legPoint hr.toIsLineRadius).snd.differentiable
    (by simp) (legDepth b τ s)).hasDerivAt
  have hd : HasDerivAt (legDepth b τ) (legEnd b - τ) s :=
    (((hasDerivAt_id s).const_mul (legEnd b - τ)).const_add τ).congr_deriv (by ring)
  exact ((hasDerivAt_capHeight b (HasDerivAt.comp (h₂ :=
    fun t => (legPoint r (turnCot b t) t).2) s hz hd)).congr_deriv (by ring)).deriv

/-- The velocity of a height along the line. -/
theorem deriv_turnPictureHeight_arch (hr : IsHandleRadius r) (b : Bool) (a c s : ℝ) :
    deriv (fun s => (capGrid b (capArchPoint r (a + c * s))).2) s =
      -(side b * (40 / 3)) * (c * deriv (fun φ => r φ * sin φ) (a + c * s)) := by
  have hz := (hr.differentiableAt_height (a + c * s)).hasDerivAt
  have hd : HasDerivAt (fun s => a + c * s) c s :=
    (((hasDerivAt_id s).const_mul c).const_add a).congr_deriv (by ring)
  exact ((hasDerivAt_capHeight b (HasDerivAt.comp (h₂ :=
    fun φ => r φ * sin φ) s hz hd)).congr_deriv (by ring)).deriv

theorem side_eq_neg_one : side false = -1 := by simp [side]

theorem side_eq_one : side true = 1 := by simp [side]

/-- **The heights of the picture fit the handle.** -/
theorem isHandleHeights_picture (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) :
    IsHandleHeights (turnPictureHeight r τ) (pictureLow r τ) (pictureHigh r τ) := by
  have hl := hr.toIsLineRadius
  have hs0 := archStart_mem
  have hf0 := archFinish_mem
  have hπ := pi_pos
  have htop : r (π / 2) ∈ Ico (4 / 5 : ℝ) 1 :=
    ⟨hr.high _ (by simp), (hr.mem _).2⟩
  have hhalf : 0 < handleHalf r τ ∧ handleHalf r τ ≤ 1 / 3 := by
    simp only [handleHalf]
    constructor <;> nlinarith [hτ.1, hτ.2, htop.1, htop.2]
  have hL : 0 < archFinish - archStart := by linarith [hs0.2, hf0.1]
  obtain ⟨t₀, ht₀, hturn, -⟩ := exists_lowerTurn hr
  -- the heights of the legs and of the line
  have hv₁ := turnPictureHeight_one (r := r) (τ := τ)
  have hv₃ := turnPictureHeight_three (r := r) (τ := τ)
  have hv₂ : ∀ s, turnPictureHeight r τ 2 s =
      20 - 40 / 3 * (1 - r (archStart + (archFinish - archStart) * s) *
        sin (archStart + (archFinish - archStart) * s)) :=
    turnPictureHeight_two
  have hv₄ : ∀ s, turnPictureHeight r τ 4 s =
      20 + 40 / 3 * (1 - r (archStart + (archFinish - archStart) * (1 - s)) *
        sin (archStart + (archFinish - archStart) * (1 - s))) := fun s => by
    rw [turnPictureHeight_four, archAngle_flip]
    rfl
  have hd₁ : ∀ s, deriv (turnPictureHeight r τ 1) s = 40 / 3 * ((legEnd false - τ) *
      deriv (fun t => (legPoint r (turnCot false t) t).2) (legDepth false τ s)) := fun s => by
    have h := deriv_turnPictureHeight_leg (τ := τ) hr false s
    rw [side_eq_neg_one] at h
    exact h.trans (by ring)
  have hd₃ : ∀ s, deriv (turnPictureHeight r τ 3) s = -(40 / 3) * ((legEnd true - τ) *
      deriv (fun t => (legPoint r (turnCot true t) t).2) (legDepth true τ s)) := fun s => by
    have h := deriv_turnPictureHeight_leg (τ := τ) hr true s
    rw [side_eq_one] at h
    exact h.trans (by ring)
  have hd₂ : ∀ s, deriv (turnPictureHeight r τ 2) s = 40 / 3 * ((archFinish - archStart) *
      deriv (fun φ => r φ * sin φ) (archStart + (archFinish - archStart) * s)) := fun s => by
    have h := deriv_turnPictureHeight_arch hr false archStart (archFinish - archStart) s
    rw [side_eq_neg_one] at h
    exact h.trans (by ring)
  have hd₄ : ∀ s, deriv (turnPictureHeight r τ 4) s = 40 / 3 * ((archFinish - archStart) *
      deriv (fun φ => r φ * sin φ) (archFinish + (archStart - archFinish) * s)) := fun s => by
    have h := deriv_turnPictureHeight_arch hr true archFinish (archStart - archFinish) s
    rw [side_eq_one] at h
    exact h.trans (by ring)
  have hdepth : ∀ b s, s ∈ Icc (0 : ℝ) 1 → legDepth b τ s ∈ Icc (0 : ℝ) (legEnd b) :=
    fun b s hs => ⟨(leg_mem b hτ hs).1.1, (legDepth_mem b hτ hs).1.2⟩
  have he : legEnd false = 4 / 5 ∧ legEnd true = 3 / 4 := by norm_num [legEnd]
  have hhigh : ∀ s ∈ Icc (0 : ℝ) (1 / 16), (turnCot false (legDepth false τ s) = 0 ∧
      legDepth false τ s < 1) := fun s hs => by
    have h : legDepth false τ s ≤ 1 / 4 := by
      simp only [legDepth, he.1]
      nlinarith [hs.1, hs.2, hτ.1, hτ.2]
    exact ⟨(isLegCot_turnCot false).vertical _ h, by linarith⟩
  have hup : ∀ s ∈ Icc (0 : ℝ) (2 / 5), (turnCot true (legDepth true τ s) = 0 ∧
      legDepth true τ s < 1) := fun s hs => by
    have h : legDepth true τ s ≤ 1 / 2 := by
      simp only [legDepth, he.2]
      nlinarith [hs.1, hs.2, hτ.1, hτ.2]
    refine ⟨?_, by linarith⟩
    rw [turnCot, if_pos rfl, switch_of_le (show (1 / 2 : ℝ) < 3 / 4 by norm_num) h, mul_zero]
  constructor
  case contDiff => exact contDiff_turnPictureHeight hr
  case levels =>
    simp only [pictureLow, pictureHigh, pictureBox]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hhalf.1, hhalf.2]
  case ends =>
    have hq₁ := ((isLegCot_turnCot false).lower rfl).1
    have hq₃ := ((isLegCot_turnCot true).upper rfl).1
    have hc₁ : cotAngle (12 / 5) = arctan (5 / 12) := by
      rw [cotAngle, ← arctan_inv_of_pos (by norm_num)]
      norm_num
    have hc₃ : cotAngle (4 / 3) = arctan (3 / 4) := by
      rw [cotAngle, ← arctan_inv_of_pos (by norm_num)]
      norm_num
    have hsq : √(1 + (5 / 12 : ℝ) ^ 2) = 13 / 12 ∧ √(1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 :=
      ⟨by rw [show (1 + (5 / 12 : ℝ) ^ 2) = (13 / 12) ^ 2 by norm_num, sqrt_sq (by norm_num)],
        by rw [show (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4) ^ 2 by norm_num, sqrt_sq (by norm_num)]⟩
    have hz₁ : (legPoint r (12 / 5) (4 / 5)).2 = 41 / 195 := by
      have hst := hr.straight (arctan (5 / 12)) (by rw [cos_arctan, hsq.1]; norm_num)
      rw [cos_arctan, hsq.1] at hst
      simp only [legPoint, hc₁, sin_arctan, hsq.1]
      norm_num at hst ⊢
      linarith
    have hz₃ : (legPoint r (4 / 3) (3 / 4)).2 = 3 / 8 := by
      have hst := hr.straight (arctan (3 / 4)) (by rw [cos_arctan, hsq.2]; norm_num)
      rw [cos_arctan, hsq.2] at hst
      simp only [legPoint, hc₃, sin_arctan, hsq.2]
      norm_num at hst ⊢
      linarith
    have a0 : r archStart * sin archStart = 3 / 8 := congrArg Prod.snd hl.archPoint_archStart
    have a1 : r archFinish * sin archFinish = -(1 / 2) :=
      congrArg Prod.snd hl.archPoint_archFinish
    have v0 : ∀ b, turnCot b τ = 0 := fun b =>
      (isLegCot_turnCot b).vertical τ (by linarith [hτ.2])
    have d0 : ∀ b, legDepth b τ 0 = τ := fun b => by simp [legDepth]
    have d1 : legDepth false τ 1 = 4 / 5 ∧ legDepth true τ 1 = 3 / 4 := by
      simp [legDepth, he.1, he.2]
    simp only [pictureLow, pictureHigh, pictureBox]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [turnPictureHeight, picturePoint]
    · simp [turnPictureHeight, picturePoint]
    · rw [hv₁, d0, v0, legPoint_zero, handleHalf]
      ring
    · rw [hv₁, d1.1, hq₁, hz₁]
    · rw [hv₂, mul_zero, add_zero, a0]
      ring
    · rw [hv₂, mul_one, add_sub_cancel, a1]
      ring
    · rw [hv₃, d0, v0, legPoint_zero, handleHalf]
      ring
    · rw [hv₃, d1.2, hq₃, hz₃]
    · rw [hv₄, sub_zero, mul_one, add_sub_cancel, a1]
      ring
    · rw [hv₄, sub_self, mul_zero, add_zero, a0]
    · simp [turnPictureHeight, picturePoint]
      ring
    · simp [turnPictureHeight, picturePoint]
  case rise =>
    intro s hs
    refine ⟨?_, ?_, ?_⟩
    · show 0 < deriv (fun s => s * (20 - 40 / 3 * (1 - 41 / 195))) s
      rw [deriv_mul_const differentiableAt_id, deriv_id'']
      norm_num
    · rw [hd₃]
      have h := deriv_legHeight_upper hr (t := legDepth true τ s) (he.2 ▸ hdepth true s hs)
      nlinarith [mul_neg_of_pos_of_neg (show (0 : ℝ) < legEnd true - τ by
        rw [he.2]; linarith [hτ.2]) h]
    · show 0 < deriv (fun s => (20 + 40 / 3 * (1 - 3 / 20)) * (1 - s) + 40 * s) s
      rw [(show HasDerivAt (fun s : ℝ => (20 + 40 / 3 * (1 - 3 / 20)) * (1 - s) + 40 * s)
          ((20 + 40 / 3 * (1 - 3 / 20)) * (0 - 1) + 40 * 1) s from
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul _).add
          ((hasDerivAt_id s).const_mul 40)).deriv]
      norm_num
  case fall₁ =>
    intro s hs
    have h1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have h : legDepth false τ s < t₀ := by
      simp only [legDepth, he.1]
      nlinarith [hs.1, hs.2, hτ.1, hτ.2, ht₀.1]
    rw [hd₁]
    have := (hturn _ (he.1 ▸ hdepth false s h1)).1 h
    nlinarith [mul_neg_of_pos_of_neg (show (0 : ℝ) < legEnd false - τ by
      rw [he.1]; linarith [hτ.2]) this]
  case rise₁ =>
    intro s hs
    have h1 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hs.1, hs.2⟩
    have h : t₀ < legDepth false τ s := by
      simp only [legDepth, he.1]
      nlinarith [hs.1, hs.2, hτ.1, hτ.2, ht₀.2]
    rw [hd₁]
    have := (hturn _ (he.1 ▸ hdepth false s h1)).2 h
    have : (0 : ℝ) < legEnd false - τ := by rw [he.1]; linarith [hτ.2]
    positivity
  case low₁ =>
    intro s hs
    have h : legDepth false τ s ∈ Ico (47 / 100 : ℝ) (4 / 5) := by
      simp only [legDepth, he.1]
      constructor <;> nlinarith [hs.1, hs.2, hτ.1, hτ.2]
    rw [hv₁]
    show _ < pictureLow r τ 0
    simp only [pictureLow, pictureBox]
    linarith [(legHeight_lower_mem hr h).2]
  case pos₁ =>
    intro s hs
    rw [hv₁]
    linarith [hl.legPoint_snd_pos (q := turnCot false (legDepth false τ s))
      (Ico_subset_Icc_self (leg_mem false hτ hs).1)]
  case above₁ =>
    intro s hs s' hs'
    obtain ⟨hq, ht⟩ := hhigh s hs
    have hφ := archAngle_mem hs'
    rw [hv₁, hv₂, hq]
    linarith [hr.arch_lt_vertical ht
      (φ := archStart + (archFinish - archStart) * s')
      ⟨by linarith [hφ.1, hs0.1], by linarith [hφ.2, hf0.2]⟩]
  case rise₂ =>
    intro s hs
    rw [hd₂]
    have h2 := mul_le_mul_of_nonneg_left hs.2 hL.le
    have : 0 < deriv (fun φ => r φ * sin φ) (archStart + (archFinish - archStart) * s) :=
      hr.rise _ (cos_pos_of_mem_Ioo
        ⟨by nlinarith [hs.1, hs0.1], by linarith [h2, hs0.2, hf0.2]⟩)
    positivity
  case fall₂ =>
    intro s hs
    rw [hd₂]
    have := hr.fall (φ := archStart + (archFinish - archStart) * s)
      (cos_neg_of_pi_div_two_lt_of_lt
        (by linarith [mul_le_mul_of_nonneg_left hs.1 hL.le, hs0.1, hf0.1])
        (by linarith [mul_le_mul_of_nonneg_left hs.2 hL.le, hf0.2]))
    nlinarith [mul_neg_of_pos_of_neg hL this]
  case high₂ =>
    intro s hs
    rw [hv₂]
    show pictureHigh r τ 0 < _
    simp only [pictureHigh, pictureBox]
    linarith [hr.height_gt (φ := archStart + (archFinish - archStart) * s)
      ⟨by linarith [mul_pos hL hs.1],
        by linarith [mul_le_mul_of_nonneg_left hs.2 hL.le, hs0.2, hf0.2]⟩]
  case pos₂ =>
    intro s hs
    rw [hv₂]
    linarith [hr.height_gt_neg (φ := archStart + (archFinish - archStart) * s)
      ⟨by linarith [mul_nonneg hL.le hs.1], by linarith [mul_lt_mul_of_pos_left hs.2 hL]⟩]
  case fall₄ =>
    intro s hs
    rw [hd₄]
    have := hr.fall (φ := archFinish + (archStart - archFinish) * s)
      (cos_neg_of_pi_div_two_lt_of_lt
        (by linarith [mul_le_mul_of_nonneg_left hs.2 hL.le, hs0.1, hf0.1])
        (by linarith [mul_nonneg hL.le hs.1, hf0.2]))
    nlinarith [mul_neg_of_pos_of_neg hL this]
  case rise₄ =>
    intro s hs
    rw [hd₄]
    have : 0 < deriv (fun φ => r φ * sin φ) (archFinish + (archStart - archFinish) * s) :=
      hr.rise _ (cos_pos_of_mem_Ioo
        ⟨by linarith [mul_le_mul_of_nonneg_left hs.2 hL.le, hs0.1],
          by linarith [mul_le_mul_of_nonneg_left hs.1 hL.le, hs0.2, hf0.2]⟩)
    positivity
  case low₄ =>
    intro s hs
    rw [hv₄]
    show _ < pictureLow r τ 2
    simp only [pictureLow, pictureBox]
    linarith [hr.height_gt (φ := archStart + (archFinish - archStart) * (1 - s))
      ⟨by linarith [mul_lt_mul_of_pos_left hs.2 hL],
        by linarith [mul_le_mul_of_nonneg_left hs.1 hL.le, hs0.2, hf0.2]⟩]
  case lt₄ =>
    intro s hs
    rw [hv₄]
    linarith [hr.height_gt_neg (φ := archStart + (archFinish - archStart) * (1 - s))
      ⟨by linarith [mul_le_mul_of_nonneg_left hs.2 hL.le], by linarith [mul_pos hL hs.1]⟩]
  case above₄ =>
    intro s hs s' hs'
    obtain ⟨hq, ht⟩ := hup s hs
    have hφ := archAngle_mem (s := 1 - s') ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    rw [hv₃, hv₄, hq]
    linarith [hr.arch_lt_vertical ht
      (φ := archStart + (archFinish - archStart) * (1 - s'))
      ⟨by linarith [hφ.1, hs0.1], by linarith [hφ.2, hf0.2]⟩]

end DefectTQFT.FRS

end
