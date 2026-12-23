/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Sides

/-!
# Two cones over the chain of a segment

A shape fixes the poles and the two breaks of the sides of a segment, seen from the middle of its
slots; shapes make a convex set.  The chain runs from break to break through the slits and is
steep nowhere, the lines to the poles are steep.  Hence the two cones over the chain meet only
there, and they fill the unit of the forms of the two broken lines.

## Main definitions

* `FieldTheoryResults.PinchCollar.Shape`: poles and breaks, with their bounds.
* `FieldTheoryResults.PinchCollar.Shape.chain`, `cone`: the chain and the two cones over it.
* `FieldTheoryResults.PinchCollar.Shape.gauge`: the larger of the forms of the two broken lines.

## Main results

* `FieldTheoryResults.PinchCollar.Shape.cone_eq_cone_iff`: the cones meet only in the chain.
* `FieldTheoryResults.PinchCollar.Shape.gauge_cone`, `exists_cone_eq`: they fill the unit.
-/

open Set
open DefectTQFT.SurgeryHQFT.OpenBook.Model (IsSize)

noncomputable section

namespace FieldTheoryResults.PinchCollar

/-- Half the width of a slit. -/
def slitReach : ℝ :=
  9999 / 200020

/-- The rise of a slit over its width. -/
def slitRise : ℝ :=
  200 / 9999

/-- The width from the end of a slit to the middle between two slots. -/
def gapRun : ℝ :=
  1 / 2 - slitReach

/-- The height of the chain at a distance from a slot, zero half way to the next ones. -/
def tooth (d : ℝ) : ℝ :=
  max (min (slitRise * d) (slitRise * slitReach / gapRun * (1 / 2 - d)))
    (-(slitRise * slitReach / gapRun * (1 / 2 + d)))

/-- The height of the chain of a row of `r` slots about its middle, the ends level. -/
def wave (r : ℕ) (x : ℝ) : ℝ :=
  tooth (Int.fract (x + r / 2) - 1 / 2)

theorem slit_consts : 0 < slitReach ∧ slitReach ≤ 1 / 20 ∧ 0 < slitRise ∧ slitRise ≤ 1 / 40 ∧
    9 / 20 ≤ gapRun ∧ 0 ≤ slitRise * slitReach / gapRun ∧
    slitRise * slitReach / gapRun ≤ slitRise ∧ gapRun + slitReach = 1 / 2 := by
  norm_num [slitReach, slitRise, gapRun]

theorem tooth_of_abs_le {d : ℝ} (h : |d| ≤ slitReach) : tooth d = slitRise * d := by
  obtain ⟨h₀, -, h₁, -, h₂, h₃, -, h₄⟩ := slit_consts
  obtain ⟨a, b⟩ := abs_le.1 h
  have hk : slitRise * slitReach / gapRun * gapRun = slitRise * slitReach :=
    div_mul_cancel₀ _ (by linarith)
  rw [tooth, min_eq_left, max_eq_left]
  · nlinarith [mul_nonneg h₃ (show 0 ≤ d + slitReach by linarith),
      mul_nonneg h₁.le (show 0 ≤ d + slitReach by linarith)]
  · nlinarith [mul_nonneg h₃ (show 0 ≤ slitReach - d by linarith),
      mul_nonneg h₁.le (show 0 ≤ slitReach - d by linarith)]

theorem tooth_of_le {d : ℝ} (h₀ : -(1 / 2) ≤ d) (h₁ : d ≤ -slitReach) :
    tooth d = -(slitRise * slitReach / gapRun * (1 / 2 + d)) ∧
      tooth (-d) = slitRise * slitReach / gapRun * (1 / 2 + d) := by
  obtain ⟨hr, -, hs, -, hg, hk₀, -, hsum⟩ := slit_consts
  have hk : slitRise * slitReach / gapRun * gapRun = slitRise * slitReach :=
    div_mul_cancel₀ _ (by linarith)
  have a := mul_nonneg hk₀ (show 0 ≤ 1 / 2 + d by linarith)
  have b := mul_nonneg hk₀ (show 0 ≤ -slitReach - d by linarith)
  have c := mul_nonneg hs.le (show 0 ≤ -slitReach - d by linarith)
  constructor
  · rw [tooth, max_eq_right]
    exact (min_le_left _ _).trans (by nlinarith)
  · rw [tooth, min_eq_right (by nlinarith), max_eq_left (by nlinarith), sub_neg_eq_add]

theorem abs_tooth_sub_le (d e : ℝ) : |tooth d - tooth e| ≤ slitRise * |d - e| := by
  obtain ⟨-, -, hs, -, -, hk₀, hk, -⟩ := slit_consts
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [← mul_sub, abs_mul, abs_of_pos hs]
  · rw [← mul_sub, abs_mul, abs_of_nonneg hk₀, sub_sub_sub_cancel_left, abs_sub_comm e]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  · rw [neg_sub_neg, ← mul_sub, abs_mul, abs_of_nonneg hk₀, add_sub_add_left_eq_sub,
      abs_sub_comm e]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

theorem tooth_half : tooth (1 / 2) = 0 ∧ tooth (-(1 / 2)) = 0 := by
  norm_num [tooth, slitRise, slitReach, gapRun]

theorem wave_add (r j : ℕ) {d : ℝ} (h : |d| ≤ 1 / 2) :
    wave r (j + 1 / 2 + d - r / 2) = tooth d := by
  obtain ⟨a, b⟩ := abs_le.1 h
  rw [wave, sub_add_cancel, show (j : ℝ) + 1 / 2 + d = (1 / 2 + d) + j by ring,
    Int.fract_add_natCast]
  rcases b.lt_or_eq with b | rfl
  · rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, add_sub_cancel_left]
  · norm_num [tooth_half]

theorem continuous_wave (r : ℕ) : Continuous (wave r) := by
  have ht : Continuous fun y => tooth (y - 1 / 2) := by unfold tooth; fun_prop
  exact (ContinuousOn.comp_fract'' ht.continuousOn (by norm_num [tooth_half])).comp
    (continuous_id.add continuous_const)

theorem abs_wave_sub_le (r : ℕ) (x y : ℝ) : |wave r x - wave r y| ≤ slitRise * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  set a := Int.fract (x + r / 2) with ha
  set b := Int.fract (y + r / 2) with hb
  rcases eq_or_ne ⌊x + (r : ℝ) / 2⌋ ⌊y + (r : ℝ) / 2⌋ with e | e
  · refine (abs_tooth_sub_le _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_right, Int.fract, Int.fract, e, sub_sub_sub_cancel_right,
      add_sub_add_right_eq_sub]
  have hlt : ⌊x + (r : ℝ) / 2⌋ + 1 ≤ ⌊y + (r : ℝ) / 2⌋ :=
    Int.add_one_le_of_lt (lt_of_le_of_ne (Int.floor_mono (by linarith)) e)
  have hlt' : (⌊x + (r : ℝ) / 2⌋ : ℝ) + 1 ≤ ⌊y + (r : ℝ) / 2⌋ := by exact_mod_cast hlt
  have h₁ := abs_tooth_sub_le (a - 1 / 2) (1 / 2)
  have h₂ := abs_tooth_sub_le (-(1 / 2)) (b - 1 / 2)
  rw [tooth_half.1, sub_zero, abs_of_nonpos (a := a - 1 / 2 - 1 / 2)
    (by linarith [Int.fract_lt_one (x + (r : ℝ) / 2)])] at h₁
  rw [tooth_half.2, zero_sub, abs_neg, abs_of_nonpos (a := -(1 / 2) - (b - 1 / 2))
    (by linarith [Int.fract_nonneg (y + (r : ℝ) / 2)])] at h₂
  show |tooth (a - 1 / 2) - tooth (b - 1 / 2)| ≤ _
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← mul_add, abs_of_nonpos (sub_nonpos.2 hxy)]
  refine mul_le_mul_of_nonneg_left ?_ slit_consts.2.2.1.le
  simp only [ha, hb, Int.fract]
  linarith

/-- The part of the chain before the first slit, from one down to zero. -/
def leftRamp (r : ℕ) (x : ℝ) : ℝ :=
  max 0 ((gapRun - r / 2 - x) / gapRun)

/-- The part of the chain after the last slit, from zero up to one. -/
def rightRamp (r : ℕ) (x : ℝ) : ℝ :=
  max 0 ((x - (r / 2 - gapRun)) / gapRun)

theorem abs_ramp_sub_le (r : ℕ) (x y : ℝ) :
    |leftRamp r x - leftRamp r y| ≤ 20 / 9 * |x - y| ∧
      |rightRamp r x - rightRamp r y| ≤ 20 / 9 * |x - y| := by
  obtain ⟨-, -, -, -, hg, -⟩ := slit_consts
  constructor <;> refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  all_goals
    rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < gapRun by linarith),
      div_le_iff₀ (by linarith)]
  · rw [sub_sub_sub_cancel_left, abs_sub_comm y]
    nlinarith [abs_nonneg (x - y)]
  · rw [sub_sub_sub_cancel_right]
    nlinarith [abs_nonneg (x - y)]

theorem ramp_mono (r : ℕ) {x y : ℝ} (h : x ≤ y) :
    leftRamp r y ≤ leftRamp r x ∧ rightRamp r x ≤ rightRamp r y := by
  obtain ⟨-, -, -, -, hg, -⟩ := slit_consts
  constructor <;>
    exact max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- **A shape** of a segment with `r` slots, seen from their middle. -/
structure Shape (r : ℕ) where
  /-- The abscissa of the poles. -/
  mid : ℝ
  /-- The height of the upper pole, minus that of the lower one. -/
  height : ℝ
  /-- The break before the segment. -/
  left : ℂ
  /-- The break after the segment. -/
  right : ℂ
  /-- There is a slot. -/
  size_pos : 0 < r
  /-- The first break is half a slot or more before the first slot. -/
  left_re : left.re ≤ -((r : ℝ) / 2)
  /-- The second break is half a slot or more after the last slot. -/
  right_re : (r : ℝ) / 2 ≤ right.re
  /-- The first break is near the row. -/
  left_im : |left.im| ≤ 1 / 2
  /-- The second break is near the row. -/
  right_im : |right.im| ≤ 1 / 2
  /-- The poles are high. -/
  le_height : 12 * (|mid| + |left.re| + |right.re| + 1) ≤ height

namespace Shape

variable {r : ℕ} (S : Shape r)

include S in
theorem one_le_size : (1 : ℝ) ≤ r := by
  exact_mod_cast S.size_pos

/-- The chain, by a standard abscissa. -/
def chain (x : ℝ) : ℂ :=
  ⟨x + leftRamp r x * (S.left.re + r / 2) + rightRamp r x * (S.right.re - r / 2),
    wave r x + leftRamp r x * S.left.im + rightRamp r x * S.right.im⟩

/-- The pole above or below. -/
def pole (b : Bool) : ℂ :=
  ⟨S.mid, cond b S.height (-S.height)⟩

/-- The cone over the chain to a pole, the pole at `t = 1`. -/
def cone (b : Bool) (t x : ℝ) : ℂ :=
  (1 - t) • S.chain x + t • S.pole b

/-- The domain of the abscissa. -/
abbrev span (r : ℕ) : Set ℝ :=
  Icc (-((r : ℝ) / 2)) (r / 2)

theorem re_cone (b : Bool) (t x : ℝ) :
    (S.cone b t x).re = (1 - t) * (S.chain x).re + t * S.mid ∧
      (S.cone b t x).im = (1 - t) * (S.chain x).im + t * cond b S.height (-S.height) := by
  simp [cone, pole]

theorem chain_sub {x y : ℝ} :
    |x - y| ≤ |(S.chain x).re - (S.chain y).re| ∧
      |(S.chain x).im - (S.chain y).im| ≤ 3 * |(S.chain x).re - (S.chain y).re| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm x, abs_sub_comm (S.chain x).re, abs_sub_comm (S.chain x).im]
    exact this (le_of_not_ge hxy)
  obtain ⟨hl, hr⟩ := ramp_mono r hxy
  obtain ⟨hl', hr'⟩ := abs_ramp_sub_le r x y
  have hw := abs_wave_sub_le r x y
  have hs := slit_consts.2.2.2.1
  have hre : x - y ≤ (S.chain x).re - (S.chain y).re := by
    have a := mul_nonneg (sub_nonneg.2 hl) (show 0 ≤ -(S.left.re + r / 2) by linarith [S.left_re])
    have b := mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 S.right_re)
    simp only [chain]
    linarith
  have h₀ : 0 ≤ x - y := sub_nonneg.2 hxy
  rw [abs_of_nonneg h₀] at hw hl' hr' ⊢
  rw [abs_of_nonneg (a := (S.chain x).re - (S.chain y).re) (h₀.trans hre)]
  refine ⟨hre, ?_⟩
  have e : (S.chain x).im - (S.chain y).im = (wave r x - wave r y) +
      (leftRamp r x - leftRamp r y) * S.left.im + (rightRamp r x - rightRamp r y) * S.right.im := by
    simp only [chain]
    ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a := mul_le_mul hl' S.left_im (abs_nonneg _) (by positivity)
  have b := mul_le_mul hr' S.right_im (abs_nonneg _) (by positivity)
  nlinarith

theorem chain_injective : Function.Injective S.chain := fun x y e => by
  have := (S.chain_sub (x := x) (y := y)).1
  rw [e, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at this
  exact this

theorem chain_ends : S.chain (-((r : ℝ) / 2)) = S.left ∧ S.chain (r / 2) = S.right := by
  obtain ⟨hreach₀, -, -, -, hg, -, -, hsum⟩ := slit_consts
  have := S.one_le_size
  have hg0 : gapRun ≠ 0 := by linarith
  have hw : wave r (-((r : ℝ) / 2)) = 0 ∧ wave r ((r : ℝ) / 2) = 0 := by
    constructor
    · rw [wave, neg_add_cancel, Int.fract_zero, zero_sub, tooth_half.2]
    · rw [wave, add_halves, Int.fract_natCast, zero_sub, tooth_half.2]
  have hl : leftRamp r (-((r : ℝ) / 2)) = 1 ∧ rightRamp r (-((r : ℝ) / 2)) = 0 ∧
      leftRamp r ((r : ℝ) / 2) = 0 ∧ rightRamp r ((r : ℝ) / 2) = 1 := by
    refine ⟨?_, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), ?_⟩
    · rw [leftRamp, sub_neg_eq_add, sub_add_cancel, div_self hg0, max_eq_right zero_le_one]
    · rw [rightRamp, sub_sub_cancel, div_self hg0, max_eq_right zero_le_one]
  constructor <;> refine Complex.ext ?_ ?_ <;> simp [chain, hw, hl]

theorem re_chain_mem {x : ℝ} (hx : x ∈ span r) :
    S.left.re ≤ (S.chain x).re ∧ (S.chain x).re ≤ S.right.re := by
  have h : ∀ {x y : ℝ}, x ≤ y → (S.chain x).re ≤ (S.chain y).re := fun {x y} h => by
    obtain ⟨hl, hr⟩ := ramp_mono r h
    have a := mul_nonneg (sub_nonneg.2 hl) (show 0 ≤ -(S.left.re + r / 2) by linarith [S.left_re])
    have b := mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 S.right_re)
    simp only [chain]
    linarith
  exact ⟨S.chain_ends.1 ▸ h hx.1, S.chain_ends.2 ▸ h hx.2⟩

theorem abs_im_chain {x : ℝ} (hx : x ∈ span r) : |(S.chain x).im| ≤ 3 := by
  obtain ⟨-, -, hs, hs', hg, -⟩ := slit_consts
  have hl : |leftRamp r x| ≤ 1 := by
    rw [abs_of_nonneg (a := leftRamp r x) (le_max_left _ _)]
    exact max_le zero_le_one ((div_le_one (by linarith)).2 (by linarith [hx.1]))
  have hr : |rightRamp r x| ≤ 1 := by
    rw [abs_of_nonneg (a := rightRamp r x) (le_max_left _ _)]
    exact max_le zero_le_one ((div_le_one (by linarith)).2 (by linarith [hx.2]))
  have hw : |wave r x| ≤ 1 := by
    have h := abs_tooth_sub_le (Int.fract (x + (r : ℝ) / 2) - 1 / 2) (-(1 / 2))
    rw [tooth_half.2, sub_zero, sub_neg_eq_add, sub_add_cancel,
      abs_of_nonneg (a := Int.fract (x + (r : ℝ) / 2)) (Int.fract_nonneg _)] at h
    exact h.trans (by nlinarith [Int.fract_lt_one (x + (r : ℝ) / 2),
      Int.fract_nonneg (x + (r : ℝ) / 2)])
  have a := mul_le_mul hl S.left_im (abs_nonneg _) zero_le_one
  have b := mul_le_mul hr S.right_im (abs_nonneg _) zero_le_one
  rw [← abs_mul] at a b
  simp only [chain]
  exact (abs_add_three _ _ _).trans (by linarith)

/-- **The lines to the poles are steep.** -/
theorem steep {x : ℝ} (hx : x ∈ span r) (b : Bool) :
    3 * |S.mid - (S.chain x).re| < cond b 1 (-1) * ((S.pole b).im - (S.chain x).im) ∧
      0 < S.height - (S.chain x).im ∧ 0 < S.height + (S.chain x).im := by
  have := S.le_height
  obtain ⟨a, a'⟩ := abs_le.1 (S.abs_im_chain hx)
  obtain ⟨c, c'⟩ := S.re_chain_mem hx
  have h : |S.mid - (S.chain x).re| ≤ |S.mid| + |S.left.re| + |S.right.re| := by
    rw [abs_le]
    have := le_abs_self S.mid
    have := neg_abs_le S.mid
    have := le_abs_self S.right.re
    have := neg_abs_le S.left.re
    have := abs_nonneg S.left.re
    have := abs_nonneg S.right.re
    constructor <;> linarith
  have := abs_nonneg S.mid
  have := abs_nonneg S.left.re
  have := abs_nonneg S.right.re
  refine ⟨?_, by linarith, by linarith⟩
  cases b <;> simp [pole] <;> linarith

/-- **The cones meet only in the chain**, and each sends its last level to the pole. -/
theorem cone_eq_cone_iff {b b' : Bool} {t t' x x' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hx : x ∈ span r) (hx' : x' ∈ span r) :
    S.cone b t x = S.cone b' t' x' ↔
      (t = 1 ∧ t' = 1 ∧ b = b') ∨ (t = t' ∧ x = x' ∧ (t = 0 ∨ b = b')) := by
  refine ⟨fun e => ?_, ?_⟩
  swap
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩) <;> simp [cone]
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  rw [(S.re_cone b t x).1, (S.re_cone b' t' x').1] at er
  rw [(S.re_cone b t x).2, (S.re_cone b' t' x').2] at ei
  set c := S.chain x with hc
  set c' := S.chain x' with hc'
  have hcc := (S.chain_sub (x := x') (y := x)).2
  rw [← hc, ← hc'] at hcc
  obtain ⟨h₁, -⟩ := S.steep hx b
  obtain ⟨h₂, -⟩ := S.steep hx' b'
  rw [← hc] at h₁
  rw [← hc'] at h₂
  simp only [pole] at h₁ h₂
  by_cases hb : b = b'
  · subst hb
    rcases ht'.2.lt_or_eq with hlt | h1
    · have er' : (1 - t') * (c'.re - c.re) = (t - t') * (S.mid - c.re) := by
        linear_combination -er
      have ei' : (1 - t') * (c'.im - c.im) = (t - t') * (cond b S.height (-S.height) - c.im) := by
        linear_combination -ei
      have key := mul_le_mul_of_nonneg_left hcc (sub_nonneg.2 ht'.2)
      rw [← abs_of_nonneg (sub_nonneg.2 ht'.2), ← abs_mul, mul_left_comm, ← abs_mul, er', ei',
        abs_mul, abs_mul] at key
      have hst : 3 * |S.mid - c.re| < |cond b S.height (-S.height) - c.im| := by
        refine h₁.trans_le ?_
        cases b
        · simpa [cond_false] using neg_le_abs (-S.height - c.im)
        · simpa using le_abs_self (S.height - c.im)
      have htt : t = t' := by
        by_contra hne
        have := abs_pos.2 (sub_ne_zero.2 hne)
        nlinarith
      subst htt
      rw [sub_self, zero_mul, mul_eq_zero] at er' ei'
      have e₁ := er'.resolve_left (by linarith)
      have e₂ := ei'.resolve_left (by linarith)
      exact Or.inr ⟨rfl, (S.chain_injective (Complex.ext (by linarith) (by linarith))).symm,
        Or.inr rfl⟩
    · subst h1
      simp only [sub_self, zero_mul, zero_add, one_mul] at ei
      refine Or.inl ⟨?_, rfl, rfl⟩
      by_contra hne
      have h0 : cond b S.height (-S.height) - c.im = 0 := by
        have : (1 - t) * (cond b S.height (-S.height) - c.im) = 0 := by linear_combination -ei
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))
      rw [h0, mul_zero] at h₁
      linarith [abs_nonneg (S.mid - c.re)]
  · have er' : c'.re - c.re = t * (S.mid - c.re) - t' * (S.mid - c'.re) := by
      linear_combination -er
    have habs : |c'.re - c.re| ≤ t * |S.mid - c.re| + t' * |S.mid - c'.re| := by
      rw [er']
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg ht'.1]
    obtain ⟨ei', eb⟩ : cond b 1 (-1) * (c'.im - c.im) =
        t * (cond b 1 (-1) * (cond b S.height (-S.height) - c.im)) +
          t' * (cond b' 1 (-1) * (cond b' S.height (-S.height) - c'.im)) ∧
        cond b 1 (-1) * (c'.im - c.im) ≤ |c'.im - c.im| := by
      refine ⟨?_, ?_⟩
      · cases b <;> cases b' <;> simp at hb ei ⊢ <;> linarith
      · cases b
        · simpa using neg_le_abs (c'.im - c.im)
        · simpa using le_abs_self (c'.im - c.im)
    have hz : t = 0 ∧ t' = 0 := by
      have u₁ := mul_nonneg ht.1 (sub_nonneg.2 h₁.le)
      have u₂ := mul_nonneg ht'.1 (sub_nonneg.2 h₂.le)
      have hsum : t * (cond b 1 (-1) * (cond b S.height (-S.height) - c.im) - 3 * |S.mid - c.re|) +
          t' * (cond b' 1 (-1) * (cond b' S.height (-S.height) - c'.im) - 3 * |S.mid - c'.re|) ≤
            0 := by nlinarith
      constructor <;> by_contra hne
      · nlinarith [mul_pos (ht.1.lt_of_ne' hne) (sub_pos.2 h₁)]
      · nlinarith [mul_pos (ht'.1.lt_of_ne' hne) (sub_pos.2 h₂)]
    obtain ⟨rfl, rfl⟩ := hz
    refine Or.inr ⟨rfl, ?_, Or.inl rfl⟩
    refine S.chain_injective ?_
    simpa [cone] using e

/-- The signed part of a broken line beside the one along its ends. -/
theorem sideForm_sub_one (X : ℂ) (M P : ℝ) (hX : X.re ≠ 0) (v : ℂ) :
    (sideForm X M P v - 1) * X.re = v.re - X.re - (M - X.re) *
      (max (v.im - X.im / X.re * v.re) 0 / (P - X.im / X.re * M) +
        max (-(v.im - X.im / X.re * v.re)) 0 / (P + X.im / X.re * M)) := by
  rw [sideForm]
  field_simp
  ring

/-- One of the two breaks, and its abscissa on the chain. -/
def IsEnd (X : ℂ) (x : ℝ) : Prop :=
  (X = S.left ∧ x = -((r : ℝ) / 2)) ∨ (X = S.right ∧ x = r / 2)

theorem end_facts {X : ℂ} {x : ℝ} (h : S.IsEnd X x) :
    x ∈ span r ∧ S.chain x = X ∧ X.re ≠ 0 ∧ |X.im / X.re| ≤ 1 ∧
      8 * |S.mid - X.re| + 1 < S.height - |X.im / X.re * S.mid| := by
  have hr := S.one_le_size
  have hh := S.le_height
  have := abs_nonneg S.mid
  have := abs_nonneg S.left.re
  have := abs_nonneg S.right.re
  have key : ∀ X : ℂ, 1 / 2 ≤ |X.re| → |X.re| ≤ |S.left.re| + |S.right.re| → |X.im| ≤ 1 / 2 →
      X.re ≠ 0 ∧ |X.im / X.re| ≤ 1 ∧
        8 * |S.mid - X.re| + 1 < S.height - |X.im / X.re * S.mid| := fun X a b c => by
    have h1 : |X.im / X.re| ≤ 1 := by
      rw [abs_div, div_le_one (by linarith)]
      linarith
    refine ⟨fun e => by rw [e, abs_zero] at a; linarith, h1, ?_⟩
    rw [abs_mul]
    have := abs_sub S.mid X.re
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg S.mid)
    linarith
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨le_rfl, by linarith⟩, S.chain_ends.1, key _
      (le_trans (by linarith [S.left_re]) (neg_le_abs _)) (by linarith) S.left_im⟩
  · exact ⟨⟨by linarith, le_rfl⟩, S.chain_ends.2, key _
      (le_trans (by linarith [S.right_re]) (le_abs_self _)) (by linarith) S.right_im⟩

/-- **A point of a cone beside a broken line**, by the side of its point of the chain. -/
theorem abs_side_cone_sub {X : ℂ} {xe : ℝ} (h : S.IsEnd X xe) (b : Bool) {t x : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |(sideForm X S.mid S.height (S.cone b t x) - 1) * X.re - (1 - t) * ((S.chain x).re - X.re)| ≤
      (1 - t) * |(S.chain x).re - X.re| / 2 := by
  obtain ⟨-, hXc, hX, hσ, hd⟩ := S.end_facts h
  rw [sideForm_sub_one _ _ _ hX]
  set A := X.re with hA
  set σ := X.im / A with hσdef
  set c := S.chain x with hc
  set α := S.height - σ * S.mid
  set β := S.height + σ * S.mid
  set δ := S.height - |σ * S.mid|
  have hα : δ ≤ α := by linarith [le_abs_self (σ * S.mid)]
  have hβ : δ ≤ β := by linarith [neg_abs_le (σ * S.mid)]
  have hδ : 0 < δ := by linarith [abs_nonneg (S.mid - A)]
  have hσA : σ * A = X.im := div_mul_cancel₀ _ hX
  set e := (1 - t) * (c.im - σ * c.re) + t * cond b α (-β) with he
  have hez : (S.cone b t x).im - σ * (S.cone b t x).re = e := by
    rw [he, (S.re_cone b t x).1, (S.re_cone b t x).2]
    cases b <;> simp [α, β, hc] <;> ring
  rw [hez]
  have hN : max (t * cond b α (-β)) 0 / α + max (-(t * cond b α (-β))) 0 / β = t := by
    cases b
    · simp only [cond_false, mul_neg, neg_neg]
      rw [max_eq_right (neg_nonpos.2 (mul_nonneg ht.1 (by linarith))),
        max_eq_left (mul_nonneg ht.1 (by linarith)), zero_div, zero_add, mul_div_assoc,
        div_self (by linarith), mul_one]
    · simp only [cond_true]
      rw [max_eq_left (mul_nonneg ht.1 (by linarith)),
        max_eq_right (neg_nonpos.2 (mul_nonneg ht.1 (by linarith))), zero_div, add_zero,
        mul_div_assoc, div_self (by linarith), mul_one]
  have hLip := Segment.abs_bracket_sub hδ hα hβ e (t * cond b α (-β))
  rw [hN, he, add_sub_cancel_right, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2)] at hLip
  rw [← he] at hLip
  set N := max e 0 / α + max (-e) 0 / β
  have hcA : |c.im - σ * c.re| ≤ 4 * |c.re - A| := by
    have h3 := (S.chain_sub (x := x) (y := xe)).2
    rw [hXc, ← hc, ← hA] at h3
    rw [show c.im - σ * c.re = c.im - X.im - σ * (c.re - A) by rw [← hσA]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hσ (abs_nonneg (c.re - A))]
  rw [(S.re_cone b t x).1, ← hc, show (1 - t) * c.re + t * S.mid - A - (S.mid - A) * N -
    (1 - t) * (c.re - A) = -((S.mid - A) * (N - t)) by ring, abs_neg, abs_mul]
  refine (mul_le_mul_of_nonneg_left hLip (abs_nonneg _)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ hδ]
  have h₁ := mul_le_mul_of_nonneg_left hcA (sub_nonneg.2 ht.2)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (S.mid - A))
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (abs_nonneg (c.re - A)))
    (show 0 ≤ δ - 8 * |S.mid - A| by linarith)]

/-- At one height a broken line is crossed once, from its left to its right. -/
theorem side_strictMono {X : ℂ} {xe : ℝ} (h : S.IsEnd X xe) {u v : ℂ} (hi : u.im = v.im)
    (hr : u.re < v.re) :
    (sideForm X S.mid S.height u - 1) * X.re < (sideForm X S.mid S.height v - 1) * X.re := by
  obtain ⟨-, -, hX, hσ, hd⟩ := S.end_facts h
  rw [sideForm_sub_one _ _ _ hX, sideForm_sub_one _ _ _ hX, hi]
  set σ := X.im / X.re
  have hδ : 0 < S.height - |σ * S.mid| := by linarith [abs_nonneg (S.mid - X.re)]
  have hLip := Segment.abs_bracket_sub hδ (α := S.height - σ * S.mid) (β := S.height + σ * S.mid)
    (by linarith [le_abs_self (σ * S.mid)]) (by linarith [neg_abs_le (σ * S.mid)])
    (v.im - σ * v.re) (v.im - σ * u.re)
  rw [show v.im - σ * v.re - (v.im - σ * u.re) = σ * (u.re - v.re) by ring, abs_mul,
    abs_of_neg (sub_neg.2 hr), le_div_iff₀ hδ] at hLip
  generalize max (v.im - σ * v.re) 0 / (S.height - σ * S.mid) +
    max (-(v.im - σ * v.re)) 0 / (S.height + σ * S.mid) = N at *
  generalize max (v.im - σ * u.re) 0 / (S.height - σ * S.mid) +
    max (-(v.im - σ * u.re)) 0 / (S.height + σ * S.mid) = N' at *
  have h₁ : |S.mid - X.re| * |N - N'| * (S.height - |σ * S.mid|) ≤
      |S.mid - X.re| * (v.re - u.re) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hLip.trans (mul_le_of_le_one_left (by linarith) hσ)).trans_eq (neg_sub _ _)) (abs_nonneg _)
  have h₂ : |S.mid - X.re| * |N - N'| < v.re - u.re := by
    by_contra hle
    push Not at hle
    nlinarith [mul_le_mul_of_nonneg_right hle hδ.le]
  have h₃ := (le_abs_self ((S.mid - X.re) * (N - N'))).trans_eq (abs_mul _ _)
  linarith

/-- The larger of the forms of the two broken lines. -/
def gauge (v : ℂ) : ℝ :=
  max (sideForm S.left S.mid S.height v) (sideForm S.right S.mid S.height v)

theorem gauge_le_iff (v : ℂ) :
    (S.gauge v ≤ 1 ↔ 0 ≤ (sideForm S.left S.mid S.height v - 1) * S.left.re ∧
      (sideForm S.right S.mid S.height v - 1) * S.right.re ≤ 0) ∧
    (S.gauge v < 1 ↔ 0 < (sideForm S.left S.mid S.height v - 1) * S.left.re ∧
      (sideForm S.right S.mid S.height v - 1) * S.right.re < 0) := by
  have hr := S.one_le_size
  have hl := S.left_re
  have hr' := S.right_re
  have a : S.left.re < 0 := by linarith
  have b : 0 < S.right.re := by linarith
  simp only [gauge, max_le_iff, max_lt_iff]
  generalize sideForm S.left S.mid S.height v = p
  generalize sideForm S.right S.mid S.height v = q
  constructor <;> constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

/-- **The cones lie in the unit**, on its edge only at the poles and the two breaks. -/
theorem gauge_cone (b : Bool) {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ span r) :
    S.gauge (S.cone b t x) ≤ 1 ∧
      (S.gauge (S.cone b t x) = 1 ↔ t = 1 ∨ x = -((r : ℝ) / 2) ∨ x = r / 2) := by
  obtain ⟨e₁, e₂⟩ := S.gauge_le_iff (S.cone b t x)
  obtain ⟨hc₁, hc₂⟩ := S.re_chain_mem hx
  have hL := abs_le.1 (S.abs_side_cone_sub (Or.inl ⟨rfl, rfl⟩) b (x := x) ht)
  have hR := abs_le.1 (S.abs_side_cone_sub (Or.inr ⟨rfl, rfl⟩) b (x := x) ht)
  rw [abs_of_nonneg (sub_nonneg.2 hc₁)] at hL
  rw [abs_of_nonpos (sub_nonpos.2 hc₂)] at hR
  have a := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hc₁)
  have b' := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hc₂)
  have hle : S.gauge (S.cone b t x) ≤ 1 := e₁.2 ⟨by linarith, by linarith⟩
  refine ⟨hle, fun he => ?_, fun he => hle.eq_or_lt.resolve_right fun hlt => ?_⟩
  · by_contra hne
    push Not at hne
    obtain ⟨h₁, h₂, h₃⟩ := hne
    have ht' : 0 < 1 - t := sub_pos.2 (ht.2.lt_of_ne h₁)
    have n₁ : S.left.re < (S.chain x).re := hc₁.lt_of_ne fun e => h₂ <| by
      have := (S.chain_sub (x := x) (y := -((r : ℝ) / 2))).1
      rw [S.chain_ends.1, ← e, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at this
      exact this
    have n₂ : (S.chain x).re < S.right.re := hc₂.lt_of_ne fun e => h₃ <| by
      have := (S.chain_sub (x := x) (y := (r : ℝ) / 2)).1
      rw [S.chain_ends.2, e, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at this
      exact this
    exact (e₂.2 ⟨by nlinarith [mul_pos ht' (sub_pos.2 n₁)],
      by nlinarith [mul_pos ht' (sub_pos.2 n₂)]⟩).ne he
  · obtain ⟨h₁, h₂⟩ := e₂.1 hlt
    rcases he with rfl | rfl | rfl
    · simp only [sub_self, zero_mul] at hL
      linarith
    · rw [S.chain_ends.1, sub_self, mul_zero] at hL
      linarith
    · rw [S.chain_ends.2, sub_self, mul_zero] at hR
      linarith

/-- The abscissa at the height `y` of the broken line through a point of the chain. -/
def ray (y x : ℝ) : ℝ :=
  (S.chain x).re + (S.mid - (S.chain x).re) *
    (max (y - (S.chain x).im) 0 / (S.height - (S.chain x).im) +
      max (-(y - (S.chain x).im)) 0 / (S.height + (S.chain x).im))

/-- Each height between the poles is reached over each point of the chain. -/
theorem exists_cone_eq_ray {x y : ℝ} (hx : x ∈ span r) (hy : |y| ≤ S.height) :
    ∃ b, ∃ t ∈ Icc (0 : ℝ) 1, S.cone b t x = ⟨S.ray y x, y⟩ := by
  obtain ⟨-, h₁, h₂⟩ := S.steep hx true
  obtain ⟨a, b⟩ := abs_le.1 hy
  unfold ray
  rcases le_total (S.chain x).im y with h | h
  · refine ⟨true, (y - (S.chain x).im) / (S.height - (S.chain x).im),
      ⟨div_nonneg (by linarith) h₁.le, (div_le_one h₁).2 (by linarith)⟩, ?_⟩
    rw [max_eq_left (sub_nonneg.2 h), max_eq_right (neg_nonpos.2 (sub_nonneg.2 h)), zero_div,
      add_zero]
    refine Complex.ext ((S.re_cone _ _ _).1.trans ?_) ((S.re_cone _ _ _).2.trans ?_) <;>
      simp only [cond_true] <;> field_simp <;> ring
  · refine ⟨false, ((S.chain x).im - y) / (S.height + (S.chain x).im),
      ⟨div_nonneg (by linarith) h₂.le, (div_le_one h₂).2 (by linarith)⟩, ?_⟩
    rw [max_eq_right (sub_nonpos.2 h), max_eq_left (neg_nonneg.2 (sub_nonpos.2 h)), zero_div,
      zero_add, neg_sub]
    refine Complex.ext ((S.re_cone _ _ _).1.trans ?_) ((S.re_cone _ _ _).2.trans ?_) <;>
      simp only [cond_false] <;> field_simp <;> ring

theorem side_ray {X : ℂ} {xe : ℝ} (h : S.IsEnd X xe) {y : ℝ} (hy : |y| ≤ S.height) :
    (sideForm X S.mid S.height ⟨S.ray y xe, y⟩ - 1) * X.re = 0 := by
  obtain ⟨hx, hc, -⟩ := S.end_facts h
  obtain ⟨b, t, ht, e⟩ := S.exists_cone_eq_ray hx hy
  have := S.abs_side_cone_sub h b (x := xe) ht
  rw [e, hc, sub_self, abs_zero, mul_zero, zero_div, sub_zero, abs_nonpos_iff] at this
  exact this

theorem ray_le_of_gauge_le {v : ℂ} (hv : S.gauge v ≤ 1) (hy : |v.im| ≤ S.height) :
    S.ray v.im (-((r : ℝ) / 2)) ≤ v.re ∧ v.re ≤ S.ray v.im (r / 2) := by
  obtain ⟨h₁, h₂⟩ := (S.gauge_le_iff v).1.1 hv
  constructor <;> by_contra hlt <;> push Not at hlt
  · have := S.side_strictMono (X := S.left) (Or.inl ⟨rfl, rfl⟩) (u := v)
      (v := ⟨S.ray v.im (-((r : ℝ) / 2)), v.im⟩) rfl hlt
    rw [S.side_ray (Or.inl ⟨rfl, rfl⟩) hy] at this
    linarith
  · have := S.side_strictMono (X := S.right) (Or.inr ⟨rfl, rfl⟩)
      (u := ⟨S.ray v.im (r / 2), v.im⟩) (v := v) rfl hlt
    rw [S.side_ray (Or.inr ⟨rfl, rfl⟩) hy] at this
    linarith

theorem continuous_chain : Continuous S.chain := by
  have hw := continuous_wave r
  have e : S.chain = fun x => Complex.equivRealProdCLM.symm
      (x + leftRamp r x * (S.left.re + r / 2) + rightRamp r x * (S.right.re - r / 2),
        wave r x + leftRamp r x * S.left.im + rightRamp r x * S.right.im) := rfl
  rw [e]
  unfold leftRamp rightRamp
  fun_prop

theorem gauge_smul {t : ℝ} (ht : 0 ≤ t) (v : ℂ) : S.gauge (t • v) = t * S.gauge v := by
  simp only [gauge, sideForm_smul _ _ _ ht, mul_max_of_nonneg _ _ ht]

theorem abs_im_le_height {v : ℂ} (hv : S.gauge v ≤ 1) : |v.im| ≤ S.height := by
  by_contra hlt
  push Not at hlt
  have hr := S.one_le_size
  have hh : 0 < S.height := by
    linarith [S.le_height, abs_nonneg S.mid, abs_nonneg S.left.re, abs_nonneg S.right.re]
  set l := S.height / |v.im|
  have hv0 : 0 < |v.im| := hh.trans hlt
  have hl : 0 ≤ l := by positivity
  have hl1 : l < 1 := (div_lt_one hv0).2 hlt
  have hlt1 : S.gauge (l • v) < 1 := by
    rw [S.gauge_smul hl]
    nlinarith
  set u := l • v
  have hu : |u.im| = S.height := by
    simp [u, abs_mul, abs_of_nonneg hl, l, hv0.ne']
  have hx : (-((r : ℝ) / 2)) ∈ span r := ⟨le_rfl, by linarith⟩
  obtain ⟨a, b⟩ := S.ray_le_of_gauge_le hlt1.le hu.le
  have hray : ∀ x ∈ span r, S.ray u.im x = S.mid := fun x hx => by
    obtain ⟨-, h₁, h₂⟩ := S.steep hx true
    unfold ray
    rcases abs_choice u.im with e | e <;> rw [e] at hu
    · rw [hu, max_eq_left h₁.le, max_eq_right (by linarith), zero_div, add_zero, div_self h₁.ne']
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_div, zero_add,
        show -(u.im - (S.chain x).im) = S.height + (S.chain x).im by linarith, div_self h₂.ne']
      ring
  have hre : u.re = S.mid := le_antisymm (b.trans_eq (hray _ ⟨by linarith, le_rfl⟩))
    ((hray _ hx).symm.trans_le a)
  have := S.side_ray (Or.inl ⟨rfl, rfl⟩) hu.le
  rw [hray _ hx, show (⟨S.mid, u.im⟩ : ℂ) = u from Complex.ext hre.symm rfl] at this
  linarith [((S.gauge_le_iff u).2.1 hlt1).1]

/-- **The cones fill the unit.** -/
theorem exists_cone_eq {v : ℂ} (hv : S.gauge v ≤ 1) :
    ∃ b, ∃ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ span r, S.cone b t x = v := by
  have hr := S.one_le_size
  have hy := S.abs_im_le_height hv
  have hc : ContinuousOn (S.ray v.im) (span r) := by
    have hre := (Complex.continuous_re.comp S.continuous_chain).continuousOn (s := span r)
    have him := (Complex.continuous_im.comp S.continuous_chain).continuousOn (s := span r)
    unfold ray
    refine hre.add ((continuousOn_const.sub hre).mul (ContinuousOn.add ?_ ?_))
    · refine (ContinuousOn.sup (continuousOn_const.sub him) continuousOn_const).div
        (continuousOn_const.sub him) fun x hx => ?_
      exact (S.steep hx true).2.1.ne'
    refine (ContinuousOn.sup (continuousOn_const.sub him).neg continuousOn_const).div
      (continuousOn_const.add him) fun x hx => ?_
    exact (S.steep hx true).2.2.ne'
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc (by linarith) hc (S.ray_le_of_gauge_le hv hy)
  obtain ⟨b, t, ht, e'⟩ := S.exists_cone_eq_ray hx hy
  exact ⟨b, t, ht, x, hx, by rw [e', e, Complex.eta]⟩

theorem abs_re_cone_le (b : Bool) {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ span r) :
    |(S.cone b t x).re| ≤ |S.mid| + |S.left.re| + |S.right.re| := by
  obtain ⟨h₁, h₂⟩ := S.re_chain_mem hx
  have hc : |(S.chain x).re| ≤ |S.left.re| + |S.right.re| := abs_le.2
    ⟨by linarith [neg_abs_le S.left.re, abs_nonneg S.right.re],
      by linarith [le_abs_self S.right.re, abs_nonneg S.left.re]⟩
  rw [(S.re_cone b t x).1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2)]
  nlinarith [ht.1, ht.2, abs_nonneg S.mid, abs_nonneg S.left.re, abs_nonneg S.right.re,
    abs_nonneg (S.chain x).re]

/-- The unit of the two forms is a star about the middle of the slots. -/
theorem isSize_gauge : IsSize S.gauge where
  continuous := (continuous_sideForm _ _ _).max (continuous_sideForm _ _ _)
  smul _ ht v := S.gauge_smul ht v
  pos v hv := by
    by_contra hle
    push Not at hle
    set B := |S.mid| + |S.left.re| + |S.right.re| + |S.height| + 1
    have hn : 0 < |v.re| + |v.im| := by
      rcases ne_or_eq v.re 0 with h | h
      · exact add_pos_of_pos_of_nonneg (abs_pos.2 h) (abs_nonneg _)
      · exact add_pos_of_nonneg_of_pos (abs_nonneg _)
          (abs_pos.2 fun h' => hv (Complex.ext h h'))
    set l := 2 * B / (|v.re| + |v.im|)
    have hl : 0 ≤ l := by positivity
    have hu : S.gauge (l • v) ≤ 1 := by
      rw [S.gauge_smul hl]
      nlinarith
    obtain ⟨b, t, ht, x, hx, e⟩ := S.exists_cone_eq hu
    have h₁ := S.abs_re_cone_le b ht hx
    have h₂ := S.abs_im_le_height hu
    rw [e] at h₁
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hl] at h₁ h₂
    have hB : l * (|v.re| + |v.im|) = 2 * B := div_mul_cancel₀ _ hn.ne'
    have : |S.mid| + |S.left.re| + |S.right.re| + S.height < 2 * B := by
      linarith [le_abs_self S.height, abs_nonneg S.mid, abs_nonneg S.left.re,
        abs_nonneg S.right.re, abs_nonneg S.height]
    linarith

/-- The rectangle about the slots is strictly inside. -/
theorem gauge_lt_one_of_rect {v : ℂ} (hx : |v.re| ≤ (r : ℝ) / 2 - 1 / 8) (hy : |v.im| ≤ 1 / 8) :
    S.gauge v < 1 := by
  have hr := S.one_le_size
  have := S.le_height
  have := abs_nonneg S.mid
  have := abs_nonneg S.left.re
  have := abs_nonneg S.right.re
  obtain ⟨a, b⟩ := abs_le.1 hx
  have key : ∀ {X : ℂ} {xe : ℝ}, S.IsEnd X xe → |X.im| ≤ 1 / 2 →
      |S.mid - X.re| ≤ |S.mid| + |S.left.re| + |S.right.re| → |S.ray v.im xe - X.re| < 1 / 8 := by
    intro X xe h hi hM
    obtain ⟨hxe, hc, -⟩ := S.end_facts h
    obtain ⟨p, q⟩ := abs_le.1 hi
    obtain ⟨p', q'⟩ := abs_le.1 hy
    have hh : 0 < S.height - 1 / 2 := by linarith
    rw [ray, hc, add_sub_cancel_left, abs_mul]
    have hN : |max (v.im - X.im) 0 / (S.height - X.im) + max (-(v.im - X.im)) 0 /
        (S.height + X.im)| ≤ 5 / 8 / (S.height - 1 / 2) := by
      rcases le_total X.im v.im with l | l
      · rw [max_eq_left (sub_nonneg.2 l), max_eq_right (neg_nonpos.2 (sub_nonneg.2 l)), zero_div,
          add_zero, abs_of_nonneg (div_nonneg (sub_nonneg.2 l) (by linarith))]
        exact div_le_div₀ (by norm_num) (by linarith) hh (by linarith)
      · rw [max_eq_right (sub_nonpos.2 l), max_eq_left (neg_nonneg.2 (sub_nonpos.2 l)), zero_div,
          zero_add, abs_of_nonneg (div_nonneg (neg_nonneg.2 (sub_nonpos.2 l)) (by linarith))]
        exact div_le_div₀ (by norm_num) (by linarith) hh (by linarith)
    refine (mul_le_mul hM hN (abs_nonneg _) (by positivity)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hh]
    linarith
  refine (S.gauge_le_iff v).2.2 ⟨?_, ?_⟩
  · have hlt := (abs_lt.1 (key (Or.inl ⟨rfl, rfl⟩) S.left_im
      (by linarith [abs_sub S.mid S.left.re]))).2
    have := S.side_strictMono (X := S.left) (Or.inl ⟨rfl, rfl⟩)
      (u := ⟨S.ray v.im (-((r : ℝ) / 2)), v.im⟩) (v := v) rfl
      (show S.ray v.im (-((r : ℝ) / 2)) < v.re by linarith [S.left_re])
    rw [S.side_ray (Or.inl ⟨rfl, rfl⟩) (by linarith)] at this
    exact this
  · have hlt := (abs_lt.1 (key (Or.inr ⟨rfl, rfl⟩) S.right_im
      (by linarith [abs_sub S.mid S.right.re]))).1
    have := S.side_strictMono (X := S.right) (Or.inr ⟨rfl, rfl⟩) (u := v)
      (v := ⟨S.ray v.im (r / 2), v.im⟩) rfl
      (show v.re < S.ray v.im (r / 2) by linarith [S.right_re])
    rw [S.side_ray (Or.inr ⟨rfl, rfl⟩) (by linarith)] at this
    exact this

/-- The chain is straight from the middle before a slot to the slot, and from the slot on. -/
theorem chain_slit {j : ℕ} (hj : j < r) {d : ℝ} (hd : |d| ≤ slitReach) :
    S.chain (j + 1 / 2 + d - r / 2) = ⟨j + 1 / 2 + d - r / 2, slitRise * d⟩ := by
  obtain ⟨h₀, h₁, -, -, hg, -, -, hsum⟩ := slit_consts
  obtain ⟨a, b⟩ := abs_le.1 hd
  have hjr : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hl : leftRamp r (j + 1 / 2 + d - r / 2) = 0 :=
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hr : rightRamp r (j + 1 / 2 + d - r / 2) = 0 :=
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [chain, hl, hr, wave_add r j (hd.trans (by linarith)), tooth_of_abs_le hd]
  simp

/-- The chain is straight from the middle before a slot to its slit. -/
theorem chain_before {j : ℕ} (hj : j < r) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    S.chain (j + θ * gapRun - r / 2) =
      (1 - θ) • S.chain (j - r / 2) + θ • S.chain (j + gapRun - r / 2) := by
  obtain ⟨h₀, -, -, -, hg, -, -, hsum⟩ := slit_consts
  have hjr : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
  have hw : ∀ φ ∈ Icc (0 : ℝ) 1, wave r (j + φ * gapRun - r / 2) =
      -(slitRise * slitReach / gapRun * (φ * gapRun)) ∧
      rightRamp r (j + φ * gapRun - r / 2) = 0 ∧
      leftRamp r (j + φ * gapRun - r / 2) = if j = 0 then 1 - φ else 0 := by
    intro φ hφ
    have hφg : φ * gapRun ≤ gapRun := mul_le_of_le_one_left (by linarith) hφ.2
    have hφ0 : 0 ≤ φ * gapRun := mul_nonneg hφ.1 (by linarith)
    refine ⟨?_, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), ?_⟩
    · have := (tooth_of_le (d := φ * gapRun - 1 / 2) (by linarith) (by linarith)).1
      rw [show (j : ℝ) + φ * gapRun - r / 2 = j + 1 / 2 + (φ * gapRun - 1 / 2) - r / 2 by ring,
        wave_add r j (abs_le.2 ⟨by linarith, by linarith⟩), this]
      ring
    · rw [leftRamp]
      split_ifs with h
      · subst h
        rw [Nat.cast_zero, max_eq_right (div_nonneg (by linarith) (by linarith))]
        field_simp
        ring
      · have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
        exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  obtain ⟨u, u', u''⟩ := hw θ hθ
  obtain ⟨v, v', v''⟩ := hw 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨z, z', z''⟩ := hw 1 ⟨zero_le_one, le_rfl⟩
  simp only [zero_mul, add_zero, one_mul] at v v' v'' z z' z''
  refine Complex.ext ?_ ?_ <;> simp only [chain, u, u', u'', v, v', v'', z, z', z''] <;>
    simp <;> (try split_ifs) <;> (try simp) <;> ring

/-- The chain is straight from a slit to the middle after its slot. -/
theorem chain_after {j : ℕ} (hj : j < r) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    S.chain (j + 1 - θ * gapRun - r / 2) =
      (1 - θ) • S.chain (j + 1 - r / 2) + θ • S.chain (j + 1 - gapRun - r / 2) := by
  obtain ⟨h₀, -, -, -, hg, -, -, hsum⟩ := slit_consts
  have hjr : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hw : ∀ φ ∈ Icc (0 : ℝ) 1, wave r (j + 1 - φ * gapRun - r / 2) =
      slitRise * slitReach / gapRun * (φ * gapRun) ∧
      leftRamp r (j + 1 - φ * gapRun - r / 2) = 0 ∧
      rightRamp r (j + 1 - φ * gapRun - r / 2) = if j + 1 = r then 1 - φ else 0 := by
    intro φ hφ
    have hφg : φ * gapRun ≤ gapRun := mul_le_of_le_one_left (by linarith) hφ.2
    have hφ0 : 0 ≤ φ * gapRun := mul_nonneg hφ.1 (by linarith)
    refine ⟨?_, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), ?_⟩
    · have := (tooth_of_le (d := φ * gapRun - 1 / 2) (by linarith) (by linarith)).2
      rw [show (j : ℝ) + 1 - φ * gapRun - r / 2 = j + 1 / 2 + -(φ * gapRun - 1 / 2) - r / 2 by
        ring, wave_add r j (abs_le.2 ⟨by linarith, by linarith⟩), this]
      ring
    · rw [rightRamp]
      split_ifs with h
      · subst h
        push_cast
        rw [max_eq_right (div_nonneg (by linarith) (by linarith))]
        field_simp
        ring
      · have : (j : ℝ) + 2 ≤ r := by exact_mod_cast (show j + 2 ≤ r by omega)
        exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  obtain ⟨u, u', u''⟩ := hw θ hθ
  obtain ⟨v, v', v''⟩ := hw 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨z, z', z''⟩ := hw 1 ⟨zero_le_one, le_rfl⟩
  simp only [zero_mul, sub_zero, one_mul] at v v' v'' z z' z''
  refine Complex.ext ?_ ?_ <;> simp only [chain, u, u', u'', v, v', v'', z, z', z''] <;>
    simp <;> (try split_ifs) <;> (try simp) <;> ring

/-- The shapes between two. -/
def between (T : Shape r) (l : Icc (0 : ℝ) 1) : Shape r where
  mid := (1 - l) * S.mid + l * T.mid
  height := (1 - l) * S.height + l * T.height
  left := (1 - (l : ℝ)) • S.left + (l : ℝ) • T.left
  right := (1 - (l : ℝ)) • S.right + (l : ℝ) • T.right
  size_pos := S.size_pos
  left_re := by
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    nlinarith [S.left_re, T.left_re, l.2.1, l.2.2]
  right_re := by
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    nlinarith [S.right_re, T.right_re, l.2.1, l.2.2]
  left_im := by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    have := abs_le.1 S.left_im
    have := abs_le.1 T.left_im
    rw [abs_le]
    constructor <;> nlinarith [l.2.1, l.2.2]
  right_im := by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    have := abs_le.1 S.right_im
    have := abs_le.1 T.right_im
    rw [abs_le]
    constructor <;> nlinarith [l.2.1, l.2.2]
  le_height := by
    have key : ∀ a b : ℝ, |(1 - (l : ℝ)) * a + l * b| ≤ (1 - l) * |a| + l * |b| := fun a b => by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg l.2.1, abs_of_nonneg (sub_nonneg.2 l.2.2)]
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    have := key S.mid T.mid
    have := key S.left.re T.left.re
    have := key S.right.re T.right.re
    nlinarith [mul_le_mul_of_nonneg_left S.le_height (sub_nonneg.2 l.2.2),
      mul_le_mul_of_nonneg_left T.le_height l.2.1]

end Shape

end FieldTheoryResults.PinchCollar

end
