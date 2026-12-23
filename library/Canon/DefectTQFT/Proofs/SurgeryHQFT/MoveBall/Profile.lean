/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The height of a layer along a fibre

A lens height in `[0, 1]` and the depths below the two sides become a height between two levels:
near either side it is the level moved by a fixed multiple of the depth, and in between it is
affine in the lens height around a middle level.  It increases when the lens height and the depth
below the lower side increase and the depth below the upper side decreases.

## Main definitions

* `DefectTQFT.MoveBall.layerHeight`: the height.

## Main results

* `DefectTQFT.MoveBall.layerHeight_mem`: the height is between the levels.
* `DefectTQFT.MoveBall.layerHeight_add_le`: the height increases at a positive rate.
* `DefectTQFT.MoveBall.layerHeight_middle`, `DefectTQFT.MoveBall.layerHeight_lower`,
  `DefectTQFT.MoveBall.layerHeight_upper`: the three regimes.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

/-- The rate of the height next to the two levels. -/
def rate : ℝ :=
  1 / 50

/-- The width of the two collars in the lens height. -/
def cuff : ℝ :=
  1 / 10

/-- The rate, reduced where the levels come together. -/
def gapRate (L H : ℝ) : ℝ :=
  min rate ((H - L) / 16)

/-- The middle part of the height, around the level `m` moved into the gap. -/
def middlePart (L H m h : ℝ) : ℝ :=
  max (L + 4 * gapRate L H) (min (H - 4 * gapRate L H) m) + gapRate L H * (2 * h - 1)

/-- The weight of the collar of the lower side. -/
def cuffWeight (h : ℝ) : ℝ :=
  1 - Real.smoothTransition (h / cuff - 1)

/-- **The height between the levels `L` and `H`** at the lens height `h` and the depths `A` and
`B`, around the level `m`. -/
def layerHeight (L H m h A B : ℝ) : ℝ :=
  middlePart L H m h + cuffWeight h * (L + gapRate L H * A - middlePart L H m h) +
    cuffWeight (1 - h) * (H - gapRate L H * B - middlePart L H m h)

theorem cuffWeight_mem (h : ℝ) : cuffWeight h ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem cuffWeight_of_le {h : ℝ} (hh : h ≤ cuff) : cuffWeight h = 1 := by
  rw [cuffWeight, Real.smoothTransition.zero_of_nonpos, sub_zero]
  simp only [cuff] at hh ⊢
  linarith

theorem cuffWeight_of_ge {h : ℝ} (hh : 2 * cuff ≤ h) : cuffWeight h = 0 := by
  rw [cuffWeight, Real.smoothTransition.one_of_one_le, sub_self]
  simp only [cuff] at hh ⊢
  linarith

theorem cuffWeight_anti {h h' : ℝ} (hh : h ≤ h') : cuffWeight h' ≤ cuffWeight h :=
  sub_le_sub_left (Real.smoothTransition.monotone (by simp only [cuff]; linarith)) _

/-- The two collars are apart. -/
theorem cuffWeight_add_le (h : ℝ) : cuffWeight h + cuffWeight (1 - h) ≤ 1 := by
  rcases le_total h (1 / 2) with hh | hh
  · rw [cuffWeight_of_ge (h := 1 - h) (by simp only [cuff]; linarith), add_zero]
    exact (cuffWeight_mem h).2
  · rw [cuffWeight_of_ge (h := h) (by simp only [cuff]; linarith), zero_add]
    exact (cuffWeight_mem _).2

variable {L H m h A B : ℝ}

theorem gapRate_nonneg (hLH : L ≤ H) : 0 ≤ gapRate L H :=
  le_min (by norm_num [rate]) (by linarith)

theorem gapRate_pos (hLH : L < H) : 0 < gapRate L H :=
  lt_min (by norm_num [rate]) (by linarith)

theorem gapRate_eq (hLH : 16 * rate ≤ H - L) : gapRate L H = rate :=
  min_eq_left (by linarith)

theorem middlePart_mem (hLH : L ≤ H) (hh : h ∈ Icc (0 : ℝ) 1) :
    middlePart L H m h ∈ Icc (L + 3 * gapRate L H) (H - 3 * gapRate L H) := by
  have ha := gapRate_nonneg hLH
  have ha' : gapRate L H ≤ (H - L) / 16 := min_le_right _ _
  have h₁ := le_max_left (L + 4 * gapRate L H) (min (H - 4 * gapRate L H) m)
  have h₂ : max (L + 4 * gapRate L H) (min (H - 4 * gapRate L H) m) ≤ H - 4 * gapRate L H :=
    max_le (by linarith) (min_le_left _ _)
  constructor <;> simp only [middlePart] <;> nlinarith [hh.1, hh.2]

theorem layerHeight_mem (hLH : L ≤ H) (hh : h ∈ Icc (0 : ℝ) 1) (hA : A ∈ Icc (0 : ℝ) 2)
    (hB : B ∈ Icc (0 : ℝ) 2) : layerHeight L H m h A B ∈ Icc L H := by
  have ha := gapRate_nonneg hLH
  obtain ⟨m₀, m₁⟩ := middlePart_mem (m := m) hLH hh
  obtain ⟨u₀, -⟩ := cuffWeight_mem h
  obtain ⟨v₀, -⟩ := cuffWeight_mem (1 - h)
  have := cuffWeight_add_le h
  have := mul_nonneg ha hA.1
  have := mul_nonneg ha hB.1
  have := mul_le_mul_of_nonneg_left hA.2 ha
  have := mul_le_mul_of_nonneg_left hB.2 ha
  constructor <;> simp only [layerHeight] <;> nlinarith

theorem layerHeight_zero : layerHeight L H m 0 0 B = L := by
  rw [layerHeight, cuffWeight_of_le (by norm_num [cuff]),
    cuffWeight_of_ge (by norm_num [cuff])]
  ring

theorem layerHeight_one : layerHeight L H m 1 A 0 = H := by
  rw [layerHeight, cuffWeight_of_ge (by norm_num [cuff]),
    cuffWeight_of_le (by norm_num [cuff])]
  ring

/-- **The height increases**: at least at the least rate of its three parts. -/
theorem layerHeight_add_le (hLH : L ≤ H) {h' A' B' d : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (hh' : h ≤ h')
    (hA : A ≤ 2) (hB : B ≤ 2) (hd : d ≤ 2 * (h' - h)) (hdA : d ≤ A' - A) (hdB : d ≤ B - B') :
    layerHeight L H m h A B + gapRate L H * d ≤ layerHeight L H m h' A' B' := by
  have ha := gapRate_nonneg hLH
  obtain ⟨m₀, m₁⟩ := middlePart_mem (m := m) hLH hh
  have hA' := mul_le_mul_of_nonneg_left hA ha
  have hB' := mul_le_mul_of_nonneg_left hB ha
  obtain ⟨u₀, -⟩ := cuffWeight_mem h'
  obtain ⟨v₀, -⟩ := cuffWeight_mem (1 - h')
  have hu := cuffWeight_anti hh'
  have hv := cuffWeight_anti (show 1 - h' ≤ 1 - h by linarith)
  have hsum := cuffWeight_add_le h'
  have e : layerHeight L H m h' A' B' - layerHeight L H m h A B =
      (1 - cuffWeight h' - cuffWeight (1 - h')) * (gapRate L H * (2 * (h' - h))) +
        cuffWeight h' * (gapRate L H * (A' - A)) +
        cuffWeight (1 - h') * (gapRate L H * (B - B')) +
        (cuffWeight h - cuffWeight h') * (middlePart L H m h - (L + gapRate L H * A)) +
        (cuffWeight (1 - h') - cuffWeight (1 - h)) *
          (H - gapRate L H * B - middlePart L H m h) := by
    simp only [layerHeight, middlePart]
    ring
  have := mul_nonneg (sub_nonneg.2 hu)
    (show 0 ≤ middlePart L H m h - (L + gapRate L H * A) by linarith)
  have := mul_nonneg (sub_nonneg.2 hv)
    (show 0 ≤ H - gapRate L H * B - middlePart L H m h by linarith)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd ha)
    (show 0 ≤ 1 - cuffWeight h' - cuffWeight (1 - h') by linarith)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdA ha) u₀
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdB ha) v₀
  nlinarith

/-- In the middle the height is affine in the lens height. -/
theorem layerHeight_middle (hm : L + 4 * rate ≤ m) (hm' : m ≤ H - 4 * rate)
    (hgap : 16 * rate ≤ H - L) (hh : 2 * cuff ≤ h) (hh' : h ≤ 1 - 2 * cuff) :
    layerHeight L H m h A B = m + rate * (2 * h - 1) := by
  rw [layerHeight, cuffWeight_of_ge hh, cuffWeight_of_ge (by linarith), middlePart,
    gapRate_eq hgap, min_eq_right hm', max_eq_right hm]
  ring

theorem layerHeight_lower (hh : h ≤ cuff) :
    layerHeight L H m h A B = L + gapRate L H * A := by
  rw [layerHeight, cuffWeight_of_le hh,
    cuffWeight_of_ge (by simp only [cuff] at hh ⊢; linarith)]
  ring

theorem layerHeight_upper (hh : 1 - cuff ≤ h) :
    layerHeight L H m h A B = H - gapRate L H * B := by
  rw [layerHeight, cuffWeight_of_ge (by simp only [cuff] at hh ⊢; linarith),
    cuffWeight_of_le (by linarith)]
  ring

theorem contDiff_cuffWeight : ContDiff ℝ ∞ cuffWeight :=
  contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const))

/-- With the levels fixed the height is smooth in the lens height and the depths. -/
theorem contDiff_layerHeight (L H m : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => layerHeight L H m q.1 q.2.1 q.2.2 := by
  have := contDiff_cuffWeight
  unfold layerHeight middlePart
  fun_prop

theorem continuous_layerHeight :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      layerHeight q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  have := contDiff_cuffWeight.continuous
  unfold layerHeight middlePart gapRate
  fun_prop

end DefectTQFT.MoveBall

end
