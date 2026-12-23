/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ColumnBands

/-!
# Verticals in a column of five bands

In a gap between two bands the direction from left to right runs along a segment, so how two
verticals lie to each other is decided by their values at the ends of the segment.  Two verticals
seen at one place have the difference of their depths in the pairing with the direction at a
right angle.

## Main definitions

* `DefectTQFT.MoveBall.gapTime`: how far the direction has turned in a gap.

## Main results

* `DefectTQFT.MoveBall.Bands.along_gap`, `DefectTQFT.MoveBall.Bands.aside_gap`: the pairings in a
  gap.
* `DefectTQFT.MoveBall.exists_gapTime_eq`: the turning passes every share.
* `DefectTQFT.MoveBall.Bands.sidePlace_sub`, `DefectTQFT.MoveBall.Bands.read_sub`: two points of
  one height.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

/-- How far the direction has turned in a gap. -/
def gapTime (k : Fin 4) (z : ℝ) : ℝ :=
  smoothStep (gapLow k) (gapHigh k) z

theorem gapLow_lt_gapHigh (k : Fin 4) : gapLow k < gapHigh k := by
  fin_cases k <;> norm_num [gapLow, gapHigh]

theorem gapTime_mem (k : Fin 4) (z : ℝ) : gapTime k z ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

theorem monotone_gapTime (k : Fin 4) : Monotone (gapTime k) :=
  monotone_smoothStep (gapLow_lt_gapHigh k)

/-- The turning in a gap passes every share. -/
theorem exists_gapTime_eq (k : Fin 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ z ∈ Ioo (gapLow k) (gapHigh k), gapTime k z = t :=
  intermediate_value_Ioo (gapLow_lt_gapHigh k).le
    (contDiff_smoothStep _ _).continuous.continuousOn
    (by rwa [smoothStep_of_le (gapLow_lt_gapHigh k) le_rfl,
      smoothStep_of_ge (gapLow_lt_gapHigh k) le_rfl])

namespace Bands

variable (b : Bands)

/-- The direction around a gap. -/
theorem dirAt_gap {k : Fin 4} {z : ℝ} (h₀ : ∀ i, i < k → gapHigh i ≤ z)
    (h₁ : ∀ i, k < i → z ≤ gapLow i) :
    b.dirAt z = (1 - gapTime k z) • b.dir k.castSucc + gapTime k z • b.dir k.succ := by
  have hs : ∀ i, i ≠ k → smoothStep (gapLow i) (gapHigh i) z = if i < k then 1 else 0 := by
    intro i hi
    split_ifs with h
    exacts [smoothStep_of_ge (gapLow_lt_gapHigh i) (h₀ i h),
      smoothStep_of_le (gapLow_lt_gapHigh i) (h₁ i ((not_lt.1 h).lt_of_ne hi.symm))]
  simp only [dirAt, gapTime, Fin.sum_univ_four]
  fin_cases k <;>
    simp [hs 0, hs 1, hs 2, hs 3, show ((2 : Fin 4).castSucc : Fin 5) = 2 from rfl] <;>
    module

variable {k : Fin 4} {z : ℝ} (h₀ : ∀ i, i < k → gapHigh i ≤ z) (h₁ : ∀ i, k < i → z ≤ gapLow i)
include h₀ h₁

/-- The pairing with the direction around a gap. -/
theorem along_gap (v : ℝ × ℝ) : b.along z v =
    (1 - gapTime k z) * ((b.dir k.castSucc).1 * v.1 + (b.dir k.castSucc).2 * v.2) +
      gapTime k z * ((b.dir k.succ).1 * v.1 + (b.dir k.succ).2 * v.2) := by
  simp only [along, b.dirAt_gap h₀ h₁, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- The pairing with the direction at a right angle around a gap. -/
theorem aside_gap (v : ℝ × ℝ) : b.aside z v =
    (1 - gapTime k z) * ((b.dir k.castSucc).2 * v.1 - (b.dir k.castSucc).1 * v.2) +
      gapTime k z * ((b.dir k.succ).2 * v.1 - (b.dir k.succ).1 * v.2) := by
  simp only [aside, b.dirAt_gap h₀ h₁, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

omit h₀ h₁

/-- The places from left to right of two points of one height. -/
theorem sidePlace_sub (p q : ℝ × ℝ) (z : ℝ) :
    b.shape.sidePlace (p.1, p.2, z) - b.shape.sidePlace (q.1, q.2, z) =
      b.along z (p - q) / 32 := by
  simp only [sidePlace_shape, port, along, Prod.fst_sub, Prod.snd_sub]
  ring

/-- **Two points of one height seen at one place** differ in depth by their pairing with the
direction at a right angle. -/
theorem read_sub {p q : ℝ × ℝ} {z : ℝ}
    (h : b.shape.sidePlace (p.1, p.2, z) = b.shape.sidePlace (q.1, q.2, z)) :
    (b.shape.read (p.1, p.2, z)).1 - (b.shape.read (q.1, q.2, z)).1 =
      b.aside z (p - q) / 256 := by
  simp only [read_shape, h]
  simp only [aside, Prod.fst_sub, Prod.snd_sub]
  ring

end Bands

end DefectTQFT.MoveBall

end
