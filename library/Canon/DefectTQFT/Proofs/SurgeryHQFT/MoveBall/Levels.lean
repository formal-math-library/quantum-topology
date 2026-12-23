/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Pentagon
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Profile

/-!
# The layers of the two sides over the pentagon

Over the pentagon a roof vanishes on the boundary.  On each side the quadrilaterals share the
height below the roof in the ratio of weights that vanish outside them, so the layers of a side are
stacked from the floor to the roof, and where the point is well inside or outside each
quadrilateral the levels are locally constant.

## Main definitions

* `DefectTQFT.MoveBall.roofLevel`, `DefectTQFT.MoveBall.lowerLevel`,
  `DefectTQFT.MoveBall.upperLevel`, `DefectTQFT.MoveBall.middleLevel`: the levels.

## Main results

* `DefectTQFT.MoveBall.lowerLevel_lt_upperLevel`, `DefectTQFT.MoveBall.upperLevel_eq_lowerLevel`:
  a layer is there exactly over its quadrilateral.
* `DefectTQFT.MoveBall.upperLevel_chain`: the layers are stacked.
* `DefectTQFT.MoveBall.middleLevel_mem`, `DefectTQFT.MoveBall.middleLevel_add_mem`: the middle
  levels, tilted or not, are well inside.
* `DefectTQFT.MoveBall.eventually_levels_eq`: local constancy.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

/-- The roof over the pentagon. -/
def roofLevel (p : ℝ × ℝ) : ℝ :=
  4 * max 0 (min 1 (16 * pentagonDepth p))

/-- The weight of a quadrilateral. -/
def quadWeight (l : Fin 5) (p : ℝ × ℝ) : ℝ :=
  max 0 (min 1 (quadDepth l p))

/-- The share of a quadrilateral of the height. -/
def share : Fin 5 → ℝ :=
  ![3, 1, 1, 1, 1]

/-- The weighted share. -/
def mass (l : Fin 5) (p : ℝ × ℝ) : ℝ :=
  share l * quadWeight l p

/-- The mass below a layer on its side. -/
def massBelow (l : Fin 5) (p : ℝ × ℝ) : ℝ :=
  ![mass 2 p, mass 4 p, 0, mass 2 p + mass 0 p, 0] l

/-- The mass of the side of a layer. -/
def massSide (l : Fin 5) (p : ℝ × ℝ) : ℝ :=
  ![mass 2 p + mass 0 p + mass 3 p, mass 4 p + mass 1 p, mass 2 p + mass 0 p + mass 3 p,
    mass 2 p + mass 0 p + mass 3 p, mass 4 p + mass 1 p] l

/-- The lower level of a layer. -/
def lowerLevel (l : Fin 5) (p : ℝ × ℝ) : ℝ :=
  roofLevel p * (massBelow l p / massSide l p)

/-- The upper level of a layer. -/
def upperLevel (l : Fin 5) (p : ℝ × ℝ) : ℝ :=
  roofLevel p * ((massBelow l p + mass l p) / massSide l p)

/-- The level of the coupon of a layer. -/
def middleLevel : Fin 5 → ℝ :=
  ![2, 3, 1 / 2, 7 / 2, 1]

/-- The bound of a tilt of a middle level. -/
def tiltBound : ℝ :=
  1 / 5

/-- Tilts of the middle levels: smooth and bounded. -/
def IsTilt (τ : Fin 5 → ℝ × ℝ → ℝ) : Prop :=
  ∀ l, ContDiff ℝ ∞ (τ l) ∧ ∀ p, |τ l p| ≤ tiltBound

theorem IsTilt.continuous {τ : Fin 5 → ℝ × ℝ → ℝ} (hτ : IsTilt τ) (l : Fin 5) :
    Continuous (τ l) :=
  (hτ l).1.continuous

theorem roofLevel_mem (p : ℝ × ℝ) : roofLevel p ∈ Icc (0 : ℝ) 4 :=
  ⟨mul_nonneg (by norm_num) (le_max_left _ _), by
    linarith [show roofLevel p = 4 * max 0 (min 1 (16 * pentagonDepth p)) from rfl,
      max_le zero_le_one (min_le_left 1 (16 * pentagonDepth p))]⟩

theorem roofLevel_pos_iff {p : ℝ × ℝ} : 0 < roofLevel p ↔ 0 < pentagonDepth p := by
  simp [roofLevel]

theorem roofLevel_eq_zero {p : ℝ × ℝ} (h : pentagonDepth p ≤ 0) : roofLevel p = 0 :=
  le_antisymm (not_lt.1 fun h' => h.not_gt (roofLevel_pos_iff.1 h')) (roofLevel_mem p).1

theorem quadWeight_nonneg (l : Fin 5) (p : ℝ × ℝ) : 0 ≤ quadWeight l p :=
  le_max_left _ _

theorem quadWeight_le_one (l : Fin 5) (p : ℝ × ℝ) : quadWeight l p ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem quadWeight_pos_iff {l : Fin 5} {p : ℝ × ℝ} : 0 < quadWeight l p ↔ 0 < quadDepth l p := by
  simp [quadWeight]

theorem share_pos (l : Fin 5) : 0 < share l := by
  fin_cases l <;> norm_num [share]

theorem mass_nonneg (l : Fin 5) (p : ℝ × ℝ) : 0 ≤ mass l p :=
  mul_nonneg (share_pos l).le (quadWeight_nonneg l p)

theorem massBelow_nonneg (l : Fin 5) (p : ℝ × ℝ) : 0 ≤ massBelow l p := by
  have h := fun i => mass_nonneg i p
  fin_cases l <;> simp [massBelow] <;> linarith [h 0, h 2, h 4]

theorem massBelow_add_le (l : Fin 5) (p : ℝ × ℝ) : massBelow l p + mass l p ≤ massSide l p := by
  have h := fun i => mass_nonneg i p
  fin_cases l <;> simp [massBelow, massSide] <;> linarith [h 0, h 1, h 2, h 3, h 4]

theorem massSide_pos (l : Fin 5) {p : ℝ × ℝ} (hp : 0 < pentagonDepth p) : 0 < massSide l p := by
  have h := fun i => mass_nonneg i p
  have h' : ∀ i, 0 < quadDepth i p → 0 < mass i p := fun i hi =>
    mul_pos (share_pos i) (quadWeight_pos_iff.2 hi)
  obtain ⟨h₂, h₃⟩ := quadDepth_pos_cover hp
  fin_cases l <;> simp [massSide] <;>
    first
      | (rcases h₂ with e | e <;> linarith [h' _ e, h 1, h 4])
      | (rcases h₃ with e | e | e <;> linarith [h' _ e, h 0, h 2, h 3])

theorem lowerLevel_nonneg (l : Fin 5) (p : ℝ × ℝ) : 0 ≤ lowerLevel l p :=
  mul_nonneg (roofLevel_mem p).1 (div_nonneg (massBelow_nonneg l p)
    (by linarith [massBelow_nonneg l p, mass_nonneg l p, massBelow_add_le l p]))

theorem lowerLevel_le_upperLevel (l : Fin 5) (p : ℝ × ℝ) : lowerLevel l p ≤ upperLevel l p :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mass_nonneg l p))
    (by linarith [massBelow_nonneg l p, mass_nonneg l p, massBelow_add_le l p]))
    (roofLevel_mem p).1

theorem upperLevel_le (l : Fin 5) (p : ℝ × ℝ) : upperLevel l p ≤ roofLevel p :=
  mul_le_of_le_one_right (roofLevel_mem p).1
    (div_le_one_of_le₀ (massBelow_add_le l p)
      (by linarith [massBelow_nonneg l p, mass_nonneg l p, massBelow_add_le l p]))

/-- A point inside a quadrilateral is inside the pentagon. -/
theorem pentagonDepth_ge (l : Fin 5) {p : ℝ × ℝ} {d : ℝ} (hd : 0 ≤ d) (h : d ≤ quadDepth l p) :
    d / 16 ≤ pentagonDepth p := by
  simp only [quadDepth, sideForm, edgeForm, le_min_iff] at h
  simp only [pentagonDepth, edgeForm, le_min_iff]
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := h
  fin_cases l <;> simp [quad, position] at h₀ h₁ h₂ h₃ ⊢ <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- **A layer is there over its quadrilateral.** -/
theorem lowerLevel_lt_upperLevel {l : Fin 5} {p : ℝ × ℝ} (hp : 0 < pentagonDepth p)
    (h : 0 < quadDepth l p) : lowerLevel l p < upperLevel l p :=
  mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
    (lt_add_of_pos_right _ (mul_pos (share_pos l) (quadWeight_pos_iff.2 h)))
    (massSide_pos l hp)) (roofLevel_pos_iff.2 hp)

/-- **Off its quadrilateral a layer is empty.** -/
theorem upperLevel_eq_lowerLevel {l : Fin 5} {p : ℝ × ℝ} (h : quadDepth l p ≤ 0) :
    upperLevel l p = lowerLevel l p := by
  have : quadWeight l p = 0 :=
    le_antisymm (not_lt.1 fun h' => h.not_gt (quadWeight_pos_iff.1 h')) (quadWeight_nonneg l p)
  simp [upperLevel, lowerLevel, mass, this]

/-- **The layers are stacked** from the floor to the roof. -/
theorem upperLevel_chain (p : ℝ × ℝ) :
    lowerLevel 4 p = 0 ∧ upperLevel 4 p = lowerLevel 1 p ∧ upperLevel 1 p = roofLevel p ∧
      lowerLevel 2 p = 0 ∧ upperLevel 2 p = lowerLevel 0 p ∧
        upperLevel 0 p = lowerLevel 3 p ∧ upperLevel 3 p = roofLevel p := by
  have hfull : ∀ l, massBelow l p + mass l p = massSide l p → upperLevel l p = roofLevel p := by
    intro l e
    rcases le_or_gt (pentagonDepth p) 0 with h | h
    · simp [upperLevel, roofLevel_eq_zero h]
    · rw [upperLevel, e, div_self (massSide_pos l h).ne', mul_one]
  exact ⟨by simp [lowerLevel, massBelow],
    by simp [upperLevel, lowerLevel, massBelow, massSide],
    hfull 1 (by simp [massBelow, massSide]), by simp [lowerLevel, massBelow],
    by simp [upperLevel, lowerLevel, massBelow, massSide],
    by simp [upperLevel, lowerLevel, massBelow, massSide],
    hfull 3 (by simp [massBelow, massSide])⟩

/-- **The middle levels are well inside** over the core of a quadrilateral. -/
theorem middleLevel_add_mem {l : Fin 5} {p : ℝ × ℝ} (h : 1 ≤ quadDepth l p) {t : ℝ}
    (ht : |t| ≤ tiltBound) :
    lowerLevel l p + 4 * rate ≤ middleLevel l + t ∧ middleLevel l + t ≤ upperLevel l p - 4 * rate ∧
      16 * rate ≤ upperLevel l p - lowerLevel l p := by
  have hp := pentagonDepth_ge l zero_le_one h
  have hr : roofLevel p = 4 := by
    rw [roofLevel, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  have hw : quadWeight l p = 1 := by
    rw [quadWeight, min_eq_left h, max_eq_right zero_le_one]
  have hs := massSide_pos l (show 0 < pentagonDepth p by linarith)
  have n := fun i => quadWeight_nonneg i p
  have u := fun i => quadWeight_le_one i p
  obtain ⟨t₀, t₁⟩ := abs_le.1 ht
  simp only [tiltBound] at t₀ t₁
  have key : 4 * massBelow l p + 4 * rate * massSide l p ≤
        (middleLevel l - 1 / 5) * massSide l p ∧
      (middleLevel l + 1 / 5 + 4 * rate) * massSide l p ≤ 4 * (massBelow l p + mass l p) ∧
        16 * rate * massSide l p ≤ 4 * share l := by
    fin_cases l <;> simp [massBelow, massSide, mass, share, middleLevel, rate] at hw hs ⊢ <;>
      simp [hw] at hs ⊢ <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith [n 0, n 1, n 2, n 3, n 4, u 0, u 1, u 2, u 3, u 4]
  obtain ⟨k₁, k₂, k₃⟩ := key
  have e₁ : massBelow l p / massSide l p * massSide l p = massBelow l p :=
    div_mul_cancel₀ _ hs.ne'
  have e₂ : (massBelow l p + mass l p) / massSide l p * massSide l p = massBelow l p + mass l p :=
    div_mul_cancel₀ _ hs.ne'
  have hm : mass l p = share l := by simp [mass, hw]
  simp only [upperLevel, lowerLevel, hr]
  refine ⟨le_of_mul_le_mul_right ?_ hs, le_of_mul_le_mul_right ?_ hs,
    le_of_mul_le_mul_right ?_ hs⟩ <;> nlinarith

/-- The middle levels without a tilt. -/
theorem middleLevel_mem {l : Fin 5} {p : ℝ × ℝ} (h : 1 ≤ quadDepth l p) :
    lowerLevel l p + 4 * rate ≤ middleLevel l ∧ middleLevel l ≤ upperLevel l p - 4 * rate ∧
      16 * rate ≤ upperLevel l p - lowerLevel l p := by
  simpa using middleLevel_add_mem h (t := 0) (by norm_num [tiltBound])

/-- **Local constancy**: near a point well inside or outside each quadrilateral. -/
theorem eventually_levels_eq {p : ℝ × ℝ} (hp : 1 < pentagonDepth p)
    (h : ∀ i, 1 < quadDepth i p ∨ quadDepth i p < 0) :
    ∀ᶠ q in 𝓝 p, ∀ l, lowerLevel l q = lowerLevel l p ∧ upperLevel l q = upperLevel l p := by
  have hw : ∀ᶠ q in 𝓝 p, ∀ i, quadWeight i q = quadWeight i p :=
    eventually_all.2 fun i => by
      rcases h i with h | h
      · filter_upwards [(continuous_quadDepth i).continuousAt.eventually (lt_mem_nhds h)] with q hq
        rw [quadWeight, quadWeight, min_eq_left hq.le, min_eq_left h.le]
      · filter_upwards [(continuous_quadDepth i).continuousAt.eventually (gt_mem_nhds h)] with q hq
        rw [quadWeight, quadWeight, min_eq_right (by linarith), min_eq_right (by linarith),
          max_eq_left hq.le, max_eq_left h.le]
  filter_upwards [hw, continuous_pentagonDepth.continuousAt.eventually (lt_mem_nhds hp)]
    with q hq hq' l
  have hr : roofLevel q = roofLevel p := by
    rw [roofLevel, roofLevel, min_eq_left (by linarith), min_eq_left (by linarith)]
  constructor <;> simp [lowerLevel, upperLevel, massBelow, massSide, mass, hq, hr]

theorem continuous_roofLevel : Continuous roofLevel := by
  unfold roofLevel
  have := continuous_pentagonDepth
  fun_prop

theorem continuous_mass (l : Fin 5) : Continuous (mass l) := by
  unfold mass quadWeight
  have := continuous_quadDepth l
  fun_prop

/-- The roof times a share is continuous, as the share is bounded and the roof closes. -/
theorem continuous_roofLevel_mul {f : ℝ × ℝ → ℝ} (hb : ∀ p, f p ∈ Icc (0 : ℝ) 1)
    (hc : ∀ p, 0 < pentagonDepth p → ContinuousAt f p) :
    Continuous fun p => roofLevel p * f p := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases lt_or_ge 0 (pentagonDepth p) with h | h
  · exact continuous_roofLevel.continuousAt.mul (hc p h)
  · simp only [ContinuousAt, roofLevel_eq_zero h, zero_mul]
    refine squeeze_zero_norm (fun q => ?_)
      (by simpa [roofLevel_eq_zero h] using continuous_roofLevel.tendsto p)
    rw [Real.norm_of_nonneg (mul_nonneg (roofLevel_mem q).1 (hb q).1)]
    exact mul_le_of_le_one_right (roofLevel_mem q).1 (hb q).2

theorem continuous_massBelow (l : Fin 5) : Continuous (massBelow l) := by
  change Continuous fun p => massBelow l p
  have := continuous_mass
  fin_cases l <;> simp [massBelow] <;> fun_prop

theorem continuous_massSide (l : Fin 5) : Continuous (massSide l) := by
  change Continuous fun p => massSide l p
  have := continuous_mass
  fin_cases l <;> simp [massSide] <;> fun_prop

theorem continuous_lowerLevel (l : Fin 5) : Continuous (lowerLevel l) := by
  refine continuous_roofLevel_mul (fun p => ?_) fun p hp => ?_
  · have := massBelow_add_le l p
    have := mass_nonneg l p
    have := massBelow_nonneg l p
    exact ⟨div_nonneg this (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  · exact (continuous_massBelow l).continuousAt.div (continuous_massSide l).continuousAt
      (massSide_pos l hp).ne'

theorem continuous_upperLevel (l : Fin 5) : Continuous (upperLevel l) := by
  refine continuous_roofLevel_mul (fun p => ?_) fun p hp => ?_
  · have := massBelow_add_le l p
    have := mass_nonneg l p
    have := massBelow_nonneg l p
    exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  · exact ((continuous_massBelow l).add (continuous_mass l)).continuousAt.div
      (continuous_massSide l).continuousAt (massSide_pos l hp).ne'

end DefectTQFT.MoveBall

end
