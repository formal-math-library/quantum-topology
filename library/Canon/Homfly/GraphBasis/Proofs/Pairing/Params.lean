/-
The parameters of the curves at a height of the tilted drawing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Events
import Canon.Homfly.GraphBasis.Proofs.Pairing.Rows
import Canon.Lemmas.LinkHomotopy.Parallel.MonotoneInverse

/-!
# The curves by the height

In the tilted drawing a joined leg passes each height once and a loop and a hook once on each
side, so they are functions of the height.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.joinedLegHeight`, `legParam`: the height along a leg and its
  parameter at a height.
* `SkeinStructure.GraphBasis.Pairing.loopParam`, `hookParam`: the parameters of the two sides.

## Main results

* `SkeinStructure.GraphBasis.Pairing.strictMonoOn_joinedLegHeight`, `joinedLegHeight_legParam`.
* `SkeinStructure.GraphBasis.Pairing.loopOrdinate_loopParam`, `exists_loopParam_eq`.
* `SkeinStructure.GraphBasis.Pairing.hookHeight_hookParam`, `exists_hookParam_eq`.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

variable {G n : ℕ} {c : ℝ}

/-! ### Legs -/

/-- The height along a joined leg. -/
def joinedLegHeight (G : ℕ) (c u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then lowerLegHeight G c (2 * u) else upperLegHeight G c (2 * u - 1)

/-- The tilted ordinate along a joined leg is its height. -/
theorem tilted_joinedLeg (i : Fin n) (u : ℝ) :
    (joinedLeg G n i u).2.1 + c * (joinedLeg G n i u).2.2 = joinedLegHeight G c u := by
  unfold joinedLeg joinedLegHeight
  split_ifs <;> rfl

/-- A lower leg ends at the height of the sheet. -/
theorem lowerLegHeight_one : lowerLegHeight G c 1 = c * sheetHeight G := by
  rw [lowerLegHeight, lowerLegOrdinate, lowerLegDepth,
    smoothStep_of_ge (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
  ring

/-- An upper leg starts at the height of the sheet. -/
theorem upperLegHeight_zero : upperLegHeight G c 0 = c * sheetHeight G := by
  rw [upperLegHeight, upperLegOrdinate_of_le G (by norm_num), upperLegDepth_of_le G (by norm_num)]
  ring

/-- A joined leg starts at the lower coupon. -/
theorem joinedLegHeight_zero : joinedLegHeight G c 0 = -(3 / 2) := by
  rw [joinedLegHeight, if_pos (by norm_num), mul_zero, lowerLegHeight, lowerLegOrdinate,
    lowerLegDepth, smoothStep_of_le (show (1 / 2 : ℝ) < 3 / 4 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  ring

/-- A joined leg ends at the upper coupon. -/
theorem joinedLegHeight_one : joinedLegHeight G c 1 = upperLevel G := by
  rw [joinedLegHeight, if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, upperLegHeight,
    upperLegOrdinate_of_ge G (by norm_num), upperLegDepth,
    smoothStep_of_ge (show (3 / 4 : ℝ) < 7 / 8 by norm_num) (show (7 / 8 : ℝ) ≤ 1 by norm_num)]
  ring

/-- The height along a joined leg is continuous. -/
theorem continuous_joinedLegHeight : Continuous (joinedLegHeight G c) := by
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun u hu => ?_
  · exact (contDiff_lowerLegOrdinate.continuous.add
      (continuous_const.mul (contDiff_lowerLegDepth G).continuous)).comp
        (continuous_const.mul continuous_id)
  · exact ((contDiff_upperLegOrdinate G).continuous.add
      (continuous_const.mul (contDiff_upperLegDepth G).continuous)).comp
        ((continuous_const.mul continuous_id).sub continuous_const)
  · rw [show u = 1 / 2 from hu, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, lowerLegHeight_one, upperLegHeight_zero]

/-- For a small tilt a joined leg rises. -/
theorem strictMonoOn_joinedLegHeight (hc : IsSmallTilt G c) :
    StrictMonoOn (joinedLegHeight G c) (Icc 0 1) := by
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
  refine StrictMonoOn.union (fun a ha b hb hab => ?_) (fun a ha b hb hab => ?_)
    (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  · rw [joinedLegHeight, joinedLegHeight, if_pos ha.2, if_pos hb.2]
    exact strictMonoOn_lowerLegHeight hc.pos ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
  · have key : ∀ u : ℝ, 1 / 2 ≤ u → joinedLegHeight G c u = upperLegHeight G c (2 * u - 1) := by
      intro u hu
      rw [joinedLegHeight]
      split_ifs with h
      · rw [le_antisymm h hu, show (2 : ℝ) * (1 / 2) = 1 by norm_num, lowerLegHeight_one,
          sub_self, upperLegHeight_zero]
      · rfl
    rw [key a ha.1, key b hb.1]
    exact strictMonoOn_upperLegHeight hc ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)

/-- The height along a joined leg has a continuous inverse. -/
theorem exists_legParam (hc : IsSmallTilt G c) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ y, g y ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, g (joinedLegHeight G c s) = s) ∧
      ∀ y ∈ Icc (-(3 / 2)) (upperLevel G), joinedLegHeight G c (g y) = y := by
  have h := LinkHomotopy.exists_monotone_inverse zero_le_one
    continuous_joinedLegHeight.continuousOn (strictMonoOn_joinedLegHeight hc)
  rwa [joinedLegHeight_zero, joinedLegHeight_one] at h

variable (hc : IsSmallTilt G c)

/-- The parameter of a leg at a height. -/
def legParam : ℝ → ℝ := (exists_legParam hc).choose

/-- The parameter at a height depends continuously on it. -/
theorem continuous_legParam : Continuous (legParam hc) := (exists_legParam hc).choose_spec.1

/-- The parameter of a leg is in the unit interval. -/
theorem legParam_mem (y : ℝ) : legParam hc y ∈ Icc (0 : ℝ) 1 :=
  (exists_legParam hc).choose_spec.2.1 y

/-- The parameter at the height of a point is its parameter. -/
theorem legParam_joinedLegHeight {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    legParam hc (joinedLegHeight G c s) = s :=
  (exists_legParam hc).choose_spec.2.2.1 s hs

/-- The point at a height has that height. -/
theorem joinedLegHeight_legParam {y : ℝ} (hy : y ∈ Icc (-(3 / 2)) (upperLevel G)) :
    joinedLegHeight G c (legParam hc y) = y :=
  (exists_legParam hc).choose_spec.2.2.2 y hy

/-- A joined leg is between the levels of the coupons. -/
theorem joinedLegHeight_mem (hc : IsSmallTilt G c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    joinedLegHeight G c s ∈ Icc (-(3 / 2)) (upperLevel G) := by
  have h := (strictMonoOn_joinedLegHeight hc).monotoneOn
  rw [← joinedLegHeight_zero (G := G) (c := c), ← joinedLegHeight_one (G := G) (c := c)]
  exact ⟨h (left_mem_Icc.2 zero_le_one) hs hs.1, h hs (right_mem_Icc.2 zero_le_one) hs.2⟩

/-! ### Loops -/

/-- The parameter of a loop at a height, on its right side for `true`. -/
def loopParam (G : ℕ) (j : ℕ) (e : Bool) (y : ℝ) : ℝ :=
  if e then 1 - arcsin ((y + 3 / 2) / loopRise G j) / π else arcsin ((y + 3 / 2) / loopRise G j) / π

/-- The parameters of the sides of a loop are continuous. -/
theorem continuous_loopParam (j : ℕ) (e : Bool) : Continuous (loopParam G j e) := by
  have h : Continuous fun y : ℝ => arcsin ((y + 3 / 2) / loopRise G j) :=
    continuous_arcsin.comp (by fun_prop)
  cases e <;> unfold loopParam <;> simp <;> fun_prop

/-- A loop rises. -/
theorem loopRise_pos (j : ℕ) : 0 < loopRise G j := by unfold loopRise stagger; positivity

/-- The sine at a height of a loop is between zero and one. -/
theorem loopRatio_mem {j : ℕ} {y : ℝ} (hy : y ∈ Icc (-(3 / 2)) (loopTop G j)) :
    (y + 3 / 2) / loopRise G j ∈ Icc (0 : ℝ) 1 := by
  have hR := loopRise_pos (G := G) j
  refine ⟨div_nonneg (by linarith [hy.1]) hR.le, (div_le_one hR).2 ?_⟩
  have := hy.2
  simp only [loopTop] at this
  linarith

/-- A sine between zero and one is taken before the middle. -/
theorem arcsin_div_pi_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    arcsin x / π ∈ Icc (0 : ℝ) (1 / 2) := by
  refine ⟨div_nonneg (arcsin_nonneg.2 hx.1) pi_pos.le, ?_⟩
  rw [div_le_iff₀ pi_pos]
  linarith [arcsin_le_pi_div_two x]

/-- The parameter of a side is on that side. -/
theorem loopParam_mem {j : ℕ} {y : ℝ} (hy : y ∈ Icc (-(3 / 2)) (loopTop G j)) (e : Bool) :
    loopParam G j e y ∈ if e then Icc (1 / 2 : ℝ) 1 else Icc (0 : ℝ) (1 / 2) := by
  obtain ⟨h0, h1⟩ := arcsin_div_pi_mem (loopRatio_mem hy)
  cases e <;>
    simp only [loopParam, if_true, Bool.false_eq_true, if_false, Set.mem_Icc] <;>
    constructor <;> linarith

/-- The parameter of a side is in the unit interval. -/
theorem loopParam_mem_Icc {j : ℕ} {y : ℝ} (hy : y ∈ Icc (-(3 / 2)) (loopTop G j)) (e : Bool) :
    loopParam G j e y ∈ Icc (0 : ℝ) 1 := by
  have h := loopParam_mem hy e
  cases e <;> simp only [if_true, Bool.false_eq_true, if_false, Set.mem_Icc] at h ⊢ <;>
    constructor <;> linarith

/-- The point of a loop at a height has that height. -/
theorem loopOrdinate_loopParam {j : ℕ} {y : ℝ} (hy : y ∈ Icc (-(3 / 2)) (loopTop G j))
    (e : Bool) : loopOrdinate G j (loopParam G j e y) = y := by
  have hx := loopRatio_mem hy
  have hs : sin (π * loopParam G j e y) = (y + 3 / 2) / loopRise G j := by
    cases e <;> simp only [loopParam, if_true, Bool.false_eq_true, if_false]
    · rw [mul_div_cancel₀ _ pi_ne_zero, sin_arcsin (by linarith [hx.1]) hx.2]
    · rw [mul_sub, mul_one, mul_div_cancel₀ _ pi_ne_zero, sin_pi_sub,
        sin_arcsin (by linarith [hx.1]) hx.2]
  rw [loopOrdinate, hs, mul_div_cancel₀ _ (loopRise_pos j).ne']
  ring

/-- The cosine at a height of a loop. -/
theorem cos_loopParam {j : ℕ} (e : Bool) (y : ℝ) :
    cos (π * loopParam G j e y) =
      (if e then -1 else 1) * √(1 - ((y + 3 / 2) / loopRise G j) ^ 2) := by
  cases e <;> simp only [loopParam, if_true, Bool.false_eq_true, if_false]
  · rw [mul_div_cancel₀ _ pi_ne_zero, cos_arcsin, one_mul]
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ pi_ne_zero, cos_pi_sub, cos_arcsin, neg_one_mul]

/-- A loop is between its feet and its top. -/
theorem loopOrdinate_mem_Icc_top (j : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    loopOrdinate G j s ∈ Icc (-(3 / 2)) (loopTop G j) := by
  obtain ⟨h0, h1⟩ := DGGPR.StateSpace.Handlebody.sin_pi_mul_mem hs
  have hR := loopRise_pos (G := G) j
  constructor <;> simp only [loopOrdinate, loopTop] <;> nlinarith

/-- A loop is on one of its sides all the time. -/
theorem exists_loopParam_eq (j : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ e, loopParam G j e (loopOrdinate G j s) = s := by
  have hx : (loopOrdinate G j s + 3 / 2) / loopRise G j = sin (π * s) := by
    rw [loopOrdinate, show -(3 / 2 : ℝ) + loopRise G j * sin (π * s) + 3 / 2 =
      loopRise G j * sin (π * s) by ring, mul_div_cancel_left₀ _ (loopRise_pos j).ne']
  rcases le_total s (1 / 2) with h | h
  · refine ⟨false, ?_⟩
    simp only [loopParam, Bool.false_eq_true, if_false, hx]
    rw [arcsin_sin (by nlinarith [pi_pos, hs.1]) (by nlinarith [pi_pos]),
      mul_div_cancel_left₀ _ pi_ne_zero]
  · refine ⟨true, ?_⟩
    simp only [loopParam, if_true, hx]
    rw [← sin_pi_sub, arcsin_sin (by nlinarith [pi_pos, hs.2]) (by nlinarith [pi_pos])]
    field_simp
    ring

/-! ### Hooks -/

/-- The feet of a hook are at the level of the upper coupon. -/
theorem hookHeight_zero (j : Fin G) : hookHeight G c j 0 = upperLevel G ∧
    hookHeight G c j 1 = upperLevel G := by
  have hY := upperLevel_pos G
  constructor <;>
  · rw [hookHeight]
    have ho : ∀ s : ℝ, (2 * s - 1) ^ 2 = 1 → hookOrdinate G j s = upperLevel G := fun s h => by
      rw [hookOrdinate, h]; ring
    rw [hookDepth_eq_zero G (by rw [ho _ (by norm_num)]; linarith), ho _ (by norm_num)]
    ring

/-- Each side of a hook has a continuous inverse of the height. -/
theorem exists_hookParam (j : Fin G) (e : Bool) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ y, g y ∈ if e then Icc (hookBottom hc j) 1 else Icc 0 (hookBottom hc j)) ∧
      (∀ s ∈ if e then Icc (hookBottom hc j) 1 else Icc 0 (hookBottom hc j),
        g (hookHeight G c j s) = s) ∧
      ∀ y ∈ Icc (hookBottomHeight hc j) (upperLevel G), hookHeight G c j (g y) = y := by
  obtain ⟨h0, h1⟩ := hookBottom_mem hc j
  obtain ⟨e0, e1⟩ := hookHeight_zero (c := c) j
  have hcont := (contDiff_hookHeight (G := G) (c := c) (j : ℕ)).continuous
  cases e
  · obtain ⟨g, hg, hmem, hleft, hright⟩ := LinkHomotopy.exists_monotone_inverse h0.le
      (f := fun s => -hookHeight G c j s) hcont.neg.continuousOn
      (strictAntiOn_hookHeight hc j).neg
    refine ⟨fun y => g (-y), hg.comp continuous_neg, fun y => hmem _, fun s hs => hleft s hs,
      fun y hy => ?_⟩
    exact neg_injective (hright (-y) ⟨by rw [e0]; linarith [hy.2],
      neg_le_neg hy.1⟩)
  · obtain ⟨g, hg, hmem, hleft, hright⟩ := LinkHomotopy.exists_monotone_inverse h1.le
      hcont.continuousOn (strictMonoOn_hookHeight hc j)
    exact ⟨g, hg, fun y => hmem _, fun s hs => hleft s hs,
      fun y hy => hright y ⟨hy.1, hy.2.trans_eq e1.symm⟩⟩

/-- The parameter of a hook at a height, on its right side for `true`. -/
def hookParam (j : Fin G) (e : Bool) : ℝ → ℝ := (exists_hookParam hc j e).choose

/-- The parameters of the sides of a hook are continuous. -/
theorem continuous_hookParam (j : Fin G) (e : Bool) : Continuous (hookParam hc j e) :=
  (exists_hookParam hc j e).choose_spec.1

/-- The parameter of a side of a hook is on that side. -/
theorem hookParam_mem (j : Fin G) (e : Bool) (y : ℝ) : hookParam hc j e y ∈
    if e then Icc (hookBottom hc j) 1 else Icc 0 (hookBottom hc j) :=
  (exists_hookParam hc j e).choose_spec.2.1 y

/-- The parameter at the height of a point of a side is its parameter. -/
theorem hookParam_hookHeight (j : Fin G) (e : Bool) {s : ℝ}
    (hs : s ∈ if e then Icc (hookBottom hc j) 1 else Icc 0 (hookBottom hc j)) :
    hookParam hc j e (hookHeight G c j s) = s :=
  (exists_hookParam hc j e).choose_spec.2.2.1 s hs

/-- The point of a hook at a height has that height. -/
theorem hookHeight_hookParam (j : Fin G) (e : Bool) {y : ℝ}
    (hy : y ∈ Icc (hookBottomHeight hc j) (upperLevel G)) :
    hookHeight G c j (hookParam hc j e y) = y :=
  (exists_hookParam hc j e).choose_spec.2.2.2 y hy

/-- The parameter of a side of a hook is in the unit interval. -/
theorem hookParam_mem_Icc (j : Fin G) (e : Bool) (y : ℝ) :
    hookParam hc j e y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hookBottom_mem hc j
  have h := hookParam_mem hc j e y
  cases e <;> simp only [if_true, Bool.false_eq_true, if_false, Set.mem_Icc] at h ⊢ <;>
    constructor <;> linarith

/-- A hook is on one of its sides all the time. -/
theorem exists_hookParam_eq (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ e, hookParam hc j e (hookHeight G c j s) = s := by
  rcases le_total s (hookBottom hc j) with h | h
  · exact ⟨false, hookParam_hookHeight hc j false (by simpa using ⟨hs.1, h⟩)⟩
  · exact ⟨true, hookParam_hookHeight hc j true (by simpa using ⟨h, hs.2⟩)⟩

end SkeinStructure.GraphBasis.Pairing

end
