/-
The family of drawings between the edge and its turned picture.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.EdgePicture.Regular

/-!
# The family between the edge and its turned picture

The affine family of curves and rectangles from the drawing of the edge to its turned picture
consists of diagrams.

## Main definitions

* `DefectTQFT.FRS.edgeTurnFamily u`: the member at the parameter `u`.

## Main results

* `DefectTQFT.FRS.edgeTurnFamily_isGood`: each member between the two is a diagram.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.FRS

/-- The sideways coordinates of the family. -/
def familyAcross (a : ℝ) (r : Fin 6) (s : ℝ) : ℝ :=
  (1 - a) * edgeAcross r s + a * turnedAcross r s

/-- The heights of the family. -/
def familyHeight (a : ℝ) (r : Fin 6) (s : ℝ) : ℝ :=
  (1 - a) * edgeHeight r s + a * turnedHeight r s

/-- The rectangles of the family. -/
def familyBox (a : ℝ) (c : Fin 3) : GridBox where
  left := (1 - a) * (edgeBox c).left + a * (turnBox c).left
  bottom := (1 - a) * (edgeBox c).bottom + a * (turnBox c).bottom
  width := (1 - a) * (edgeBox c).width + a * (turnBox c).width
  height := (1 - a) * (edgeBox c).height + a * (turnBox c).height

/-- **The member at `a` of the family** from the drawing of the edge to its turned picture. -/
def edgeTurnFamily (a : ℝ) : PlanarCurves edgeGraph :=
  gridCurves edgeGraph (familyAcross a) (familyHeight a) (familyBox a)

theorem edgeTurnFamily_zero : edgeTurnFamily 0 = edgeCurves := by
  have h1 : familyAcross 0 = edgeAcross := funext₂ fun r s => by simp [familyAcross]
  have h2 : familyHeight 0 = edgeHeight := funext₂ fun r s => by simp [familyHeight]
  have h3 : familyBox 0 = edgeBox := funext fun c => by simp [familyBox]
  rw [edgeTurnFamily, h1, h2, h3]
  rfl

variable {a x x' y y' s : ℝ}

/-- Strict inequalities pass to the mixtures. -/
theorem mix_lt (ha : a ∈ Icc (0 : ℝ) 1) (h : x < x') (h' : y < y') :
    (1 - a) * x + a * y < (1 - a) * x' + a * y' := by
  rcases ha.1.eq_or_lt with e | e
  · rw [← e]
    linarith
  · linarith [mul_lt_mul_of_pos_left h' e, mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 ha.2)]

/-! ### Where the ribbons end -/

theorem turnedPoint_ends :
    turnedPoint 0 1 = (30, 19) ∧ turnedPoint 1 0 = (30, 21) ∧ turnedPoint 2 0 = (28, 21) ∧
      turnedPoint 2 1 = (41 / 2, 34) ∧ turnedPoint 3 1 = (10, 19) ∧ turnedPoint 4 0 = (9, 21) ∧
      turnedPoint 4 1 = (39 / 2, 34) ∧ turnedPoint 5 0 = (10, 21) := by
  have H := isEdgeHeight_edgeTurnHeight
  obtain ⟨i₁, i₂⟩ := turn_inner (v := 1) (by norm_num)
  have d : straightDepth 1 = 1 := by norm_num [straightDepth]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [turnedPoint_right (by simp) (by norm_num)]
    norm_num [straightPoint]
  · rw [turnedPoint_right (by simp) (by norm_num)]
    norm_num [straightPoint]
  · rw [turnedPoint_right (by simp) (by norm_num)]
    norm_num [straightPoint, H.atN.1]
  · rw [turnedPoint_right (by simp) (by norm_num)]
    norm_num [straightPoint, H.atPair.2.1]
  · refine Prod.ext ?_ ?_ <;>
      norm_num [turnedPoint, (turn_three 1).1, (turn_three 1).2, d, i₁, i₂]
  · refine Prod.ext ?_ ?_
    · norm_num [turnedPoint, turnedAcross_four (s := 0) (by norm_num), i₂]
    · have h : edgeTurnHeight 11 = 19 := H.atM.1
      rw [edgeTurnHeight, edgeTurnLift_eq_zero (by norm_num)] at h
      show turnedHeight 4 0 = 21
      rw [turnedHeight_four_inner (by norm_num)]
      norm_num
      linarith
  · refine Prod.ext ?_ ?_
    · norm_num [turnedPoint, turnedAcross_four (s := 1) (by norm_num),
        (turn_outer (v := 19 / 2) (by norm_num)).2]
    · show turnedHeight 4 1 = 34
      rw [turnedHeight_four_outer (by norm_num)]
      norm_num [H.atPair.1]
  · refine Prod.ext ?_ ?_ <;>
      norm_num [turnedPoint, (turn_five 0).1, (turn_five 0).2, d, i₁, i₂]

theorem edgeCurvePoint_ends :
    edgeCurvePoint 0 1 = (30, 8) ∧ edgeCurvePoint 1 0 = (30, 10) ∧ edgeCurvePoint 2 0 = (28, 10) ∧
      edgeCurvePoint 2 1 = (26, 34) ∧ edgeCurvePoint 3 1 = (15, 16) ∧
      edgeCurvePoint 4 0 = (13, 18) ∧ edgeCurvePoint 4 1 = (24, 34) ∧ edgeCurvePoint 5 0 = (15, 18) := by
  simp only [edgeCurvePoint, edgeAcross, edgeHeight, quadHeight]
  norm_num [smoothStep_of_le, smoothStep_of_ge]

/-- The legs of the family leave the bases of its rectangles. -/
theorem familyHeight_leg (c : Fin 3) (top : Bool) {b : Fin 6 × Bool} (hb : b ∈ edgeLegs c top) :
    familyHeight a b.1 (level b.2) = (familyBox a c).base top := by
  obtain ⟨t₀, t₁, t₂, t₂', t₃, t₄, t₄', t₅⟩ := turnedPoint_ends
  obtain ⟨e₀, e₁, e₂, e₂', e₃, e₄, e₄', e₅⟩ := edgeCurvePoint_ends
  simp only [turnedPoint, Prod.mk.injEq] at t₀ t₁ t₂ t₂' t₃ t₄ t₄' t₅
  simp only [edgeCurvePoint, Prod.mk.injEq] at e₀ e₁ e₂ e₂' e₃ e₄ e₄' e₅
  fin_cases c <;> cases top <;> simp [edgeLegs] at hb
  all_goals rcases hb with rfl | rfl
  all_goals simp [familyHeight, familyBox, GridBox.base, level, edgeBox, turnBox, *]
  all_goals ring

/-- The free ends of the turned picture are those of the edge. -/
theorem turn_free (b : Fin 6 × Bool) (hb : edgeGraph.IsFree b) :
    turnedHeight b.1 (level b.2) = edgeHeight b.1 (level b.2) ∧
      ∀ᶠ s in 𝓝 (level b.2), turnedAcross b.1 s = edgeAcross b.1 (level b.2) := by
  have hd : ∀ {s : ℝ}, s ≤ 1 / 4 → 63 / 8 ≤ straightDepth s := fun h => by
    have := straightDepth_le h
    norm_num [straightDepth] at this ⊢
    linarith
  rcases (edge_isFree_iff b).1 hb with rfl | rfl | rfl | rfl
  · refine ⟨?_, (eventually_le_nhds (show level false < 4 / 3 by norm_num [level])).mono
      fun s h => congrArg Prod.fst (turn_right (r := 0) (by simp) h)⟩
    rw [show turnedHeight 0 (level false) = 19 * level false from
      congrArg Prod.snd (turn_right (r := 0) (by simp) (by norm_num [level]))]
    norm_num [edgeHeight, quadHeight, level]
  · refine ⟨?_, (eventually_le_nhds (show level true < 4 / 3 by norm_num [level])).mono
      fun s h => congrArg Prod.fst (turn_right (r := 1) (by simp) h)⟩
    rw [show turnedHeight 1 (level true) = 21 + 19 * level true from
      congrArg Prod.snd (turn_right (r := 1) (by simp) (by norm_num [level]))]
    norm_num [edgeHeight, quadHeight, level]
  · refine ⟨?_, (eventually_le_nhds (show level false < 1 / 4 by norm_num [level])).mono
      fun s h => ?_⟩
    · rw [(turn_three _).2, (turn_outer (hd (by norm_num [level]))).2]
      norm_num [edgeHeight, quadHeight, level, straightDepth]
    · rw [(turn_three s).1, (turn_outer (hd h)).1, edgeAcross_three_eq (by norm_num [level])]
      norm_num
  · refine ⟨?_, (eventually_ge_nhds (show (3 / 4 : ℝ) < level true by norm_num [level])).mono
      fun s h => ?_⟩
    · rw [(turn_five _).2, (turn_outer (hd (by norm_num [level]))).2]
      norm_num [edgeHeight, quadHeight, level, straightDepth]
    · rw [(turn_five s).1, (turn_outer (hd (by linarith))).1]
      norm_num [edgeAcross, level, smoothStep_of_ge]

/-- The turned ribbons stay inside, but for their free ends. -/
theorem turn_mem (r : Fin 6) (hs : s ∈ Icc (0 : ℝ) 1) :
    turnedAcross r s ∈ Ioo (0 : ℝ) 40 ∧
      (turnedHeight r s ∈ Ioo (0 : ℝ) 40 ∨ (r = 0 ∧ s = 0) ∨ (r = 1 ∧ s = 1) ∨ (r = 3 ∧ s = 0) ∨
        (r = 5 ∧ s = 1)) := by
  have H := isEdgeHeight_edgeTurnHeight
  fin_cases r <;> simp only [Fin.reduceFinMk, Fin.mk_zero, Fin.mk_one]
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (turnedPoint_right (r := 0) (by simp) hs)
    simp only [turnedPoint, straightPoint] at e₁ e₂
    rw [e₁, e₂]
    rcases hs.1.eq_or_lt with e | e
    · exact ⟨by norm_num, .inr (.inl ⟨by trivial, e.symm⟩)⟩
    · exact ⟨by norm_num, .inl ⟨by linarith, by linarith [hs.2]⟩⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (turnedPoint_right (r := 1) (by simp) hs)
    simp only [turnedPoint, straightPoint] at e₁ e₂
    rw [e₁, e₂]
    rcases hs.2.eq_or_lt with e | e
    · exact ⟨by norm_num, .inr (.inr (.inl ⟨by trivial, e⟩))⟩
    · exact ⟨by norm_num, .inl ⟨by linarith [hs.1], by linarith⟩⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (turnedPoint_right (r := 2) (by simp) hs)
    simp only [turnedPoint, straightPoint] at e₁ e₂
    rw [e₁, e₂]
    obtain ⟨a, b⟩ := H.mem (28 - 15 / 2 * s)
    exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, .inl ⟨by linarith, by linarith⟩⟩
  · obtain ⟨a, b⟩ := turnedAcross_three_mem hs
    obtain ⟨c, d⟩ := straightDepth_mem hs
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [(turn_three s).2]
    rcases hs.1.eq_or_lt with e | e
    · exact .inr (.inr (.inr (.inl ⟨by trivial, e.symm⟩)))
    · have h20 : straightDepth s < 20 := by
        have := straightDepth_lt e
        norm_num [straightDepth] at this ⊢
        linarith
      exact .inl ⟨by linarith [turnRise_ge (v := straightDepth s) (by linarith)],
        by linarith [turnRise_le (v := straightDepth s) (by linarith)]⟩
  · obtain ⟨a, b⟩ := turnedAcross_four_mem hs
    refine ⟨⟨by linarith, by linarith⟩, .inl ⟨by linarith [le_turnedHeight_four hs], ?_⟩⟩
    rcases le_or_gt (1 + 17 / 2 * s) (45 / 16) with h | h
    · rw [turnedHeight_four_inner ⟨by linarith [hs.1], h⟩]
      linarith [(edgeTurnDip_mem (10 + (1 + 17 / 2 * s))).2]
    rcases le_or_gt (1 + 17 / 2 * s) 8 with h' | h'
    · rw [turnedHeight_four_middle ⟨by linarith, h'⟩]
      linarith [turnSide_le (v := 1 + 17 / 2 * s) (by linarith)]
    · rw [turnedHeight_four_outer (by linarith)]
      linarith [(H.mem (10 + (1 + 17 / 2 * s))).2]
  · obtain ⟨a, b⟩ := turnedAcross_five_mem hs
    obtain ⟨c, d⟩ := straightDepth_mem (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [(turn_five s).2]
    rcases hs.2.eq_or_lt with e | e
    · exact .inr (.inr (.inr (.inr ⟨by trivial, e⟩)))
    · have h20 : straightDepth (1 - s) < 20 := by
        have := straightDepth_lt (show 0 < 1 - s by linarith)
        norm_num [straightDepth] at this ⊢
        linarith
      exact .inl ⟨by linarith [turnRise_le (v := straightDepth (1 - s)) (by linarith)],
        by linarith [turnRise_ge (v := straightDepth (1 - s)) (by linarith)]⟩

/-! ### The rectangles -/

/-- The point at `s` of the member lies outside the rectangle. -/
def IsOutside (a : ℝ) (r : Fin 6) (c : Fin 3) (s : ℝ) : Prop :=
  ¬(familyAcross a r s ∈ Icc (familyBox a c).left ((familyBox a c).left + (familyBox a c).width) ∧
    familyHeight a r s ∈
      Icc (familyBox a c).bottom ((familyBox a c).bottom + (familyBox a c).height))

variable {r : Fin 6} {c : Fin 3}

theorem isOutside_left (ha : a ∈ Icc (0 : ℝ) 1) (h : edgeAcross r s < (edgeBox c).left)
    (h' : turnedAcross r s < (turnBox c).left) : IsOutside a r c s := fun hh => by
  have hx := hh.1.1
  simp only [familyAcross, familyBox] at hx
  linarith [mix_lt ha h h']

theorem isOutside_right (ha : a ∈ Icc (0 : ℝ) 1)
    (h : (edgeBox c).left + (edgeBox c).width < edgeAcross r s)
    (h' : (turnBox c).left + (turnBox c).width < turnedAcross r s) : IsOutside a r c s :=
  fun hh => by
  have hx := hh.1.2
  simp only [familyAcross, familyBox] at hx
  linarith [mix_lt ha h h']

theorem isOutside_below (ha : a ∈ Icc (0 : ℝ) 1) (h : edgeHeight r s < (edgeBox c).bottom)
    (h' : turnedHeight r s < (turnBox c).bottom) : IsOutside a r c s := fun hh => by
  have hy := hh.2.1
  simp only [familyHeight, familyBox] at hy
  linarith [mix_lt ha h h']

theorem isOutside_above (ha : a ∈ Icc (0 : ℝ) 1)
    (h : (edgeBox c).bottom + (edgeBox c).height < edgeHeight r s)
    (h' : (turnBox c).bottom + (turnBox c).height < turnedHeight r s) : IsOutside a r c s :=
  fun hh => by
  have hy := hh.2.2
  simp only [familyHeight, familyBox] at hy
  linarith [mix_lt ha h h']

/-- Being above a falling line through the upper right corner keeps a point outside. -/
theorem isOutside_above_right (ha : a ∈ Icc (0 : ℝ) 1)
    (h : (edgeBox c).bottom + (edgeBox c).height + ((edgeBox c).left + (edgeBox c).width) <
      edgeHeight r s + edgeAcross r s)
    (h' : (turnBox c).bottom + (turnBox c).height + ((turnBox c).left + (turnBox c).width) <
      turnedHeight r s + turnedAcross r s) : IsOutside a r c s := fun hh => by
  have hx := hh.1.2
  have hy := hh.2.2
  simp only [familyHeight, familyAcross, familyBox] at hx hy
  linarith [mix_lt ha h h']

/-- Being above a rising line through the upper left corner keeps a point outside. -/
theorem isOutside_above_left (ha : a ∈ Icc (0 : ℝ) 1)
    (h : (edgeBox c).bottom + (edgeBox c).height - 2 * (edgeBox c).left <
      edgeHeight r s - 2 * edgeAcross r s)
    (h' : (turnBox c).bottom + (turnBox c).height - 2 * (turnBox c).left <
      turnedHeight r s - 2 * turnedAcross r s) : IsOutside a r c s := fun hh => by
  have hx := hh.1.1
  have hy := hh.2.2
  simp only [familyHeight, familyAcross, familyBox] at hx hy
  linarith [mix_lt ha h h']

theorem outside_lines (ha : a ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : r = 0 ∧ (c = 0 → s ≠ 1) ∨ r = 1 ∧ (c = 0 → s ≠ 0)) : IsOutside a r c s := by
  have e : turnedPoint r s = straightPoint r s :=
    turnedPoint_right (by tauto) hs
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  simp only [turnedPoint] at e₁ e₂
  rcases hr with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> fin_cases c
  · have hs1 : s < 1 := hs.2.lt_of_ne (hc rfl)
    refine isOutside_below ha ?_ ?_
    · simp [edgeHeight, quadHeight, edgeBox]
      linarith
    · simp [e₂, straightPoint, turnBox]
      linarith
  rotate_left 2
  · have hs0 : 0 < s := hs.1.lt_of_ne' (hc rfl)
    refine isOutside_above ha ?_ ?_
    · simp [edgeHeight, quadHeight, edgeBox]
      linarith
    · simp [e₂, straightPoint, turnBox]
      linarith
  all_goals refine isOutside_right ha ?_ ?_
  all_goals simp [e₁, straightPoint, edgeAcross, edgeBox, turnBox]
  all_goals norm_num

theorem outside_two (ha : a ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (h0 : c = 0 → s ≠ 0)
    (h1 : c = 2 → s ≠ 1) : IsOutside a 2 c s := by
  have H := isEdgeHeight_edgeTurnHeight
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (turnedPoint_right (r := 2) (by simp) hs)
  simp only [turnedPoint, straightPoint] at e₁ e₂
  have hy : edgeHeight 2 s = 10 + 24 * s := by simp [edgeHeight, quadHeight]
  have hdip : edgeTurnHeight (28 - 15 / 2 * s) = 20 + edgeTurnLift (28 - 15 / 2 * s) := by
    rw [edgeTurnHeight, edgeTurnDip_eq_zero (.inr (by linarith [hs.2]))]
    norm_num
  fin_cases c
  · have hs0 : 0 < s := hs.1.lt_of_ne' (h0 rfl)
    refine isOutside_above ha ?_ ?_
    · simp [hy, edgeBox]
      linarith
    · simp [e₂, hdip, turnBox]
      linarith [one_lt_edgeTurnLift (u := 28 - 15 / 2 * s) ⟨by linarith [hs.2], by linarith⟩]
  · refine isOutside_right ha ?_ ?_
    · simp [edgeBox]
      linarith [(edge_right_bounds hs).2.1.1]
    · simp [e₁, turnBox]
      linarith [hs.2]
  · have hs1 : s < 1 := hs.2.lt_of_ne (h1 rfl)
    refine isOutside_below ha ?_ ?_
    · simp [hy, edgeBox]
      linarith
    · simp [e₂, hdip, turnBox]
      linarith [edgeTurnLift_lt (u := 28 - 15 / 2 * s)
        (.inr ⟨by linarith, by linarith [hs.1]⟩)]

theorem outside_three (ha : a ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (h1 : c = 1 → s ≠ 1) :
    IsOutside a 3 c s := by
  obtain ⟨x₁, x₂⟩ := turnedAcross_three_mem hs
  obtain ⟨z₁, z₂⟩ := edgeAcross_three_mem s
  fin_cases c
  · exact isOutside_left ha (by simp [edgeBox]; linarith) (by simp [turnBox]; linarith)
  rotate_left
  · exact isOutside_left ha (by simp [edgeBox]; linarith) (by simp [turnBox]; linarith)
  have hs1 : s < 1 := hs.2.lt_of_ne (h1 rfl)
  obtain ⟨-, he, he'⟩ := le_edgeHeight_three hs
  obtain ⟨hd, -⟩ := straightDepth_mem hs
  obtain ⟨eA, eB⟩ := turn_three s
  rcases le_or_gt s (1 / 3) with h | h
  · have h7 : 7 ≤ straightDepth s := by
      have := straightDepth_le h
      norm_num [straightDepth] at this ⊢
      linarith
    rcases lt_or_ge 2 (turnSide (straightDepth s)) with hA | hA
    · refine isOutside_left ha ?_ ?_
      · simp [edgeBox, edgeAcross_three_eq (show s ≤ 4 / 7 by linarith)]
        norm_num
      · simp [turnBox, eA]
        linarith
    · refine isOutside_above ha ?_ ?_
      · simp [edgeBox]
        linarith [he h]
      · simp [turnBox, eB]
        rcases h7.eq_or_lt with e | e
        · rw [← e, (turn_middle (v := 7) (by norm_num)).1] at hA
          linarith
        · linarith [le_turnSide_add_turnRise e]
  have h7 := straightDepth_le_seven h.le
  rcases le_or_gt s (4 / 7) with h' | h'
  · have hx : edgeAcross 3 s < 12 := by
      rw [edgeAcross_three_eq h']
      norm_num
    rcases le_or_gt (13 / 4) (straightDepth s) with hm | hm
    · refine isOutside_left ha (by simpa [edgeBox] using hx) ?_
      simp [turnBox, eA, (turn_middle ⟨hm, h7⟩).1]
      linarith
    rcases lt_or_ge 2 (turnSide (straightDepth s)) with hA | hA
    · refine isOutside_left ha (by simpa [edgeBox] using hx) ?_
      simp [turnBox, eA]
      linarith
    · refine isOutside_below ha ?_ ?_
      · simp [edgeBox]
        exact (he' (three_sevenths_lt hm).le).2 (three_sevenths_lt hm) hs1
      · simp [turnBox, eB]
        have hsq := turnSide_sq_add_turnRise_sq (straightDepth s)
        have h45 : 5 / 2 ≤ straightDepth s := by
          have := straightDepth_le h'
          norm_num [straightDepth] at this ⊢
          linarith
        nlinarith [turnSide_nonneg (v := straightDepth s) (by linarith),
          turnRise_nonpos (v := straightDepth s) ⟨by linarith, h7⟩]
  · refine isOutside_below ha ?_ ?_
    · simp [edgeBox]
      exact (he' (by linarith)).2 (by linarith) hs1
    · simp [turnBox, eB]
      have hd1 : 1 < straightDepth s := by
        have := straightDepth_lt hs1
        norm_num [straightDepth] at this ⊢
        linarith
      have hd3 : straightDepth s ≤ 3 := by
        have := straightDepth_le h'.le
        norm_num [straightDepth] at this ⊢
        linarith
      linarith [turnRise_lt_neg_one ⟨hd1, hd3⟩]

theorem outside_four (ha : a ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (h0 : c = 1 → s ≠ 0)
    (h1 : c = 2 → s ≠ 1) : IsOutside a 4 c s := by
  have hy : edgeHeight 4 s = 18 + 16 * s := by simp [edgeHeight, quadHeight]
  obtain ⟨x₁, x₂⟩ := turnedAcross_four_mem hs
  obtain ⟨v, hv⟩ : ∃ v, v = 1 + 17 / 2 * s := ⟨_, rfl⟩
  have hv0 : 1 ≤ v := by linarith [hs.1]
  fin_cases c
  · refine isOutside_left ha ?_ ?_
    · simp [edgeBox]
      linarith [(edge_left_bounds hs).2.1.2]
    · simp [turnBox]
      linarith
  rotate_left
  · have hs1 : s < 1 := hs.2.lt_of_ne (h1 rfl)
    refine isOutside_below ha ?_ ?_
    · simp [hy, edgeBox]
      linarith
    · simp [turnBox]
      rcases le_or_gt v (45 / 16) with h | h
      · rw [turnedHeight_four_inner (by rw [← hv]; exact ⟨by linarith, h⟩)]
        linarith [(edgeTurnDip_mem (10 + (1 + 17 / 2 * s))).2]
      rcases le_or_gt v 8 with h' | h'
      · rw [turnedHeight_four_middle (by rw [← hv]; exact ⟨by linarith, h'⟩)]
        linarith [turnSide_le (v := 1 + 17 / 2 * s) (by linarith)]
      · rw [turnedHeight_four_outer (by linarith), edgeTurnHeight,
          edgeTurnDip_eq_zero (.inr (by linarith))]
        linarith [edgeTurnLift_lt (u := 10 + (1 + 17 / 2 * s)) (.inl (by linarith))]
  have hs0 : 0 < s := hs.1.lt_of_ne' (h0 rfl)
  have hx := le_edgeAcross_four s
  rcases le_or_gt s (3 / 17) with h | h
  · refine isOutside_above ha ?_ ?_
    · simp [hy, edgeBox]
      linarith
    · simp [turnBox]
      rw [turnedHeight_four_inner ⟨by linarith, by linarith⟩]
      linarith [one_lt_edgeTurnDip (u := 10 + (1 + 17 / 2 * s)) ⟨by linarith, by linarith⟩]
  rcases le_or_gt s (5 / 8) with h' | h'
  · rcases lt_or_ge 21 (turnedHeight 4 s) with hT | hT
    · refine isOutside_above ha ?_ ?_
      · simp [hy, edgeBox]
        linarith
      · simp [turnBox]
        linarith
    refine isOutside_above_left ha ?_ ?_
    · simp [hy, edgeBox, edgeAcross_four_eq h']
      linarith
    · simp [turnBox, turnedAcross_four (s := s) (by linarith)]
      rw [← hv]
      have h20 := le_turnedHeight_four hs
      rcases le_or_gt v (45 / 16) with hi | hi
      · rw [(turn_inner ⟨by linarith, hi⟩).2]
        linarith
      · rw [turnedHeight_four_middle (by rw [← hv]; constructor <;> linarith), ← hv] at hT h20 ⊢
        have hsq := turnSide_sq_add_turnRise_sq v
        nlinarith [turnRise_nonpos (v := v) ⟨by linarith, by linarith⟩]
  rcases le_or_gt s (12 / 17) with h'' | h''
  · refine isOutside_above ha ?_ ?_
    · simp [hy, edgeBox]
      linarith
    · simp [turnBox]
      rw [turnedHeight_four_middle (by rw [← hv]; constructor <;> linarith),
        (turn_middle (v := 1 + 17 / 2 * s) ⟨by linarith, by linarith⟩).1]
      linarith
  refine isOutside_above_right ha ?_ ?_
  · simp [hy, edgeBox]
    linarith
  · simp [turnBox, turnedAcross_four (s := s) (by linarith)]
    rcases le_or_gt v (63 / 8) with ho | ho
    · rw [turnedHeight_four_middle (by rw [← hv]; constructor <;> linarith), ← hv]
      linarith [le_turnSide_add_turnRise (v := v) (by linarith)]
    · linarith [(turn_outer ho.le).2, le_turnedHeight_four hs,
        congrArg turnRise hv]

theorem outside_five (ha : a ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (h0 : c = 1 → s ≠ 0) :
    IsOutside a 5 c s := by
  obtain ⟨x₁, x₂⟩ := turnedAcross_five_mem hs
  obtain ⟨z₁, z₂⟩ := edgeAcross_five_mem s
  obtain ⟨hd, -⟩ := straightDepth_mem (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hy : edgeHeight 5 s = 18 + 24 * s - 42 * s ^ 2 := by
    simp only [edgeHeight, quadHeight]
    ring
  obtain ⟨eA, eB⟩ := turn_five s
  fin_cases c
  · exact isOutside_left ha (by simp [edgeBox]; linarith) (by simp [turnBox]; linarith)
  rotate_left
  · refine isOutside_below ha ?_ ?_
    · simp [edgeBox]
      linarith [(edge_bottom_bounds hs).1.2]
    · simp [turnBox, eB]
      linarith [turnRise_ge (v := straightDepth (1 - s)) (by linarith)]
  have hs0 : 0 < s := hs.1.lt_of_ne' (h0 rfl)
  have hsq := turnSide_sq_add_turnRise_sq (straightDepth (1 - s))
  have hA := turnSide_nonneg (v := straightDepth (1 - s)) (by linarith)
  rcases le_or_gt s (3 / 7) with h | h
  · refine isOutside_above ha ?_ ?_
    · simp [hy, edgeBox]
      nlinarith
    · simp [turnBox, eB]
      have hd1 : 1 < straightDepth (1 - s) := by
        have := straightDepth_lt (show 1 - s < 1 by linarith)
        norm_num [straightDepth] at this ⊢
        linarith
      have hd3 : straightDepth (1 - s) ≤ 3 := by
        have := straightDepth_le (show 4 / 7 ≤ 1 - s by linarith)
        norm_num [straightDepth] at this ⊢
        linarith
      linarith [turnRise_lt_neg_one ⟨hd1, hd3⟩]
  rcases lt_or_ge (9 / 10) s with h9 | h9
  · refine isOutside_below ha ?_ ?_
    · simp [hy, edgeBox]
      nlinarith
    · simp [turnBox, eB]
      have h15 : 63 / 8 ≤ straightDepth (1 - s) := by
        have := straightDepth_le (show 1 - s ≤ 1 / 10 by linarith)
        norm_num [straightDepth] at this ⊢
        linarith
      rw [(turn_outer h15).2]
      linarith
  have hx : 16 < edgeAcross 5 s := by
    rw [edgeAcross_five_le h9, smoothStep_of_ge (by norm_num) h.le]
    norm_num
  rcases le_or_gt s (2 / 3) with h' | h'
  · have h7 := straightDepth_le_seven (s := 1 - s) (by linarith)
    rcases le_or_gt (4 / 7) s with h4 | h4
    · refine isOutside_right ha ?_ ?_
      · simp [edgeBox]
        linarith
      · have h13 : 13 / 4 ≤ straightDepth (1 - s) := by
          have := straightDepth_le (show 1 - s ≤ 3 / 7 by linarith)
          norm_num [straightDepth] at this ⊢
          linarith
        simp [turnBox, eA, (turn_middle ⟨h13, h7⟩).1]
        linarith
    rcases lt_or_ge 1 (turnSide (straightDepth (1 - s))) with hA1 | hA1
    · refine isOutside_right ha ?_ ?_
      · simp [edgeBox]
        linarith
      · simp [turnBox, eA]
        linarith
    · refine isOutside_above ha ?_ ?_
      · simp [hy, edgeBox]
        nlinarith
      · simp [turnBox, eB]
        have h52 : 5 / 2 ≤ straightDepth (1 - s) := by
          have := straightDepth_le (show 1 - s ≤ 4 / 7 by linarith)
          norm_num [straightDepth] at this ⊢
          linarith
        nlinarith [turnRise_nonpos (v := straightDepth (1 - s)) ⟨by linarith, h7⟩]
  have h7 := seven_lt_straightDepth (s := 1 - s) (by linarith)
  rcases lt_or_ge 1 (turnSide (straightDepth (1 - s))) with hA1 | hA1
  · refine isOutside_right ha ?_ ?_
    · simp [edgeBox]
      linarith
    · simp [turnBox, eA]
      linarith
  · refine isOutside_below ha ?_ ?_
    · simp [hy, edgeBox]
      nlinarith
    · simp [turnBox, eB]
      linarith [le_turnSide_add_turnRise h7]

/-- The member meets the rectangles only where its legs are attached. -/
theorem family_avoids (ha : a ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e top, (r, e) ∈ edgeLegs c top → s ≠ level e) : IsOutside a r c s := by
  have h0 : ∀ top, (r, false) ∈ edgeLegs c top → s ≠ 0 := fun top ht => h false top ht
  have h1 : ∀ top, (r, true) ∈ edgeLegs c top → s ≠ 1 := fun top ht => h true top ht
  fin_cases r
  · exact outside_lines ha hs (.inl ⟨rfl, fun e => h1 false (by subst e; decide)⟩)
  · exact outside_lines ha hs (.inr ⟨rfl, fun e => h0 true (by subst e; decide)⟩)
  · exact outside_two ha hs (fun e => h0 true (by subst e; decide))
      fun e => h1 false (by subst e; decide)
  · exact outside_three ha hs fun e => h1 false (by subst e; decide)
  · exact outside_four ha hs (fun e => h0 true (by subst e; decide))
      fun e => h1 false (by subst e; decide)
  · exact outside_five ha hs fun e => h0 true (by subst e; decide)

/-! ### The member is a diagram -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A M N : C}

theorem contDiff_familyAcross (a : ℝ) (r : Fin 6) : ContDiff ℝ ∞ (familyAcross a r) :=
  (contDiff_const.mul (contDiff_edgeAcross r)).add (contDiff_const.mul (contDiff_turnedAcross r))

theorem contDiff_familyHeight (a : ℝ) (r : Fin 6) : ContDiff ℝ ∞ (familyHeight a r) :=
  (contDiff_const.mul (contDiff_edgeHeight r)).add (contDiff_const.mul (contDiff_turnedHeight r))

theorem deriv_family (a : ℝ) (r : Fin 6) (s : ℝ) :
    deriv (familyAcross a r) s =
        (1 - a) * deriv (edgeAcross r) s + a * deriv (turnedAcross r) s ∧
      deriv (familyHeight a r) s =
        (1 - a) * deriv (edgeHeight r) s + a * deriv (turnedHeight r) s :=
  ⟨((((contDiff_edgeAcross r).differentiable (by simp) s).hasDerivAt.const_mul (1 - a)).add
      (((contDiff_turnedAcross r).differentiable (by simp) s).hasDerivAt.const_mul a)).deriv,
    ((((contDiff_edgeHeight r).differentiable (by simp) s).hasDerivAt.const_mul (1 - a)).add
      (((contDiff_turnedHeight r).differentiable (by simp) s).hasDerivAt.const_mul a)).deriv⟩

theorem familyAcross_ends (a : ℝ) :
    familyAcross a 0 1 = 30 ∧ familyAcross a 1 0 = 30 ∧ familyAcross a 2 0 = 28 ∧
      familyAcross a 2 1 = 26 - 11 / 2 * a ∧ familyAcross a 3 1 = 15 - 5 * a ∧
      familyAcross a 4 0 = 13 - 4 * a ∧ familyAcross a 4 1 = 24 - 9 / 2 * a ∧
      familyAcross a 5 0 = 15 - 5 * a := by
  obtain ⟨t₀, t₁, t₂, t₂', t₃, t₄, t₄', t₅⟩ := turnedPoint_ends
  obtain ⟨e₀, e₁, e₂, e₂', e₃, e₄, e₄', e₅⟩ := edgeCurvePoint_ends
  simp only [turnedPoint, Prod.mk.injEq] at t₀ t₁ t₂ t₂' t₃ t₄ t₄' t₅
  simp only [edgeCurvePoint, Prod.mk.injEq] at e₀ e₁ e₂ e₂' e₃ e₄ e₄' e₅
  simp only [familyAcross, t₀.1, t₁.1, t₂.1, t₂'.1, t₃.1, t₄.1, t₄'.1, t₅.1, e₀.1, e₁.1, e₂.1,
    e₂'.1, e₃.1, e₄.1, e₄'.1, e₅.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem deriv_familyHeight_ends (ha : a ∈ Icc (0 : ℝ) 1) {r : Fin 6} {e : Bool}
    (h : ∃ c top, (r, e) ∈ edgeLegs c top) : 0 < deriv (familyHeight a r) (level e) := by
  obtain ⟨d₀, d₁, d₂, d₂', d₃, d₄, d₄', d₅⟩ := deriv_turnedHeight_ends
  rw [(deriv_family a r (level e)).2]
  suffices 0 < deriv (edgeHeight r) (level e) ∧ 0 < deriv (turnedHeight r) (level e) by
    linarith [mix_lt ha this.1 this.2]
  obtain ⟨c, top, hb⟩ := h
  fin_cases c <;> cases top <;> cases e <;> simp [edgeLegs] at hb
  all_goals rcases hb with rfl | rfl
  all_goals refine ⟨by norm_num [edgeHeight, deriv_quadHeight, level], ?_⟩
  all_goals simp [level, *]

/-- The ends of the member which are attached to the coupons. -/
theorem family_attached (ha : a ∈ Icc (0 : ℝ) 1) (c : Fin 3) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧
      (∀ x ∈ xs, x ∈ Ioo (familyBox a c).left ((familyBox a c).left + (familyBox a c).width)) ∧
      List.Forall₂ (fun b x => familyAcross a b.1 (level b.2) = x ∧
        familyHeight a b.1 (level b.2) = (familyBox a c).base top ∧
        0 < outward top * (-outward b.2 * deriv (familyHeight a b.1) (level b.2)))
        (edgeLegs c top) xs := by
  refine ⟨(edgeLegs c top).map fun b => familyAcross a b.1 (level b.2), ?_, ?_,
    List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun b hb => ⟨rfl, familyHeight_leg c top hb, ?_⟩)⟩
  · obtain ⟨x₀, x₁, x₂, x₂', x₃, x₄, x₄', x₅⟩ := familyAcross_ends a
    obtain ⟨a0, a1⟩ := ha
    refine List.Pairwise.sortedLT ?_
    fin_cases c <;> cases top <;> simp [edgeLegs, level, *]
    all_goals linarith
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨x₀, x₁, x₂, x₂', x₃, x₄, x₄', x₅⟩ := familyAcross_ends a
    obtain ⟨a0, a1⟩ := ha
    fin_cases c <;> cases top <;> simp [edgeLegs] at hb
    all_goals rcases hb with rfl | rfl
    all_goals simp [familyBox, edgeBox, turnBox, level, *]
    all_goals constructor <;> linarith
  · have h := deriv_familyHeight_ends ha ⟨c, top, hb⟩
    fin_cases c <;> cases top <;> simp [edgeLegs] at hb
    all_goals rcases hb with rfl | rfl
    all_goals simpa [outward] using h

/-- The member stays inside, but for its free ends. -/
theorem family_mem (ha : a ∈ Icc (0 : ℝ) 1) (r : Fin 6) (hs : s ∈ Icc (0 : ℝ) 1) :
    familyAcross a r s ∈ Ioo (0 : ℝ) 40 ∧
      (familyHeight a r s ∈ Ioo (0 : ℝ) 40 ∨ ∃ e, edgeGraph.IsFree (r, e) ∧ s = level e) := by
  obtain ⟨⟨hx, hx'⟩, hy⟩ := edge_mem r hs
  obtain ⟨⟨tx, tx'⟩, ty⟩ := turn_mem r hs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := mix_lt ha hx tx
    simp only [familyAcross]
    linarith
  · have := mix_lt ha hx' tx'
    simp only [familyAcross]
    linarith
  have free : ((r = 0 ∧ s = 0) ∨ (r = 1 ∧ s = 1) ∨ (r = 3 ∧ s = 0) ∨ (r = 5 ∧ s = 1)) →
      ∃ e, edgeGraph.IsFree (r, e) ∧ s = level e := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨false, (edge_isFree_iff _).2 (Or.inl rfl), rfl⟩
    · exact ⟨true, (edge_isFree_iff _).2 (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨false, (edge_isFree_iff _).2 (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨true, (edge_isFree_iff _).2 (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
  rcases hy with ⟨hy, hy'⟩ | he
  · rcases ty with ⟨ty, ty'⟩ | he
    · left
      simp only [familyHeight, mem_Ioo]
      constructor
      · linarith [mix_lt ha hy ty]
      · linarith [mix_lt ha hy' ty']
    · exact .inr (free he)
  · exact .inr (free he)

/-- The free ends of the member are those of the edge. -/
theorem family_free (a : ℝ) (b : Fin 6 × Bool) (hb : edgeGraph.IsFree b) :
    familyAcross a b.1 (level b.2) = edgeAcross b.1 (level b.2) ∧
      familyHeight a b.1 (level b.2) = edgeHeight b.1 (level b.2) ∧
      ∀ᶠ s in 𝓝 (level b.2), turnedAcross b.1 s = edgeAcross b.1 (level b.2) := by
  obtain ⟨g₁, g₂⟩ := turn_free b hb
  refine ⟨?_, ?_, g₂⟩
  · rw [familyAcross, g₂.self_of_nhds]
    ring
  · rw [familyHeight, g₁]
    ring

/-- **The member between the two pictures is a diagram.** -/
theorem edgeTurnFamily_isGood (ha : a ∈ Icc (0 : ℝ) 1) (vM : M ⟶ A ⊗ M) (vN : N ⟶ A ⊗ N)
    (p : A ⊗ A ⟶ 𝟙_ C) :
    (edgeTurnFamily a).IsGood (edgeColouring vM vN p) (stripEnds M N) (stripEnds M N) := by
  refine isGood_gridCurves_of_apart (fun _ => rfl) (contDiff_familyAcross a)
    (contDiff_familyHeight a) (fun r s hs e₂ e₁ => ?_) (fun r r' s hs t ht e₁ e₂ => ?_) ?_ ?_
    (fun r c s hs hx hy => ?_) (family_attached ha) (fun r s hs => ?_) (fun b hb => ?_) ?_
  · rw [(deriv_family a r s).1] at e₁
    rw [(deriv_family a r s).2] at e₂
    exact edgeTurn_regular r hs ⟨1 - a, a, sub_nonneg.2 ha.2, ha.1, by ring,
      Prod.ext (by simpa using e₁) (by simpa using e₂)⟩
  · by_contra hne
    simp only [familyAcross, familyHeight] at e₁ e₂
    refine edgeTurn_apart r r' hs ht (fun e e' => hne ⟨e, e'⟩) ⟨1 - a, a, sub_nonneg.2 ha.2, ha.1,
      by ring, Prod.ext ?_ ?_⟩
    · simp [edgeCurvePoint, turnedPoint]
      linarith
    · simp [edgeCurvePoint, turnedPoint]
      linarith
  · show ∀ c : Fin 3, _
    intro c
    have a0 := ha.1
    have a1 := ha.2
    fin_cases c <;> simp [familyBox, edgeBox, turnBox] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith
  · show ∀ c c' : Fin 3, _
    intro c c' hne
    have a0 := ha.1
    have a1 := ha.2
    fin_cases c <;> fin_cases c' <;> first
      | exact absurd rfl hne
      | (simp [familyBox, edgeBox, turnBox]
         first
          | (left; left; nlinarith)
          | (left; right; nlinarith)
          | (right; left; nlinarith)
          | (right; right; nlinarith))
  · by_contra hno
    refine family_avoids ha hs (fun e top ht hse => hno ⟨e, top, ht, hse, ?_⟩) ⟨hx, hy⟩
    subst hse
    exact familyHeight_leg c top ht
  · exact family_mem ha r hs
  · obtain ⟨top, z, hz, hc, hd, h₁, h₂, h₃⟩ := edge_free vM vN p b hb
    obtain ⟨g₁, g₂, g₃⟩ := family_free a b hb
    refine ⟨top, z, hz, hc, hd, g₁.trans h₁, g₂.trans h₂, ?_⟩
    filter_upwards [h₃, eventually_nhdsWithin_of_eventually_nhds g₃] with s k k'
    show (1 - a) * edgeAcross b.1 s + a * turnedAcross b.1 s = _
    rw [k, k', h₁]
    ring
  · intro top z hz
    obtain ⟨b, hb, e⟩ := (edgeCurves_isGood vM vN p).covered top z hz
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨g₁, g₂, -⟩ := family_free a b hb
    exact ⟨b, hb, g₁.trans (by linarith), g₂.trans (by linarith)⟩

end DefectTQFT.FRS

end
