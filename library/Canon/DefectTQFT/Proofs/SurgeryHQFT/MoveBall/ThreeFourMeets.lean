/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ThreeFourRows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltSlabs

/-!
# Where the drawing of the three cells of `{3, 4}` crosses itself

Three times two branches are seen at one place: a loop passes the middle of the face beside it at
the share `5 / 17` over cell `0` and at the share `9 / 13` under cell `1`, and the column turns
past two verticals in the third gap.  So three windows hold the double points, and at each of
them the pairing at a right angle to the direction tells that the strand from the turn is nearer.

## Main definitions

* `DefectTQFT.MoveBall.threeWindow`, `DefectTQFT.MoveBall.threeWindows`: the windows.

## Main results

* `DefectTQFT.MoveBall.exists_window_three`: the double points are in the windows.
* `DefectTQFT.MoveBall.pair_three2`, `DefectTQFT.MoveBall.pair_three5`,
  `DefectTQFT.MoveBall.pair_three7`: which branch is nearer in the slabs of the three crossings.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open DefectTQFT.MoveBall (Bands EndTurns)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open PatternPlan (TiltIndex IsRunning tiltBranch tiltLeg tiltTimes tiltPlane)

/-- The heights around the three crossings. -/
def threeWindow : Fin 3 → ℝ × ℝ :=
  ![(1 / 2 + 14 / 10000, 1 / 2 + 172 / 100000), (229 / 100, 271 / 100),
    (3497 / 1000, 34973 / 10000)]

/-- **The windows of the side of three cells**, in the column. -/
def threeWindows : Finset (ℝ × ℝ) :=
  Finset.univ.image fun n => (columnLevel (threeWindow n).1, columnLevel (threeWindow n).2)

theorem exists_window {z : ℝ} (n : Fin 3) (h : z ∈ Ioo (threeWindow n).1 (threeWindow n).2) :
    ∃ w ∈ threeWindows, columnLevel z ∈ Ioo w.1 w.2 :=
  ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ n), strictMono_columnLevel h.1,
    strictMono_columnLevel h.2⟩

variable {cut : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
  true).card × Fin 4 → ℝ} (hrun : IsRunning threeFour_places_mem true true cut)

include hrun in
/-- **A turn of the side of three cells is at its peak.** -/
theorem turn_three {t : Fin 3} {j : Fin 4} (hb : threeFourBend (threeCell t) j = true) :
    threeFourPlan.legZ (missed {3, 4} true (threeLeg t j).1) (threeLeg t j).2
        (threeFourPlan.turnTime (missed {3, 4} true (threeLeg t j).1) (threeLeg t j).2) =
      threeFourMiddle (threeCell t) + outward (threeFourUp (threeCell t) j) * threePeak t j := by
  rw [missed_threeLeg, threeLeg_snd]
  exact legZ_turn_threeFour (threeCell_mem t) ((isTurned_threeFourPlan _ _).2 hb) hrun

include hrun in
/-- A turn away from two heights. -/
theorem turn_notMem_three {z z' : ℝ}
    (c : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      true).card × Fin 4)
    (hn : threeFourPlan.IsTurned (missed {3, 4} true c.1) c.2)
    (hz : ∀ t j, threeFourBend (threeCell t) j = true → threeLeg t j = c →
      ∀ p ∈ Icc (threeFourLoop (threeCell t)) (1 / 160 : ℝ),
        threeFourMiddle (threeCell t) + outward (threeFourUp (threeCell t) j) * p < z ∨
          z' < threeFourMiddle (threeCell t) + outward (threeFourUp (threeCell t) j) * p) :
    threeFourPlan.legZ (missed {3, 4} true c.1) c.2
      (threeFourPlan.turnTime (missed {3, 4} true c.1) c.2) ∉ Icc z z' := by
  obtain ⟨t, j, rfl⟩ := exists_threeLeg c
  have hb := (isTurned_threeLeg t j).1 hn
  rw [turn_three hrun hb]
  rintro ⟨h₀, h₁⟩
  rcases hz t j hb rfl _ (threePeak_mem hb) with h' | h' <;> linarith

/-- Coupons away from two heights. -/
theorem bands_three {z z' : ℝ}
    (hz : ∀ t : Fin 3, threeFourMiddle (threeCell t) + threeRate t / 1000 < z ∨
      z' < threeFourMiddle (threeCell t) - threeRate t / 1000)
    (t : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      true).card) :
    middleLevel (threeFourPlan.places.symm (missed {3, 4} true t)) +
        |threeFourPlan.couponRate (threeFourPlan.places.symm (missed {3, 4} true t))| / 1000 < z ∨
      z' < middleLevel (threeFourPlan.places.symm (missed {3, 4} true t)) -
        |threeFourPlan.couponRate (threeFourPlan.places.symm (missed {3, 4} true t))| / 1000 := by
  obtain ⟨t', j, e⟩ := exists_threeLeg (t, 0)
  rw [show t = (threeLeg t' j).1 from (congrArg Prod.fst e).symm, missed_threeLeg,
    middleLevel_threeFourPlan, abs_rate_threeFour]
  convert hz t' using 3 <;> fin_cases t' <;> simp [threeCell, threeRate]

/-- **Where an offset is that part of the offset of the face** a leg is that share of the way from
the middle of its quadrilateral to the middle of the face. -/
theorem IsAt.plane_of_offset {x : ThreeName} {z u : ℝ} (ha : IsAt x z u) {c : ℝ}
    (hc : c < 199 / 200)
    (hT : 3 / 50 * threeFourReach (threeCell x.1) <
      |c * threeFourOffset (threeCell x.1) x.2.1|)
    (h : threeOffset x u = c * threeFourOffset (threeCell x.1) x.2.1) :
    tiltPlane threeFour_places_mem (threeBranch x) u =
      quadMiddle (threeFourPlan.places.symm (threeCell x.1)) + c •
        (threeFourSpot (threeCell x.1) x.2.1 -
          quadMiddle (threeFourPlan.places.symm (threeCell x.1))) := by
  obtain ⟨hu, he⟩ := (PatternPlan.legOffset_eq_iff_share isCoreTilt_threeFourPlan
    isSteep_threeFourPlan.slow (abs_faceOffset_threeFourPlan _) hT
    (by rw [faceOffset_threeFourPlan]) hc ha.mem).1 h
  rw [tiltPlane_threeBranch, PatternPlan.plane_ray ⟨by linarith, ha.mem.2⟩, he,
    DefectTQFT.MoveBall.rayShare_of_le hc.le, ← faceSpot_threeFourPlan, PatternPlan.faceSpot,
    place_zero_eq, add_sub_cancel_left]

/-- After its turn a leg with the offset of its face is over the middle of it. -/
theorem IsAt.plane_of_offset_face {x : ThreeName} {z u : ℝ} (ha : IsAt x z u)
    (hs' : x.2.2 = true) (hb : threeFourBend (threeCell x.1) x.2.1 = true)
    (hne : threeFourOffset (threeCell x.1) x.2.1 ≠ 0)
    (h : threeOffset x u = threeFourOffset (threeCell x.1) x.2.1) :
    tiltPlane threeFour_places_mem (threeBranch x) u = threeFourSpot (threeCell x.1) x.2.1 := by
  have hu : u ∈ Icc (4 / 5 : ℝ) 1 := by
    have := (PatternPlan.turnTime_spec isCoreTilt_threeFourPlan isSteep_threeFourPlan
      ((isTurned_threeFourPlan _ _).2 hb)).1.1
    exact ⟨by linarith [ha.second hs'], ha.mem.2⟩
  rw [threeOffset, PatternPlan.legOffset_ray hu, ← faceOffset_threeFourPlan] at h
  rw [← faceOffset_threeFourPlan] at hne
  rw [tiltPlane_threeBranch, PatternPlan.plane_ray hu,
    (mul_eq_right₀ hne).1 h, one_smul, ← faceSpot_threeFourPlan, PatternPlan.faceSpot]

section Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {d : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true true).DualData
    C}
  {A B : Boundary C} {E : EndTurns}
  (h : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
    true).IsDrawnBy ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E) cut d A B)

include hrun h in
/-- Two branches seen at one place in a slab, from what their points are. -/
theorem pair_three [RightRigidCategory C] {n : ℕ} (e : Fin n → ThreeName) (hv : ∀ a, (e a).IsValid)
    {z z' : ℝ} (q : Fin n → Fin n → Prop)
    (hq : ∀ a a', a ≠ a' → ∀ w ∈ Icc z z', ∀ u u', IsAt (e a) w u → IsAt (e a') w u' →
      (PatternPlan.bands isTurning_threeFourPlan).along w
          (tiltPlane threeFour_places_mem (threeBranch (e a)) u) =
        (PatternPlan.bands isTurning_threeFourPlan).along w
          (tiltPlane threeFour_places_mem (threeBranch (e a')) u') →
      (PatternPlan.bands isTurning_threeFourPlan).aside w
        (tiltPlane threeFour_places_mem (threeBranch (e a)) u -
          tiltPlane threeFour_places_mem (threeBranch (e a')) u') < 0 → q a a')
    (a a' : Fin n) (hne : a ≠ a') (u : ℝ)
    (hu : u ∈ tiltTimes threeFour_places_mem cut (threeBranch (e a))) (u' : ℝ)
    (hu' : u' ∈ tiltTimes threeFour_places_mem cut (threeBranch (e a')))
    (he : threeFourPlan.legZ (missed {3, 4} true
          (tiltLeg threeFour_places_mem (threeBranch (e a))).1)
        (tiltLeg threeFour_places_mem (threeBranch (e a))).2 u =
      threeFourPlan.legZ (missed {3, 4} true
          (tiltLeg threeFour_places_mem (threeBranch (e a'))).1)
        (tiltLeg threeFour_places_mem (threeBranch (e a'))).2 u')
    (hw : threeFourPlan.legZ (missed {3, 4} true
          (tiltLeg threeFour_places_mem (threeBranch (e a))).1)
        (tiltLeg threeFour_places_mem (threeBranch (e a))).2 u ∈ Icc z z')
    (halong : (PatternPlan.bands isTurning_threeFourPlan).along (threeFourPlan.legZ
        (missed {3, 4} true (tiltLeg threeFour_places_mem (threeBranch (e a))).1)
        (tiltLeg threeFour_places_mem (threeBranch (e a))).2 u)
      (tiltPlane threeFour_places_mem (threeBranch (e a)) u -
        tiltPlane threeFour_places_mem (threeBranch (e a')) u') = 0)
    (haside : (PatternPlan.bands isTurning_threeFourPlan).aside (threeFourPlan.legZ
        (missed {3, 4} true (tiltLeg threeFour_places_mem (threeBranch (e a))).1)
        (tiltLeg threeFour_places_mem (threeBranch (e a))).2 u)
      (tiltPlane threeFour_places_mem (threeBranch (e a)) u -
        tiltPlane threeFour_places_mem (threeBranch (e a')) u') < 0) : q a a' := by
  rw [PatternPlan.along_sub, sub_eq_zero] at halong
  exact hq a a' hne _ hw u u' (isAt_of_mem hrun h (hv a) hu rfl)
    (isAt_of_mem hrun h (hv a') hu' he.symm) halong haside

include hrun in
omit h in
/-- **Which branch is nearer where the loop of cell `0` crosses**: that from the turn. -/
theorem pair_three2 (a a' : Fin 5) (hne : a ≠ a') (w : ℝ)
    (hw : w ∈ Icc (threeLevel 2) (threeLevel 3)) (u u' : ℝ) (ha : IsAt (threeRow2 a) w u)
    (ha' : IsAt (threeRow2 a') w u')
    (he : (PatternPlan.bands isTurning_threeFourPlan).along w
        (tiltPlane threeFour_places_mem (threeBranch (threeRow2 a)) u) =
      (PatternPlan.bands isTurning_threeFourPlan).along w
        (tiltPlane threeFour_places_mem (threeBranch (threeRow2 a')) u'))
    (hside : (PatternPlan.bands isTurning_threeFourPlan).aside w
      (tiltPlane threeFour_places_mem (threeBranch (threeRow2 a)) u -
        tiltPlane threeFour_places_mem (threeBranch (threeRow2 a')) u') < 0) :
    a.1 = 3 ∧ a'.1 = 2 := by
  obtain ⟨w₀, w₁⟩ := hw
  simp [threeLevel] at w₀ w₁
  have hband : ∀ x : ThreeName, x.1 = 0 → ∀ v,
      (PatternPlan.bands isTurning_threeFourPlan).along w
          (tiltPlane threeFour_places_mem (threeBranch x) v) = threeOffset x v + 9 / 4 := by
    intro x hx v
    have := along_threeBand x (z := w)
      (by rw [hx]; simp [threeCell, threeFourMiddle, abs_le]; constructor <;> linarith) v
    simpa [hx] using this
  have hG : ∀ v, IsAt (2, 2, false) w v → (PatternPlan.bands isTurning_threeFourPlan).along w
      (tiltPlane threeFour_places_mem (threeBranch (2, 2, false)) v) = -2 := fun v hv => by
    rw [hv.plane_eq (by simp [threeCell, threeFourMiddle, lt_abs]; right; linarith),
      along_threeFour_low (by linarith)]
    simp [threeCell, threeFourSpot]; norm_num
  have hS : ∀ v, IsAt (0, 1, false) w v →
      threeOffset (0, 1, false) v ∈ Icc (-7 / 12 : ℝ) (17 / 200) := fun v hv => by
    have := hv.offset_mem
    simp [threeCell, threeFourReach, threeFourOffset] at this ⊢
    obtain ⟨b₀, b₁⟩ := this
    constructor <;> rcases b₀ with b₀ | b₀ <;> rcases b₁ with b₁ | b₁ <;> linarith
  have hQ : ∀ v, IsAt (0, 3, false) w v →
      threeOffset (0, 3, false) v ∈ Icc (-7 / 12 : ℝ) (17 / 12) := fun v hv => by
    have := hv.offset_mem
    simp [threeCell, threeFourReach, threeFourOffset] at this ⊢
    obtain ⟨b₀, b₁⟩ := this
    constructor <;> rcases b₀ with b₀ | b₀ <;> rcases b₁ with b₁ | b₁ <;> linarith
  have hV : ∀ v, IsAt (0, 0, true) w v → threeOffset (0, 0, true) v = 5 / 12 := fun v hv => by
    rw [hv.offset_past hrun rfl
      (by simp [threeCell, threeFourUp, threeFourMiddle, outward]; linarith)]
    simp [threeCell, threeFourOffset]
  have hQ' : ∀ v, IsAt (0, 3, true) w v → threeOffset (0, 3, true) v = 17 / 12 := fun v hv => by
    rw [hv.offset_second hrun rfl rfl
      (by simp [threeCell, threeFourUp, threeFourMiddle, outward]; linarith)]
    simp [threeCell, threeFourOffset]
  have hSQ : ∀ v v', IsAt (0, 1, false) w v → IsAt (0, 3, false) w v' →
      threeOffset (0, 1, false) v < threeOffset (0, 3, false) v' := fun v v' hv hv' =>
    IsAt.offset_lt (t := 0) (j := 3) rfl hv hv'
  have hQQ : ∀ v v', IsAt (0, 3, false) w v → IsAt (0, 3, true) w v' →
      threeOffset (0, 3, false) v < threeOffset (0, 3, true) v' := fun v v' hv hv' =>
    IsAt.offset_lt_self hrun (t := 0) (j := 3) rfl rfl hv hv'
      (by simp [threeCell, threeFourUp, threeFourMiddle, threeFourLoop, outward]; linarith)
  have hX : ∀ v v', IsAt (0, 3, false) w v → IsAt (0, 0, true) w v' →
      threeOffset (0, 3, false) v = 5 / 12 →
      0 ≤ (PatternPlan.bands isTurning_threeFourPlan).aside w
        (tiltPlane threeFour_places_mem (threeBranch (0, 3, false)) v -
          tiltPlane threeFour_places_mem (threeBranch (0, 0, true)) v') := fun v v' hv hv' e => by
    rw [hv.plane_of_offset (c := 5 / 17) (by norm_num)
      (by simp [threeCell, threeFourOffset, threeFourReach]; norm_num)
      (by rw [e]; simp [threeCell, threeFourOffset]; norm_num)]
    have e' : tiltPlane threeFour_places_mem (threeBranch (0, 0, true)) v' = (8 / 3, 0) := by
      rw [hv'.plane_of_offset_face rfl rfl (by simp [threeCell, threeFourOffset])
        (by rw [hV v' hv']; simp [threeCell, threeFourOffset])]
      simp [threeCell, threeFourSpot]
    rw [e', aside_threeFourPlan, gapTime_eq_zero (by simp [gapLow]; linarith),
      gapTime_eq_zero (by simp [gapLow]; linarith)]
    simp [threeCell, threeFourSpot, threeFourPlan, quadMiddle]; norm_num
  have key : ∀ b b' : Fin 5, b < b' → (b, b') ≠ (2, 3) → ∀ v v', IsAt (threeRow2 b) w v →
      IsAt (threeRow2 b') w v' → (PatternPlan.bands isTurning_threeFourPlan).along w
          (tiltPlane threeFour_places_mem (threeBranch (threeRow2 b)) v) <
        (PatternPlan.bands isTurning_threeFourPlan).along w
          (tiltPlane threeFour_places_mem (threeBranch (threeRow2 b')) v') := by
    intro b b' hlt hne v v' hv hv'
    fin_cases b <;> fin_cases b' <;> first
      | exact absurd hlt (by decide)
      | exact absurd rfl hne
      | skip
    all_goals simp only [threeRow2, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] at hv hv' ⊢
    all_goals first
      | rw [hG v hv, hband _ rfl]
      | rw [hband _ rfl, hband _ rfl, add_lt_add_iff_right]
    · linarith [(hS _ hv').1]
    · linarith [(hQ _ hv').1]
    · linarith [hV _ hv']
    · linarith [hQ' _ hv']
    · exact hSQ _ _ hv hv'
    · exact lt_of_le_of_lt (hS _ hv).2 ((hV _ hv').symm ▸ by norm_num)
    · exact lt_of_le_of_lt (hS _ hv).2 ((hQ' _ hv').symm ▸ by norm_num)
    · exact hQQ _ _ hv hv'
    · exact (hV _ hv).trans_lt ((hQ' _ hv').symm ▸ by norm_num)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · by_cases h23 : (a, a') = (2, 3)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h23
      simp only [threeRow2, Fin.isValue, Matrix.cons_val] at ha ha' he hside
      rw [hband _ rfl, hband _ rfl, add_left_inj, hV _ ha'] at he
      exact absurd hside (hX _ _ ha ha' he).not_gt
    · exact absurd he (key a a' hlt h23 u u' ha ha').ne
  · by_cases h23 : (a', a) = (2, 3)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h23
      exact ⟨rfl, rfl⟩
    · exact absurd he (key a' a hlt h23 u' u ha' ha).ne'

omit hrun h in
/-- **Which branch is nearer in the third gap**: that from the turn. -/
theorem pair_three5 (a a' : Fin 3) (hne : a ≠ a') (w : ℝ)
    (hw : w ∈ Icc (threeLevel 5) (threeLevel 6)) (u u' : ℝ) (ha : IsAt (threeRow5 a) w u)
    (ha' : IsAt (threeRow5 a') w u')
    (he : (PatternPlan.bands isTurning_threeFourPlan).along w
        (tiltPlane threeFour_places_mem (threeBranch (threeRow5 a)) u) =
      (PatternPlan.bands isTurning_threeFourPlan).along w
        (tiltPlane threeFour_places_mem (threeBranch (threeRow5 a')) u'))
    (hside : (PatternPlan.bands isTurning_threeFourPlan).aside w
      (tiltPlane threeFour_places_mem (threeBranch (threeRow5 a)) u -
        tiltPlane threeFour_places_mem (threeBranch (threeRow5 a')) u') < 0) :
    a.1 = 2 ∧ a'.1 = 1 := by
  obtain ⟨w₀, w₁⟩ := hw
  simp [threeLevel] at w₀ w₁
  have hf : ∀ b v, IsAt (threeRow5 b) w v →
      tiltPlane threeFour_places_mem (threeBranch (threeRow5 b)) v =
        threeFourSpot (threeCell (threeRow5 b).1) (threeRow5 b).2.1 := fun b v hv => hv.plane_eq
    (by
      rw [lt_abs]
      fin_cases b <;> simp [threeRow5, threeCell, threeFourMiddle] <;>
        first | (left; linarith) | (right; linarith))
  rw [hf a u ha, hf a' u' ha', along_threeFourPlan, along_threeFourPlan] at he
  rw [hf a u ha, hf a' u' ha', aside_threeFourPlan] at hside
  obtain ⟨g₀, g₁⟩ := gapTime_mem 2 w
  have g₃ : gapTime 3 w = 0 := gapTime_eq_zero (by simp [gapLow]; linarith)
  rw [g₃] at he hside
  fin_cases a <;> fin_cases a' <;> first
    | exact absurd rfl hne
    | exact ⟨rfl, rfl⟩
    | (exfalso
       simp [threeRow5, threeCell, threeFourSpot] at he hside
       linarith)

include hrun in
omit h in
/-- **Which branch is nearer under cell `1`**: that from the turn. -/
theorem pair_three7 (a a' : Fin 5) (hne : a ≠ a') (w : ℝ)
    (hw : w ∈ Icc (threeLevel 7) (threeLevel 8)) (u u' : ℝ) (ha : IsAt (threeRow7 a) w u)
    (ha' : IsAt (threeRow7 a') w u')
    (he : (PatternPlan.bands isTurning_threeFourPlan).along w
        (tiltPlane threeFour_places_mem (threeBranch (threeRow7 a)) u) =
      (PatternPlan.bands isTurning_threeFourPlan).along w
        (tiltPlane threeFour_places_mem (threeBranch (threeRow7 a')) u'))
    (hside : (PatternPlan.bands isTurning_threeFourPlan).aside w
      (tiltPlane threeFour_places_mem (threeBranch (threeRow7 a)) u -
        tiltPlane threeFour_places_mem (threeBranch (threeRow7 a')) u') < 0) :
    a.1 = 3 ∧ a'.1 = 2 := by
  obtain ⟨w₀, w₁⟩ := hw
  simp [threeLevel] at w₀ w₁
  have hband : ∀ x : ThreeName, x.1 = 1 → ∀ v,
      (PatternPlan.bands isTurning_threeFourPlan).along w
          (tiltPlane threeFour_places_mem (threeBranch x) v) = threeOffset x v + -3 / 4 := by
    intro x hx v
    have := along_threeBand x (z := w)
      (by rw [hx]; simp [threeCell, threeFourMiddle, abs_le]; constructor <;> linarith) v
    simpa [hx] using this
  have hF : ∀ v, IsAt (2, 3, false) w v → (PatternPlan.bands isTurning_threeFourPlan).along w
      (tiltPlane threeFour_places_mem (threeBranch (2, 3, false)) v) = 4 / 3 := fun v hv => by
    rw [hv.plane_eq (by simp [threeCell, threeFourMiddle, lt_abs]; left; linarith),
      along_threeFour_top (by linarith)]
    simp [threeCell, threeFourSpot]; norm_num
  have hA : ∀ v, IsAt (1, 1, false) w v →
      threeOffset (1, 1, false) v ∈ Icc (-1 / 4 : ℝ) (19 / 200) := fun v hv => by
    have := hv.offset_mem
    simp [threeCell, threeFourReach, threeFourOffset] at this ⊢
    obtain ⟨b₀, b₁⟩ := this
    constructor <;> rcases b₀ with b₀ | b₀ <;> rcases b₁ with b₁ | b₁ <;> linarith
  have hB : ∀ v, IsAt (1, 3, false) w v →
      threeOffset (1, 3, false) v ∈ Icc (-1 / 4 : ℝ) (39 / 250) := fun v hv => by
    have h₁ := IsAt.offset_le_sample_one hrun hv (by linarith)
    have h₀ := hv.offset_mem.1
    simp [threeCell, threeFourReach, threeFourOffset] at h₀ ⊢
    exact ⟨by rcases h₀ with b | b <;> linarith, h₁⟩
  have hB' : ∀ v, IsAt (1, 3, true) w v →
      threeOffset (1, 3, true) v ∈ Icc (-1 / 4 : ℝ) (13 / 12) := fun v hv => by
    have := hv.offset_mem
    simp [threeCell, threeFourReach, threeFourOffset] at this ⊢
    obtain ⟨b₀, b₁⟩ := this
    constructor <;> rcases b₀ with b₀ | b₀ <;> rcases b₁ with b₁ | b₁ <;> linarith
  have hV : ∀ v, IsAt (1, 0, true) w v → threeOffset (1, 0, true) v = 3 / 4 := fun v hv => by
    rw [hv.offset_past hrun rfl
      (by simp [threeCell, threeFourUp, threeFourMiddle, outward]; linarith)]
    simp [threeCell, threeFourOffset]
  have hAB : ∀ v v', IsAt (1, 1, false) w v → IsAt (1, 3, false) w v' →
      threeOffset (1, 1, false) v < threeOffset (1, 3, false) v' := fun v v' hv hv' =>
    IsAt.offset_lt (t := 1) (j := 3) rfl hv hv'
  have hBB : ∀ v v', IsAt (1, 3, false) w v → IsAt (1, 3, true) w v' →
      threeOffset (1, 3, false) v < threeOffset (1, 3, true) v' := fun v v' hv hv' =>
    IsAt.offset_lt_self hrun (t := 1) (j := 3) rfl rfl hv hv'
      (by simp [threeCell, threeFourUp, threeFourMiddle, threeFourLoop, outward]; linarith)
  have hAB' : ∀ v v', IsAt (1, 1, false) w v → IsAt (1, 3, true) w v' →
      threeOffset (1, 1, false) v < threeOffset (1, 3, true) v' := fun v v' hv hv' =>
    IsAt.offset_lt (t := 1) (j := 3) rfl hv hv'
  have hX : ∀ v v', IsAt (1, 3, true) w v → IsAt (1, 0, true) w v' →
      threeOffset (1, 3, true) v = 3 / 4 →
      0 ≤ (PatternPlan.bands isTurning_threeFourPlan).aside w
        (tiltPlane threeFour_places_mem (threeBranch (1, 3, true)) v -
          tiltPlane threeFour_places_mem (threeBranch (1, 0, true)) v') := fun v v' hv hv' e => by
    rw [hv.plane_of_offset (c := 9 / 13) (by norm_num)
      (by simp [threeCell, threeFourOffset, threeFourReach]; norm_num)
      (by rw [e]; simp [threeCell, threeFourOffset]; norm_num),
      hv'.plane_of_offset_face rfl rfl (by simp [threeCell, threeFourOffset])
        (by rw [hV v' hv']; simp [threeCell, threeFourOffset]),
      aside_threeFourPlan, gapTime_eq_one (by simp [gapHigh]; linarith),
      gapTime_eq_one (by simp [gapHigh]; linarith)]
    simp [threeCell, threeFourSpot, threeFourPlan, quadMiddle]; norm_num
  have key : ∀ b b' : Fin 5, b < b' → (b, b') ≠ (2, 3) → ∀ v v', IsAt (threeRow7 b) w v →
      IsAt (threeRow7 b') w v' → (PatternPlan.bands isTurning_threeFourPlan).along w
          (tiltPlane threeFour_places_mem (threeBranch (threeRow7 b)) v) <
        (PatternPlan.bands isTurning_threeFourPlan).along w
          (tiltPlane threeFour_places_mem (threeBranch (threeRow7 b')) v') := by
    intro b b' hlt hne v v' hv hv'
    fin_cases b <;> fin_cases b' <;> first
      | exact absurd hlt (by decide)
      | exact absurd rfl hne
      | skip
    all_goals simp only [threeRow7, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] at hv hv' ⊢
    all_goals first
      | rw [hF v' hv', hband _ rfl]
      | rw [hband _ rfl, hband _ rfl, add_lt_add_iff_right]
    · exact hAB _ _ hv hv'
    · exact hAB' _ _ hv hv'
    · exact lt_of_le_of_lt (hA _ hv).2 ((hV _ hv').symm ▸ by norm_num)
    · linarith [(hA _ hv).2]
    · exact hBB _ _ hv hv'
    · exact lt_of_le_of_lt (hB _ hv).2 ((hV _ hv').symm ▸ by norm_num)
    · linarith [(hB _ hv).2]
    · linarith [(hB' _ hv).2]
    · linarith [hV _ hv]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · by_cases h23 : (a, a') = (2, 3)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h23
      simp only [threeRow7, Fin.isValue, Matrix.cons_val] at ha ha' he hside
      rw [hband _ rfl, hband _ rfl, add_left_inj, hV _ ha'] at he
      exact absurd hside (hX _ _ ha ha' he).not_gt
    · exact absurd he (key a a' hlt h23 u u' ha ha').ne
  · by_cases h23 : (a', a) = (2, 3)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h23
      exact ⟨rfl, rfl⟩
    · exact absurd he (key a' a hlt h23 u' u ha' ha).ne'

variable [RightRigidCategory C]

include hrun h in
/-- **The double points are in the windows.** -/
theorem exists_window_three
    (hseen : ∀ c, ∀ u ∈ ((squeezedCells threeFourPlan.isTilt_tiltMap
        threeFour_places_mem).system true true).legTimes cut c,
      ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E
          (threeFourPlan.cellSpace (missed {3, 4} true c.1) (leg c.2 u))).2.1 =
        (PatternPlan.bands isTurning_threeFourPlan).shape.sidePlace
          (threeFourPlan.cellSpace (missed {3, 4} true c.1) (leg c.2 u)))
    (r r' : Fin h.drawing.graph.ribbons) (s : ℝ) (hs₀ : s ∈ Icc (0 : ℝ) 1) (s' : ℝ)
    (hs₁ : s' ∈ Icc (0 : ℝ) 1) (he : (h.drawing.strand r s).2 = (h.drawing.strand r' s').2)
    (hne : (r, s) ≠ (r', s')) : ∃ w ∈ threeWindows, (h.drawing.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  refine PatternPlan.exists_window_of_same_place_tilt threeFour_places_mem
    isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h hseen isOrdered_threeFourPlan
    (isApart_threeFourPlan true) (fun c c' hne z h₁ h₂ e => ?_)
    (fun c c' hcc hout hn u hu hz hside hoff => ?_) r r' s hs₀ s' hs₁ he hne
  · obtain ⟨-, e'⟩ := gapTime_of_same_place_threeFour (missed_mem {3, 4} true c.1)
      (missed_mem {3, 4} true c'.1) hne h₁ h₂ e
    refine exists_window 1 ⟨?_, ?_⟩ <;> simp [threeWindow] <;> by_contra hle
    · rw [gapTime_eq_zero (by simp [gapLow]; linarith)] at e'
      norm_num at e'
    · rw [gapTime_eq_one (by simp [gapHigh]; linarith)] at e'
      norm_num at e'
  · obtain ⟨t, j, rfl⟩ := exists_threeLeg c
    obtain ⟨t', j', rfl⟩ := exists_threeLeg c'
    have htt : threeCell t = threeCell t' := by
      have := congrArg (missed ({3, 4} : Finset (Fin 5)) true) hcc
      simpa only [missed_threeLeg] using this
    obtain rfl : t = t' := (show Function.Injective threeCell by decide) htt
    have hb := (isTurned_threeLeg t j').1 hn
    rw [outgoing_threeLeg, outgoing_threeLeg] at hout
    simp only [missed_threeLeg, threeLeg_snd, middleLevel_threeFourPlan, outgoing_threeLeg,
      faceOffset_threeFourPlan] at hz hside hoff ⊢
    have hu₁ : u ∈ Icc (0 : ℝ) 1 := hu.1
    have hmem := PatternPlan.legOffset_mem_face (j := j) isCoreTilt_threeFourPlan
      isSteep_threeFourPlan.slow (abs_faceOffset_threeFourPlan (threeCell t)) hu₁
    rw [hoff, faceOffset_threeFourPlan] at hmem
    have hsample : ∀ c : ℝ, c ∈ Icc (18 / 1000 : ℝ) (199 / 200) → c < 199 / 200 →
        threeFourBend (threeCell t) j = true →
        3 / 50 * threeFourReach (threeCell t) < |threeFourOffset (threeCell t) j'| →
        threeFourOffset (threeCell t) j' = c * threeFourOffset (threeCell t) j →
        threeFourPlan.legZ (threeCell t) j u = threeFourMiddle (threeCell t) +
          outward (threeFourUp (threeCell t) j) * threeFourPlan.turnProfile (threeCell t) c := by
      intro c hc hc₁ hbj hT hF
      have hnj := (isTurned_threeFourPlan (threeCell t) j).2 hbj
      obtain ⟨hv, hshare⟩ := (PatternPlan.legOffset_eq_iff_share isCoreTilt_threeFourPlan
        isSteep_threeFourPlan.slow (abs_faceOffset_threeFourPlan _) hT
        (by rw [hF, faceOffset_threeFourPlan]) hc₁ hu₁).1 hoff
      have e' := PatternPlan.loopHeight_ray isCoreTilt_threeFourPlan hnj ⟨by linarith, hu₁.2⟩
        (hshare.le.trans hc.2)
      have e'' := PatternPlan.legZ_turnTime threeFour_places_mem hrun
        ((isTurned_threeLeg t j).2 hbj) u
      simp only [missed_threeLeg, threeLeg_snd, middleLevel_threeFourPlan, outgoing_threeLeg] at e''
      rw [e'', e', hshare]
    fin_cases t <;> fin_cases j' <;> first
      | exact absurd hb (by decide)
      | (fin_cases j <;> first
          | exact absurd (by decide) hout
          | (exfalso
             simp [threeCell, threeFourOffset, threeFourReach] at hmem
             rcases hmem.2 with h' | h' <;> linarith)
          | (refine exists_window 0 ?_
             rw [hsample (5 / 17) ⟨by norm_num, by norm_num⟩ (by norm_num) (by decide)
               (by simp [threeCell, threeFourOffset, threeFourReach]; norm_num)
               (by simp [threeCell, threeFourOffset]; norm_num)]
             obtain ⟨⟨p₀, p₁⟩, -⟩ := profile_threeFour_zero
             simp [threeCell, threeFourMiddle, threeFourUp, threeWindow, outward]
             constructor <;> linarith)
          | (refine exists_window 2 ?_
             rw [hsample (9 / 13) ⟨by norm_num, by norm_num⟩ (by norm_num) (by decide)
               (by simp [threeCell, threeFourOffset, threeFourReach]; norm_num)
               (by simp [threeCell, threeFourOffset]; norm_num)]
             simp [threeCell, threeFourMiddle, threeFourUp, threeWindow, outward,
               profile_threeFour_one.1]
             norm_num))

end Drawing

end DefectTQFT.MoveBall

end
