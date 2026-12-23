/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneThree

/-!
# Where the drawing of the three cells of `{0, 1}` crosses itself

A turned leg passes the middle of the face beside it at the share `17 / 69` over the cell `3` and
at the share `3 / 35` under the cell `4`, and in the gap two verticals change their order.  So three
windows hold the double points, and at each the branch that comes second in its row is nearer.

## Main definitions

* `DefectTQFT.MoveBall.zeroOneThreeWindow`, `DefectTQFT.MoveBall.zeroOneThreeWindows`: the
  windows.

## Main results

* `DefectTQFT.MoveBall.exists_window_zeroOneThree`: the double points are in the windows.
* `DefectTQFT.MoveBall.pair_zeroOneThree`: which branch is nearer in a slab of a crossing, from
  the orders of the other pairs and the side of the crossing pair.
* `DefectTQFT.MoveBall.front_zeroOneRow_low`, `DefectTQFT.MoveBall.front_zeroOneRow_gap`,
  `DefectTQFT.MoveBall.front_zeroOneRow_high`: the sides of the three crossing pairs.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open PatternPlan (IsLeftOn IsRunning)

/-- The heights around the three crossings. -/
def zeroOneThreeWindow : Fin 3 → ℝ × ℝ :=
  ![(1 / 2 + 3 / 1000, 1 / 2 + 73 / 20000), (13 / 10, 17 / 10),
    (7 / 2 - 6 / 10000, 7 / 2 - 4 / 10000)]

/-- **The windows of the three cells of `{0, 1}`**, in the column. -/
def zeroOneThreeWindows : Finset (ℝ × ℝ) :=
  Finset.univ.image fun n =>
    (columnLevel (zeroOneThreeWindow n).1, columnLevel (zeroOneThreeWindow n).2)

theorem exists_zeroOneWindow {z : ℝ} (n : Fin 3)
    (h : z ∈ Ioo (zeroOneThreeWindow n).1 (zeroOneThreeWindow n).2) :
    ∃ w ∈ zeroOneThreeWindows, columnLevel z ∈ Ioo w.1 w.2 :=
  ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ n), strictMono_columnLevel h.1,
    strictMono_columnLevel h.2⟩

/-- The direction of a leg: away from its face when it turns. -/
theorem outgoing_zeroOne {σ i : Bool}
    {cut : Fin ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system σ i).card ×
      Fin 4 → ℝ}
    (hrun : IsRunning zeroOne_places_mem σ i cut)
    (c : Fin ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system σ i).card ×
      Fin 4) :
    ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system σ i).outgoing c =
      (zeroOneUp (missed {0, 1} i c.1) c.2 != zeroOneTurned (missed {0, 1} i c.1) c.2) := by
  obtain ⟨e₁, e₀⟩ := PatternPlan.slotSign_eq_outgoing zeroOne_places_mem hrun c
  simp only [isTurned_zeroOnePlan, slotSign_zeroOnePlan] at e₁ e₀
  revert e₁ e₀
  cases zeroOneUp (missed {0, 1} i c.1) c.2 <;>
    cases zeroOneTurned (missed {0, 1} i c.1) c.2 <;>
    cases ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system σ i).outgoing c <;>
    simp [outward] <;> norm_num

/-- **At a share of the offset of the face** a leg is that share of the way to it. -/
theorem keyPlane_of_offset {x : Fin 5 × Fin 4 × Bool} {T c u : ℝ}
    (hu : u ∈ zeroOnePlan.keyTimes x) (hT : 3 / 50 * zeroOneReach x.1 < |T|)
    (hF : T = c * zeroOneOffset x.1 x.2.1) (hc : c < 199 / 200)
    (h : zeroOnePlan.legOffset x.1 x.2.1 u = T) :
    zeroOnePlan.keyPlane x u = quadMiddle (zeroOnePlan.places.symm x.1) +
      c • (zeroOneSpot x.1 x.2.1 - quadMiddle (zeroOnePlan.places.symm x.1)) := by
  obtain ⟨hv, e⟩ := (PatternPlan.legOffset_eq_iff_share isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan.slow (abs_faceOffset_zeroOnePlan _) hT
    (by rw [faceOffset_zeroOnePlan, hF]) hc hu.1).1 h
  rw [PatternPlan.keyPlane, PatternPlan.plane_ray ⟨by linarith, hu.1.2⟩, e,
    rayShare_of_le hc.le,
    ← faceSpot_zeroOnePlan, PatternPlan.faceSpot, place_zero_eq, add_sub_cancel_left]

/-- **A leg over the middle of the face of a turned leg of its coupon**, in the windows. -/
theorem mem_window_of_offset {k : Fin 5} (hk : k ∈ sideSet ({0, 1} : Finset (Fin 5)) true)
    {j j' : Fin 4}
    (hout : (zeroOneUp k j != zeroOneTurned k j) ≠ (zeroOneUp k j' != zeroOneTurned k j'))
    (hj' : zeroOneTurned k j' = true) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hoff : zeroOnePlan.legOffset k j u = zeroOnePlan.faceOffset k j') :
    ∃ n, zeroOnePlan.legZ k j u ∈
      Ioo (zeroOneThreeWindow n).1 (zeroOneThreeWindow n).2 := by
  have hc := isCoreTilt_zeroOnePlan
  have hs := isSteep_zeroOnePlan
  rw [faceOffset_zeroOnePlan] at hoff
  have hmem := PatternPlan.legOffset_mem_face (j := j) hc hs.slow
    (abs_faceOffset_zeroOnePlan k) hu
  rw [hoff, faceOffset_zeroOnePlan] at hmem
  have hsample : ∀ c : ℝ, c < 199 / 200 → zeroOneTurned k j = true →
      3 / 50 * zeroOneReach k < |zeroOneOffset k j'| →
      zeroOneOffset k j' = c * zeroOneOffset k j →
      zeroOnePlan.legZ k j u =
        zeroOneMiddle k - outward (zeroOneUp k j) * zeroOnePlan.turnProfile k c := by
    intro c hc₁ hn hT hF
    obtain ⟨hv, e⟩ := (PatternPlan.legOffset_eq_iff_share hc hs.slow
      (abs_faceOffset_zeroOnePlan k) hT (by rw [hF, faceOffset_zeroOnePlan]) hc₁ hu).1 hoff
    have hl := PatternPlan.loopHeight_ray hc ((isTurned_zeroOnePlan k j).2 hn)
      ⟨by linarith, hu.2⟩ (e.le.trans hc₁.le)
    rw [e, PatternPlan.loopHeight, middleLevel_zeroOnePlan, slotSign_zeroOnePlan] at hl
    revert hl
    cases zeroOneUp k j <;> simp [outward] <;> intro hl <;> linarith
  obtain rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 := by
    revert hk
    fin_cases k <;> decide
  · fin_cases j' <;> exact absurd hj' (by decide)
  · fin_cases j' <;> first
      | exact absurd hj' (by decide)
      | (fin_cases j <;> first
          | exact absurd (by decide) hout
          | (exfalso
             simp [zeroOneOffset, zeroOneReach] at hmem
             rcases hmem.2 with h' | h' <;> linarith)
          | (refine ⟨0, ?_⟩
             rw [hsample (17 / 69) (by norm_num) (by decide)
               (by simp [zeroOneOffset, zeroOneReach]; norm_num)
               (by simp [zeroOneOffset]; norm_num)]
             simp [zeroOneMiddle, zeroOneUp, zeroOneThreeWindow, outward,
               profile_zeroOne_three.1]
             norm_num))
  · fin_cases j' <;> first
      | exact absurd hj' (by decide)
      | (fin_cases j <;> first
          | exact absurd (by decide) hout
          | (exfalso
             simp [zeroOneOffset, zeroOneReach] at hmem
             rcases hmem.2 with h' | h' <;> linarith)
          | (refine ⟨2, ?_⟩
             rw [hsample (3 / 35) (by norm_num) (by decide)
               (by simp [zeroOneOffset, zeroOneReach]; norm_num)
               (by simp [zeroOneOffset]; norm_num)]
             simp [zeroOneMiddle, zeroOneUp, zeroOneThreeWindow, outward,
               profile_zeroOne_four.1]
             norm_num))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {d : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).DualData C}
  {A B : Boundary C}
  (h : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).IsDrawnBy
    ((PatternPlan.bands isTurning_zeroOnePlan).shape.turnedRead zeroOneTurns)
    (zeroOnePlan.cuts {0, 1} zeroOneSpots true) d A B)

include h in
/-- **The double points are in the windows.** -/
theorem exists_window_zeroOneThree (r r' : Fin h.drawing.graph.ribbons) (s : ℝ)
    (hs₀ : s ∈ Icc (0 : ℝ) 1) (s' : ℝ) (hs₁ : s' ∈ Icc (0 : ℝ) 1)
    (he : (h.drawing.strand r s).2 = (h.drawing.strand r' s').2) (hne : (r, s) ≠ (r', s')) :
    ∃ w ∈ zeroOneThreeWindows, (h.drawing.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  have hrun : IsRunning zeroOne_places_mem true true (zeroOnePlan.cuts {0, 1} zeroOneSpots true) :=
    PatternPlan.isRunning_cuts zeroOne_places_mem isDrawable_zeroOnePlan
  refine PatternPlan.exists_window_of_same_place_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan hrun h (PatternPlan.seen_cuts zeroOne_places_mem isDrawable_zeroOnePlan)
    isOrdered_zeroOnePlan (isApart_zeroOnePlan true) (fun c c' hne z h₁ h₂ e => ?_)
    (fun c c' hcc hout hn u hu _ _ hoff => ?_) r r' s hs₀ s' hs₁ he hne
  · exact exists_zeroOneWindow 1 (gapTime_of_same_place_zeroOne (missed_mem {0, 1} true c.1)
      (missed_mem {0, 1} true c'.1) hne h₁ h₂ e).2
  · rw [outgoing_zeroOne hrun, outgoing_zeroOne hrun, ← hcc] at hout
    rw [← hcc] at hn hoff
    obtain ⟨n, hn'⟩ := mem_window_of_offset (missed_mem {0, 1} true c.1) hout
      ((isTurned_zeroOnePlan _ _).1 hn) hu.1 hoff
    exact exists_zeroOneWindow n hn'

omit [RightRigidCategory C] in
include h in
/-- **Which branch is nearer in a slab of two crossing branches**: all other pairs are in their
order, and where the two meet the one at the place `L + 1` is nearer. -/
theorem pair_zeroOneThree {r : Fin 11} {z z' : ℝ} {L : ℕ}
    (hord : ∀ a a' : Fin (zeroOneThreeRow r).length, a < a' → ¬(a.1 = L ∧ a'.1 = L + 1) →
      IsLeftOn isTurning_zeroOnePlan (Icc z z') ((zeroOneThreeRow r).get a)
        ((zeroOneThreeRow r).get a'))
    (hfront : ∀ a a' : Fin (zeroOneThreeRow r).length, a.1 = L → a'.1 = L + 1 →
      ∀ u ∈ zeroOnePlan.keyTimes ((zeroOneThreeRow r).get a),
      ∀ u' ∈ zeroOnePlan.keyTimes ((zeroOneThreeRow r).get a'),
      ∀ w ∈ Icc z z',
      zeroOnePlan.legZ ((zeroOneThreeRow r).get a).1 ((zeroOneThreeRow r).get a).2.1 u = w →
      zeroOnePlan.legZ ((zeroOneThreeRow r).get a').1 ((zeroOneThreeRow r).get a').2.1 u' = w →
      (PatternPlan.bands isTurning_zeroOnePlan).along w
        (zeroOnePlan.keyPlane ((zeroOneThreeRow r).get a) u -
          zeroOnePlan.keyPlane ((zeroOneThreeRow r).get a') u') = 0 →
      0 ≤ (PatternPlan.bands isTurning_zeroOnePlan).aside w
        (zeroOnePlan.keyPlane ((zeroOneThreeRow r).get a) u -
          zeroOnePlan.keyPlane ((zeroOneThreeRow r).get a') u'))
    (a a' : Fin (zeroOneThreeRow r).length) (hne : a ≠ a') (u : ℝ)
    (hu : u ∈ PatternPlan.tiltTimes (σ := true) (i := true) zeroOne_places_mem
      (zeroOnePlan.cuts {0, 1} zeroOneSpots true) (zeroOneThreeBranches r a))
    (u' : ℝ) (hu' : u' ∈ PatternPlan.tiltTimes (σ := true) (i := true) zeroOne_places_mem
      (zeroOnePlan.cuts {0, 1} zeroOneSpots true) (zeroOneThreeBranches r a'))
    (he : zeroOnePlan.legZ
          (missed {0, 1} true
            (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r a)).1)
        (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r a)).2 u =
      zeroOnePlan.legZ
          (missed {0, 1} true
            (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r a')).1)
        (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r a')).2 u')
    (hw : zeroOnePlan.legZ
          (missed {0, 1} true
            (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r a)).1)
        (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r a)).2 u ∈ Icc z z')
    (halong : (PatternPlan.bands isTurning_zeroOnePlan).along (zeroOnePlan.legZ
          (missed {0, 1} true
            (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r a)).1)
        (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r a)).2 u)
      (PatternPlan.tiltPlane zeroOne_places_mem (zeroOneThreeBranches r a) u -
        PatternPlan.tiltPlane zeroOne_places_mem (zeroOneThreeBranches r a') u') = 0)
    (haside : (PatternPlan.bands isTurning_zeroOnePlan).aside (zeroOnePlan.legZ
          (missed {0, 1} true
            (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r a)).1)
        (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r a)).2 u)
      (PatternPlan.tiltPlane zeroOne_places_mem (zeroOneThreeBranches r a) u -
        PatternPlan.tiltPlane zeroOne_places_mem (zeroOneThreeBranches r a') u') < 0) :
    a.1 = L + 1 ∧ a'.1 = L := by
  have e : ∀ b, PatternPlan.tiltKey zeroOne_places_mem true (zeroOneThreeBranches r b) =
      (zeroOneThreeRow r).get b := fun b => PatternPlan.tiltKey_branchAt _ _ _
  have hk := fun b v hv => PatternPlan.keyTimes_of_tiltTimes zeroOne_places_mem
    isCoreTilt_zeroOnePlan isSteep_zeroOnePlan h (zeroOneThreeBranches r b) (u := v) hv
  have k := hk a u hu
  have k' := hk a' u' hu'
  rw [e] at k k'
  have eP : ∀ b v, PatternPlan.tiltPlane zeroOne_places_mem (zeroOneThreeBranches r b) v =
      zeroOnePlan.keyPlane ((zeroOneThreeRow r).get b) v := fun b v => by rw [← e b]; rfl
  have eZ : ∀ b v, zeroOnePlan.legZ
        (missed {0, 1} true
          (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r b)).1)
        (PatternPlan.tiltLeg zeroOne_places_mem (zeroOneThreeBranches r b)).2 v =
      zeroOnePlan.legZ ((zeroOneThreeRow r).get b).1 ((zeroOneThreeRow r).get b).2.1 v :=
    fun b v => by rw [← e b]; rfl
  rw [eP, eP, eZ] at halong haside
  rw [eZ, eZ] at he
  rw [eZ] at hw
  by_cases hcross : a.1 = L + 1 ∧ a'.1 = L
  · exact hcross
  by_cases hfirst : a.1 = L ∧ a'.1 = L + 1
  · exact absurd haside (hfront a a' hfirst.1 hfirst.2 u k u' k' _ hw rfl he.symm halong).not_gt
  refine absurd halong (IsLeftOn.along_ne ?_ k k' hw he)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Or.inl (hord a a' hlt hfirst)
  · exact Or.inr (hord a' a hlt fun e => hcross ⟨e.2, e.1⟩)

/-- **The pairs of the band of the cell `3` beside the crossing.** -/
theorem isLeftOn_zeroOneRow_low (a a' : Fin (zeroOneThreeRow 2).length) (hlt : a < a')
    (hne : ¬(a.1 = 2 ∧ a'.1 = 2 + 1)) :
    IsLeftOn isTurning_zeroOnePlan (Icc (zeroOneThreeHeight 2) (zeroOneThreeHeight 3))
      ((zeroOneThreeRow 2).get a) ((zeroOneThreeRow 2).get a') := by
  obtain ⟨low, -, low₀, -, -⟩ :=
    isLeftOn_zeroOneLow (I := Icc (zeroOneThreeHeight 2) (zeroOneThreeHeight 3))
  have low := low (Icc_subset_Icc (by simp [zeroOneThreeHeight]; norm_num)
    (by simp [zeroOneThreeHeight]; norm_num))
  obtain ⟨h₀, h₃, h₂⟩ := low₀ (Icc_subset_Icc (by simp [zeroOneThreeHeight])
    (by simp [zeroOneThreeHeight]))
  have key : ∀ a a' : Fin (zeroOneThreeRow 2).length, a < a' → ¬(a.1 = 2 ∧ a'.1 = 2 + 1) →
      ((zeroOneThreeRow 2).get a, (zeroOneThreeRow 2).get a') ∈ (
    [((3, 2, true), (3, 0, true)), ((3, 2, true), (3, 3, false)), ((3, 2, true), (3, 0, false)),
     ((3, 2, true), (2, 0, true)), ((3, 0, true), (3, 3, false)), ((3, 0, true), (3, 0, false)),
     ((3, 0, true), (2, 0, true)), ((3, 3, false), (2, 0, true)), ((3, 0, false), (2, 0, true))] :
        List ((Fin 5 × Fin 4 × Bool) × (Fin 5 × Fin 4 × Bool))) := by decide
  have := key a a' hlt hne
  revert this
  generalize (zeroOneThreeRow 2).get a = x, (zeroOneThreeRow 2).get a' = y
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact (low true true).2.1
  · exact h₂ true
  · exact (low true false).2.1
  · exact (low true true).2.2 2
  · exact h₃
  · exact h₀
  · exact (low true true).2.2 0
  · exact (low false true).2.2 3
  · exact (low false true).2.2 0

/-- **The pairs of the band of the cell `4` beside the crossing.** -/
theorem isLeftOn_zeroOneRow_high (a a' : Fin (zeroOneThreeRow 7).length) (hlt : a < a')
    (hne : ¬(a.1 = 2 ∧ a'.1 = 2 + 1)) :
    IsLeftOn isTurning_zeroOnePlan (Icc (zeroOneThreeHeight 7) (zeroOneThreeHeight 8))
      ((zeroOneThreeRow 7).get a) ((zeroOneThreeRow 7).get a') := by
  obtain ⟨high, -, high₀, high₅, -, -⟩ :=
    isLeftOn_zeroOneHigh (I := Icc (zeroOneThreeHeight 7) (zeroOneThreeHeight 8))
  have hI : Icc (zeroOneThreeHeight 7) (zeroOneThreeHeight 8) ⊆
      Icc (7 / 2 - 1 / 500 : ℝ) (7 / 2 + 1 / 500) :=
    Icc_subset_Icc (by simp [zeroOneThreeHeight]; norm_num)
      (by simp [zeroOneThreeHeight]; norm_num)
  obtain ⟨h₀, h₂⟩ := high₀ (Icc_subset_Icc (by simp [zeroOneThreeHeight])
    (by simp [zeroOneThreeHeight]))
  have key : ∀ a a' : Fin (zeroOneThreeRow 7).length, a < a' → ¬(a.1 = 2 ∧ a'.1 = 2 + 1) →
      ((zeroOneThreeRow 7).get a, (zeroOneThreeRow 7).get a') ∈ (
    [((2, 1, true), (4, 2, true)), ((2, 1, true), (4, 3, false)), ((2, 1, true), (4, 0, true)),
     ((2, 1, true), (4, 0, false)), ((4, 2, true), (4, 3, false)), ((4, 2, true), (4, 0, true)),
     ((4, 2, true), (4, 0, false)), ((4, 3, false), (4, 0, false)), ((4, 0, true), (4, 0, false))] :
        List ((Fin 5 × Fin 4 × Bool) × (Fin 5 × Fin 4 × Bool))) := by decide
  have := key a a' hlt hne
  revert this
  generalize (zeroOneThreeRow 7).get a = x, (zeroOneThreeRow 7).get a' = y
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact (high hI true true).2.2 2
  · exact (high hI true false).2.2 3
  · exact (high hI true true).2.2 0
  · exact (high hI true false).2.2 0
  · exact h₂ true
  · exact (high hI true true).2.1
  · exact (high hI true false).2.1
  · exact high₅ hI
  · exact h₀

/-- **The pairs in the gap beside the crossing.** -/
theorem isLeftOn_zeroOneRow_gap (a a' : Fin (zeroOneThreeRow 4).length) (hlt : a < a')
    (hne : ¬(a.1 = 1 ∧ a'.1 = 1 + 1)) :
    IsLeftOn isTurning_zeroOnePlan (Icc (zeroOneThreeHeight 4) (zeroOneThreeHeight 5))
      ((zeroOneThreeRow 4).get a) ((zeroOneThreeRow 4).get a') := by
  refine IsLeftOn.of_verticals isCoreTilt_zeroOnePlan isSteep_zeroOnePlan.slow
    (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
  · obtain ⟨w₀, w₁⟩ := hw
    simp [zeroOneThreeHeight] at w₀ w₁
    rw [middleLevel_zeroOnePlan, lt_abs]
    fin_cases a <;> simp [zeroOneThreeRow, zeroOneMiddle] <;>
      first | (left; linarith) | (right; linarith)
  · obtain ⟨w₀, w₁⟩ := hw
    simp [zeroOneThreeHeight] at w₀ w₁
    rw [middleLevel_zeroOnePlan, lt_abs]
    fin_cases a' <;> simp [zeroOneThreeRow, zeroOneMiddle] <;>
      first | (left; linarith) | (right; linarith)
  · obtain ⟨g₀, g₁⟩ := gapTime_mem 1 w
    rw [faceSpot_zeroOnePlan, faceSpot_zeroOnePlan, along_zeroOnePlan]
    fin_cases a <;> fin_cases a' <;> first
      | exact absurd hlt (by decide)
      | exact absurd (by decide) hne
      | (simp [zeroOneThreeRow, zeroOneSpot]; linarith)

/-- **Over the cell `3`** the leg of the higher loop is nearer than the vertical it passes. -/
theorem front_zeroOneRow_low (b b' : Fin (zeroOneThreeRow 2).length) (hb : b.1 = 2)
    (hb' : b'.1 = 2 + 1) (v : ℝ)
    (hv : v ∈ zeroOnePlan.keyTimes ((zeroOneThreeRow 2).get b)) (v' : ℝ)
    (hv' : v' ∈ zeroOnePlan.keyTimes ((zeroOneThreeRow 2).get b')) (w : ℝ)
    (hw : w ∈ Icc (zeroOneThreeHeight 2) (zeroOneThreeHeight 3))
    (ez : zeroOnePlan.legZ ((zeroOneThreeRow 2).get b).1 ((zeroOneThreeRow 2).get b).2.1 v = w)
    (ez' : zeroOnePlan.legZ ((zeroOneThreeRow 2).get b').1 ((zeroOneThreeRow 2).get b').2.1
      v' = w)
    (hal : (PatternPlan.bands isTurning_zeroOnePlan).along w
      (zeroOnePlan.keyPlane ((zeroOneThreeRow 2).get b) v -
        zeroOnePlan.keyPlane ((zeroOneThreeRow 2).get b') v') = 0) :
    0 ≤ (PatternPlan.bands isTurning_zeroOnePlan).aside w
      (zeroOnePlan.keyPlane ((zeroOneThreeRow 2).get b) v -
        zeroOnePlan.keyPlane ((zeroOneThreeRow 2).get b') v') := by
  obtain rfl : b = ⟨2, by decide⟩ := Fin.ext hb
  obtain rfl : b' = ⟨3, by decide⟩ := Fin.ext hb'
  simp [zeroOneThreeRow] at hv hv' ez ez' hal ⊢
  obtain ⟨w₀, w₁⟩ := hw
  simp [zeroOneThreeHeight] at w₀ w₁
  have hc := isCoreTilt_zeroOnePlan
  have hs := isSteep_zeroOnePlan
  have hn₃ : zeroOnePlan.IsTurned 3 3 := (isTurned_zeroOnePlan 3 3).2 rfl
  have hk : -(1 / 500) ≤ zeroOnePlan.keyHeight (3, 3, false) (zeroOnePlan.legZ 3 3 v) := by
    rw [ez]
    simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward]
    linarith
  have hband : |w - middleLevel (zeroOnePlan.places.symm 3)| ≤ 1 / 25 :=
    abs_sub_three ⟨by linarith, by linarith⟩
  rw [PatternPlan.along_sub, PatternPlan.along_sub_band _ hband,
    PatternPlan.along_sub_band _ hband] at hal
  have e := PatternPlan.offset_second hc hs hn₃ hv hk
  rw [← PatternPlan.planForm_keyPlane (3, 3, false), faceOffset_zeroOnePlan] at e
  have ho : zeroOnePlan.legOffset 3 0 v' = 17 / 12 := by
    rw [← PatternPlan.planForm_keyPlane (3, 0, false)]
    simp [zeroOneOffset] at e ⊢
    linarith
  rw [PatternPlan.keyPlane_second hc hs hn₃ hv hk,
    keyPlane_of_offset (x := (3, 0, false)) (c := 17 / 69) hv'
      (by simp [zeroOneReach]; norm_num) (by simp [zeroOneOffset]; norm_num) (by norm_num) ho,
    aside_zeroOnePlan, show gapTime 1 w = 0 from
      smoothStep_of_le (gapLow_lt_gapHigh 1) (by norm_num [gapLow]; linarith),
    faceSpot_zeroOnePlan]
  simp [zeroOneSpot, zeroOnePlan, quadMiddle]
  norm_num

/-- **Under the cell `4`** the leg of the lower loop is nearer than the vertical it passes. -/
theorem front_zeroOneRow_high (b b' : Fin (zeroOneThreeRow 7).length) (hb : b.1 = 2)
    (hb' : b'.1 = 2 + 1) (v : ℝ)
    (hv : v ∈ zeroOnePlan.keyTimes ((zeroOneThreeRow 7).get b)) (v' : ℝ)
    (hv' : v' ∈ zeroOnePlan.keyTimes ((zeroOneThreeRow 7).get b')) (w : ℝ)
    (hw : w ∈ Icc (zeroOneThreeHeight 7) (zeroOneThreeHeight 8))
    (ez : zeroOnePlan.legZ ((zeroOneThreeRow 7).get b).1 ((zeroOneThreeRow 7).get b).2.1 v = w)
    (ez' : zeroOnePlan.legZ ((zeroOneThreeRow 7).get b').1 ((zeroOneThreeRow 7).get b').2.1
      v' = w)
    (hal : (PatternPlan.bands isTurning_zeroOnePlan).along w
      (zeroOnePlan.keyPlane ((zeroOneThreeRow 7).get b) v -
        zeroOnePlan.keyPlane ((zeroOneThreeRow 7).get b') v') = 0) :
    0 ≤ (PatternPlan.bands isTurning_zeroOnePlan).aside w
      (zeroOnePlan.keyPlane ((zeroOneThreeRow 7).get b) v -
        zeroOnePlan.keyPlane ((zeroOneThreeRow 7).get b') v') := by
  obtain rfl : b = ⟨2, by decide⟩ := Fin.ext hb
  obtain rfl : b' = ⟨3, by decide⟩ := Fin.ext hb'
  simp [zeroOneThreeRow] at hv hv' ez ez' hal ⊢
  obtain ⟨w₀, w₁⟩ := hw
  simp [zeroOneThreeHeight] at w₀ w₁
  have hc := isCoreTilt_zeroOnePlan
  have hs := isSteep_zeroOnePlan
  have hn₃ : zeroOnePlan.IsTurned 4 3 := (isTurned_zeroOnePlan 4 3).2 rfl
  have hk : -(1 / 500) ≤ zeroOnePlan.keyHeight (4, 3, false) (zeroOnePlan.legZ 4 3 v) := by
    rw [ez]
    simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward]
    linarith
  have hband : |w - middleLevel (zeroOnePlan.places.symm 4)| ≤ 1 / 25 :=
    abs_sub_four ⟨by linarith, by linarith⟩
  rw [PatternPlan.along_sub, PatternPlan.along_sub_band _ hband,
    PatternPlan.along_sub_band _ hband] at hal
  have e := PatternPlan.offset_second hc hs hn₃ hv hk
  rw [← PatternPlan.planForm_keyPlane (4, 3, false), faceOffset_zeroOnePlan] at e
  have ho : zeroOnePlan.legOffset 4 0 v' = 1 / 2 := by
    rw [← PatternPlan.planForm_keyPlane (4, 0, true)]
    simp [zeroOneOffset] at e ⊢
    linarith
  rw [PatternPlan.keyPlane_second hc hs hn₃ hv hk,
    keyPlane_of_offset (x := (4, 0, true)) (c := 3 / 35) hv'
      (by simp [zeroOneReach]; norm_num) (by simp [zeroOneOffset]; norm_num) (by norm_num) ho,
    aside_zeroOnePlan, show gapTime 1 w = 1 from
      smoothStep_of_ge (gapLow_lt_gapHigh 1) (by norm_num [gapHigh]; linarith),
    faceSpot_zeroOnePlan]
  simp [zeroOneSpot, zeroOnePlan, quadMiddle]
  norm_num

/-- **In the gap** the leg to the face of the middle cell is nearer. -/
theorem front_zeroOneRow_gap (b b' : Fin (zeroOneThreeRow 4).length) (hb : b.1 = 1)
    (hb' : b'.1 = 1 + 1) (v : ℝ)
    (hv : v ∈ zeroOnePlan.keyTimes ((zeroOneThreeRow 4).get b)) (v' : ℝ)
    (hv' : v' ∈ zeroOnePlan.keyTimes ((zeroOneThreeRow 4).get b')) (w : ℝ)
    (hw : w ∈ Icc (zeroOneThreeHeight 4) (zeroOneThreeHeight 5))
    (ez : zeroOnePlan.legZ ((zeroOneThreeRow 4).get b).1 ((zeroOneThreeRow 4).get b).2.1 v = w)
    (ez' : zeroOnePlan.legZ ((zeroOneThreeRow 4).get b').1 ((zeroOneThreeRow 4).get b').2.1
      v' = w)
    (hal : (PatternPlan.bands isTurning_zeroOnePlan).along w
      (zeroOnePlan.keyPlane ((zeroOneThreeRow 4).get b) v -
        zeroOnePlan.keyPlane ((zeroOneThreeRow 4).get b') v') = 0) :
    0 ≤ (PatternPlan.bands isTurning_zeroOnePlan).aside w
      (zeroOnePlan.keyPlane ((zeroOneThreeRow 4).get b) v -
        zeroOnePlan.keyPlane ((zeroOneThreeRow 4).get b') v') := by
  obtain rfl : b = ⟨1, by decide⟩ := Fin.ext hb
  obtain rfl : b' = ⟨2, by decide⟩ := Fin.ext hb'
  simp [zeroOneThreeRow] at hv hv' ez ez' hal ⊢
  obtain ⟨w₀, w₁⟩ := hw
  simp [zeroOneThreeHeight] at w₀ w₁
  have hc := isCoreTilt_zeroOnePlan
  have hs := isSteep_zeroOnePlan
  have e : zeroOnePlan.keyPlane (3, 3, false) v = zeroOnePlan.faceSpot 3 3 :=
    PatternPlan.plane_eq_faceSpot hc hs.slow hv.1 (by
      rw [ez, middleLevel_zeroOnePlan, lt_abs]; left; simp [zeroOneMiddle]; linarith)
  have e' : zeroOnePlan.keyPlane (2, 0, true) v' = zeroOnePlan.faceSpot 2 0 :=
    PatternPlan.plane_eq_faceSpot hc hs.slow hv'.1 (by
      rw [ez', middleLevel_zeroOnePlan, lt_abs]; right; simp [zeroOneMiddle]; linarith)
  rw [e, e', faceSpot_zeroOnePlan, faceSpot_zeroOnePlan, aside_zeroOnePlan]
  obtain ⟨g₀, g₁⟩ := gapTime_mem 1 w
  simp [zeroOneSpot]
  linarith

end DefectTQFT.MoveBall

end
