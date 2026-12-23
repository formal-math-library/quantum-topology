/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.OneFourNumbers
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlansApart

/-!
# The rows of the drawings of the pattern `{1, 4}`

Six rows cut the drawing of the two cells of `{1, 4}` into two slabs with a coupon and three with
a crossing, and four rows cut that of the three cells into three slabs with a coupon.  The
crossings are in three windows of the column, and the drawing of the three cells has none.

## Main definitions

* `DefectTQFT.MoveBall.oneFourLegs`: the legs named by the missed vertices and the faces.
* `DefectTQFT.MoveBall.oneFourTwoHeight`, `DefectTQFT.MoveBall.oneFourThreeHeight`: the heights.
* `DefectTQFT.MoveBall.oneFourWindows`: the windows of the crossings.

## Main results

* `DefectTQFT.MoveBall.isRowOf_oneFourTwo`, `DefectTQFT.MoveBall.isRowOf_oneFourThree`: the rows.
* `DefectTQFT.MoveBall.exists_window_oneFour`: the double points.
* `DefectTQFT.MoveBall.front_oneFourTwo`: which leg is in front at a crossing.
-/

open Set CategoryTheory MonoidalCategory RibbonGraphB

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

/-- The five cells of `{1, 4}`. -/
abbrev oneFourCells : FiveCells ballSpace ({1, 4} : Finset (Fin 5)) :=
  squeezedCells oneFourPlan.isTilt_tiltMap oneFour_places_mem

/-- Legs of a side named by the missed vertices and the faces. -/
def oneFourLegs (i : Bool) {n : ℕ} (keys : Fin n → Fin 5 × Fin 4)
    (h : ∀ a, (keys a).1 ∈ sideSet ({1, 4} : Finset (Fin 5)) i) (a : Fin n) :
    Fin (sideSet ({1, 4} : Finset (Fin 5)) i).card × Fin 4 :=
  (slot (h a), (keys a).2)

theorem missed_oneFourLegs {i : Bool} {n : ℕ} {keys : Fin n → Fin 5 × Fin 4}
    (h : ∀ a, (keys a).1 ∈ sideSet ({1, 4} : Finset (Fin 5)) i) (a : Fin n) :
    missed {1, 4} i (oneFourLegs i keys h a).1 = (keys a).1 :=
  missed_slot (h a)

theorem mem_range_oneFourLegs {i : Bool} {n : ℕ} {keys : Fin n → Fin 5 × Fin 4}
    (h : ∀ a, (keys a).1 ∈ sideSet ({1, 4} : Finset (Fin 5)) i)
    {c : Fin (sideSet ({1, 4} : Finset (Fin 5)) i).card × Fin 4}
    (hc : (missed {1, 4} i c.1, c.2) ∈ range keys) : c ∈ range (oneFourLegs i keys h) := by
  obtain ⟨a, ha⟩ := hc
  exact ⟨a, Prod.ext ((missed {1, 4} i).injective
    ((missed_oneFourLegs h a).trans (congrArg Prod.fst ha))) (congrArg (fun x => x.2) ha :)⟩

/-- The height at which the direction has turned by a share in a gap. -/
def shareHeight (k : Fin 4) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ℝ :=
  (exists_gapTime_eq k ht).choose

theorem shareHeight_spec (k : Fin 4) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    shareHeight k t ht ∈ Ioo (gapLow k) (gapHigh k) ∧ gapTime k (shareHeight k t ht) = t :=
  (exists_gapTime_eq k ht).choose_spec

/-- Below the height of a share the direction has turned by less. -/
theorem lt_shareHeight {z : ℝ} {k : Fin 4} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hz : gapTime k z < t) : z < shareHeight k t ht := by
  by_contra hn
  have := monotone_gapTime k (not_lt.1 hn)
  rw [(shareHeight_spec k t ht).2] at this
  linarith

/-- Above the height of a share it has turned by more. -/
theorem shareHeight_lt {z : ℝ} {k : Fin 4} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hz : t < gapTime k z) : shareHeight k t ht < z := by
  by_contra hn
  have := monotone_gapTime k (not_lt.1 hn)
  rw [(shareHeight_spec k t ht).2] at this
  linarith

/-- The height between the first two crossings. -/
def oneFourMiddle : ℝ :=
  shareHeight 1 (1 / 4) (by norm_num)

theorem oneFourMiddle_spec :
    oneFourMiddle ∈ Ioo (13 / 10 : ℝ) (17 / 10) ∧ gapTime 1 oneFourMiddle = 1 / 4 := by
  simpa [oneFourMiddle, gapLow, gapHigh] using shareHeight_spec 1 (1 / 4) (by norm_num)

/-- The heights of the rows over the two cells. -/
def oneFourTwoHeight : Fin 6 → ℝ :=
  ![1 / 4, 6 / 5, oneFourMiddle, 9 / 5, 61 / 20, 15 / 4]

/-- The heights of the rows over the three cells. -/
def oneFourThreeHeight : Fin 4 → ℝ :=
  ![1 / 4, 6 / 5, 33 / 10, 15 / 4]

/-- The legs through the rows over the two cells. -/
def oneFourTwoKeys : Fin 6 → Fin 3 → Fin 5 × Fin 4 :=
  ![![(1, 1), (4, 2), (4, 0)], ![(1, 1), (4, 1), (4, 3)], ![(1, 1), (4, 3), (4, 1)],
    ![(4, 3), (1, 1), (4, 1)], ![(4, 3), (1, 2), (1, 0)], ![(1, 2), (4, 3), (1, 0)]]

/-- The legs through the rows over the three cells. -/
def oneFourThreeKeys : Fin 4 → Fin 3 → Fin 5 × Fin 4 :=
  ![![(2, 1), (2, 3), (0, 3)], ![(2, 2), (0, 1), (0, 3)], ![(3, 2), (3, 0), (0, 0)],
    ![(3, 1), (3, 3), (0, 0)]]

theorem oneFourTwoKeys_mem : ∀ r a,
    (oneFourTwoKeys r a).1 ∈ sideSet ({1, 4} : Finset (Fin 5)) false := by decide

theorem oneFourThreeKeys_mem : ∀ r a,
    (oneFourThreeKeys r a).1 ∈ sideSet ({1, 4} : Finset (Fin 5)) true := by decide

/-- The legs of a row over the two cells. -/
abbrev oneFourTwoLegs (r : Fin 6) :=
  oneFourLegs false (oneFourTwoKeys r) (oneFourTwoKeys_mem r)

/-- The legs of a row over the three cells. -/
abbrev oneFourThreeLegs (r : Fin 4) :=
  oneFourLegs true (oneFourThreeKeys r) (oneFourThreeKeys_mem r)

theorem gapTimes_twoHeight (r : Fin 6) :
    gapTime 1 (oneFourTwoHeight r) = ![0, 0, 1 / 4, 1, 1, 1] r ∧
      gapTime 3 (oneFourTwoHeight r) = ![0, 0, 0, 0, 0, 1] r := by
  obtain ⟨⟨h₀, h₁⟩, hm⟩ := oneFourMiddle_spec
  have e₀ : ∀ {k : Fin 4} {z : ℝ}, z ≤ gapLow k → gapTime k z = 0 := gapTime_eq_zero
  have e₁ : ∀ {k : Fin 4} {z : ℝ}, gapHigh k ≤ z → gapTime k z = 1 := gapTime_eq_one
  fin_cases r <;> refine ⟨?_, ?_⟩ <;> simp [oneFourTwoHeight] <;>
    first
      | linarith
      | (apply e₀; simp [gapLow]; linarith)
      | (apply e₁; simp [gapHigh]; linarith)

theorem gapTimes_threeHeight (r : Fin 4) :
    gapTime 1 (oneFourThreeHeight r) = ![0, 0, 1, 1] r ∧
      (gapTime 3 (oneFourThreeHeight r) ∈ Icc (0 : ℝ) 1) ∧
      (r ≠ 2 → gapTime 3 (oneFourThreeHeight r) = ![0, 0, 0, 1] r) := by
  have e₀ : ∀ {k : Fin 4} {z : ℝ}, z ≤ gapLow k → gapTime k z = 0 := gapTime_eq_zero
  have e₁ : ∀ {k : Fin 4} {z : ℝ}, gapHigh k ≤ z → gapTime k z = 1 := gapTime_eq_one
  refine ⟨?_, gapTime_mem _ _, fun h => ?_⟩ <;> fin_cases r <;>
    simp [oneFourThreeHeight] at * <;>
    first
      | (apply e₀; simp [gapLow]; norm_num)
      | (apply e₁; simp [gapHigh]; norm_num)

/-- The windows of the three crossings. -/
def oneFourWindows : Finset (ℝ × ℝ) :=
  {(columnLevel (5 / 4), columnLevel (shareHeight 1 (1 / 5) (by norm_num))),
    (columnLevel (shareHeight 1 (2 / 5) (by norm_num)), columnLevel (7 / 4)),
    (columnLevel (307 / 100), columnLevel (69 / 20))}

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {E : EndTurns} {i : Bool}
  {cut : Fin (oneFourCells.system false i).card × Fin 4 → ℝ}
  {d : (oneFourCells.system false i).DualData C}
  (hp : (oneFourCells.system false i).IsPlumbed (PatternPlan.bands isTurning_oneFourPlan) E cut
    (fun t => bandPos.symm (oneFourPlan.places.symm (missed {1, 4} i t)))
    (fun c => oneFourPlan.faceSpot (missed {1, 4} i c.1) c.2))
  (h : (oneFourCells.system false i).IsDrawnBy
    ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut d A B)
  (hr : (oneFourCells.system false i).IsRising
    ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut)

include hp in
/-- A row, from the ends and the pairings of its legs. -/
theorem isRowOf_oneFour {z : ℝ} (hz : z ∈ Icc (1 / 4 : ℝ) (15 / 4)) {n : ℕ}
    {keys : Fin n → Fin 5 × Fin 4}
    (hk : ∀ a, (keys a).1 ∈ sideSet ({1, 4} : Finset (Fin 5)) i)
    (hpass : ∀ a, 1 / 50 ≤ outward (oneFourUp (keys a).1 (keys a).2) *
        (z - middleLevel (keys a).1) ∧
      outward (oneFourUp (keys a).1 (keys a).2) * (z - oneFourEnd (keys a).1 (keys a).2) ≤ 0 ∧
      ((keys a).1.succAbove (keys a).2 ∈ sideSet ({1, 4} : Finset (Fin 5)) i →
        z ≠ oneFourEnd (keys a).1 (keys a).2))
    (hoff : ∀ k ∈ sideSet ({1, 4} : Finset (Fin 5)) i, ∀ j, (k, j) ∉ range keys →
      outward (oneFourUp k j) * (z - middleLevel k) ≤ -(1 / 50) ∨
        0 < outward (oneFourUp k j) * (z - oneFourEnd k j))
    (hord : ∀ a a', a < a' → -(1 + 2 * gapTime 1 z) *
        ((oneFourSpot (keys a).1 (keys a).2).1 - (oneFourSpot (keys a').1 (keys a').2).1) +
      (1 - 2 * gapTime 1 z + 2 * gapTime 3 z) *
        ((oneFourSpot (keys a).1 (keys a).2).2 - (oneFourSpot (keys a').1 (keys a').2).2) < 0) :
    h.drawing.IsRowOf (columnLevel z) (h.risingBranch hr ∘ oneFourLegs i keys hk) := by
  refine PatternPlan.isRowOf_plan isTurning_oneFourPlan oneFour_places_mem false E
    (outgoing_oneFourPlan i) hp h hr hz _ (fun a => ?_) (fun c hc => ?_) fun a a' haa => ?_
  · rw [missed_oneFourLegs hk a, PatternPlan.Passes, endLevel_oneFourPlan (hk a),
      slotSign_oneFourPlan]
    exact ⟨⟨(hpass a).1, (hpass a).2.1⟩, (hpass a).2.2⟩
  · have := hoff _ (missed_mem {1, 4} i c.1) c.2 fun hmem => hc (mem_range_oneFourLegs hk hmem)
    rwa [endLevel_oneFourPlan (missed_mem {1, 4} i c.1), slotSign_oneFourPlan]
  · rw [along_oneFourPlan, missed_oneFourLegs hk a, missed_oneFourLegs hk a',
      faceSpot_oneFourPlan, faceSpot_oneFourPlan]
    exact hord a a' haa

include hp in
/-- **Double points lie in the windows.** -/
theorem exists_window_oneFour (r r' : Fin h.drawing.graph.ribbons) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (s' : ℝ) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (he : (h.drawing.strand r s).2 = (h.drawing.strand r' s').2) (hne : (r, s) ≠ (r', s'))
    (hr : (oneFourCells.system false i).IsRising
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut) :
    ∃ w ∈ (bif i then ∅ else oneFourWindows), (h.drawing.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  refine PatternPlan.exists_window_of_same_place isTurning_oneFourPlan oneFour_places_mem false E
    (outgoing_oneFourPlan i) hp h hr (isApart_oneFourPlan i) (fun c c' hspot z h₁ h₂ hz => ?_)
    r r' s hs s' hs' he hne
  obtain ⟨rfl, hcase⟩ := gapTime_of_same_place_oneFour (missed_mem {1, 4} i c.1)
    (missed_mem {1, 4} i c'.1) hspot h₁ h₂ hz
  have hlow : ∀ k : Fin 4, 0 < gapTime k z → gapLow k < z := fun k hk => by
    by_contra hn
    rw [gapTime_eq_zero (not_lt.1 hn)] at hk
    exact lt_irrefl _ hk
  have hhigh : ∀ k : Fin 4, gapTime k z < 1 → z < gapHigh k := fun k hk => by
    by_contra hn
    rw [gapTime_eq_one (not_lt.1 hn)] at hk
    exact lt_irrefl _ hk
  simp only [cond_false, oneFourWindows, Finset.mem_insert, Finset.mem_singleton]
  rcases hcase with e | e | e
  · refine ⟨_, Or.inl rfl, PatternPlan.strictMono_columnLevel ?_,
      PatternPlan.strictMono_columnLevel (lt_shareHeight (k := 1) (by norm_num) (by rw [e]; norm_num))⟩
    have := hlow 1 (by rw [e]; norm_num)
    simp [gapLow] at this
    linarith
  · refine ⟨_, Or.inr (Or.inl rfl),
      PatternPlan.strictMono_columnLevel (shareHeight_lt (k := 1) (by norm_num) (by rw [e]; norm_num)),
      PatternPlan.strictMono_columnLevel ?_⟩
    have := hhigh 1 (by rw [e]; norm_num)
    simp [gapHigh] at this
    linarith
  · refine ⟨_, Or.inr (Or.inr rfl), PatternPlan.strictMono_columnLevel ?_, PatternPlan.strictMono_columnLevel ?_⟩
    · have := hlow 3 (by rw [e]; norm_num)
      simp [gapLow] at this
      linarith
    · have := hhigh 3 (by rw [e]; norm_num)
      simp [gapHigh] at this
      linarith

end DefectTQFT.MoveBall

namespace DefectTQFT.MoveBall

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {E : EndTurns}

set_option maxHeartbeats 2000000 in
/-- **The rows over the two cells.** -/
theorem isRowOf_oneFourTwo {cut : Fin (oneFourCells.system false false).card × Fin 4 → ℝ}
    {d : (oneFourCells.system false false).DualData C}
    (hp : (oneFourCells.system false false).IsPlumbed (PatternPlan.bands isTurning_oneFourPlan) E
      cut (fun t => bandPos.symm (oneFourPlan.places.symm (missed {1, 4} false t)))
      (fun c => oneFourPlan.faceSpot (missed {1, 4} false c.1) c.2))
    (h : (oneFourCells.system false false).IsDrawnBy
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut d A B)
    (hr : (oneFourCells.system false false).IsRising
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut) (r : Fin 6) :
    h.drawing.IsRowOf (columnLevel (oneFourTwoHeight r))
      (h.risingBranch hr ∘ oneFourTwoLegs r) := by
  obtain ⟨⟨h₀, h₁⟩, -⟩ := oneFourMiddle_spec
  obtain ⟨ha, hb⟩ := gapTimes_twoHeight r
  refine isRowOf_oneFour hp h hr ?_ _ (fun a => ?_) (fun k hk j hj => ?_) fun a a' haa => ?_
  · constructor <;> fin_cases r <;> simp [oneFourTwoHeight] <;> linarith
  · fin_cases r <;> fin_cases a <;>
      simp [oneFourTwoKeys, oneFourTwoHeight, oneFourEnd, oneFourUp, middleLevel, outward,
        sideSet, Fin.succAbove] <;> norm_num <;>
      (repeat' apply And.intro) <;> linarith
  · fin_cases k <;> first
      | exact absurd hk (by decide)
      | (fin_cases r <;> fin_cases j <;> first
          | (refine absurd ?_ hj
             first
               | exact ⟨0, by decide⟩
               | exact ⟨1, by decide⟩
               | exact ⟨2, by decide⟩)
          | (simp [oneFourTwoHeight, oneFourEnd, oneFourUp, middleLevel, outward] <;> norm_num <;>
              first | linarith | (left; linarith) | (right; linarith)))
  · rw [ha, hb]
    fin_cases r <;> fin_cases a <;> fin_cases a' <;> first
      | exact absurd haa (by decide)
      | (simp [oneFourTwoKeys, oneFourSpot]; norm_num)

set_option maxHeartbeats 2000000 in
/-- **The rows over the three cells.** -/
theorem isRowOf_oneFourThree {cut : Fin (oneFourCells.system false true).card × Fin 4 → ℝ}
    {d : (oneFourCells.system false true).DualData C}
    (hp : (oneFourCells.system false true).IsPlumbed (PatternPlan.bands isTurning_oneFourPlan) E
      cut (fun t => bandPos.symm (oneFourPlan.places.symm (missed {1, 4} true t)))
      (fun c => oneFourPlan.faceSpot (missed {1, 4} true c.1) c.2))
    (h : (oneFourCells.system false true).IsDrawnBy
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut d A B)
    (hr : (oneFourCells.system false true).IsRising
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut) (r : Fin 4) :
    h.drawing.IsRowOf (columnLevel (oneFourThreeHeight r))
      (h.risingBranch hr ∘ oneFourThreeLegs r) := by
  obtain ⟨ha, ⟨hb₀, hb₁⟩, hb⟩ := gapTimes_threeHeight r
  refine isRowOf_oneFour hp h hr ?_ _ (fun a => ?_) (fun k hk j hj => ?_) fun a a' haa => ?_
  · fin_cases r <;> simp [oneFourThreeHeight] <;> norm_num
  · fin_cases r <;> fin_cases a <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, oneFourUp, middleLevel, outward,
        sideSet, Fin.succAbove] <;> norm_num
  · fin_cases k <;> first
      | exact absurd hk (by decide)
      | (fin_cases r <;> fin_cases j <;> first
          | (refine absurd ?_ hj
             first
               | exact ⟨0, by decide⟩
               | exact ⟨1, by decide⟩
               | exact ⟨2, by decide⟩)
          | (simp [oneFourThreeHeight, oneFourEnd, oneFourUp, middleLevel, outward] <;> norm_num))
  · rw [ha]
    fin_cases r <;> fin_cases a <;> fin_cases a' <;> first
      | exact absurd haa (by decide)
      | (simp [oneFourThreeKeys, oneFourSpot] at hb hb₀ hb₁ ⊢ <;> (try norm_num) <;> linarith)

/-- **Who is in front at a crossing** over the two cells: of two legs of a row below a crossing
seen at one place above it, the one with the negative pairing at a right angle. -/
theorem front_oneFourTwo (q : Fin 3) (a a' : Fin 3) (hne : a ≠ a') {x : ℝ}
    (hx : x ∈ Icc (oneFourTwoHeight (![1, 2, 4] q)) (oneFourTwoHeight (![2, 3, 5] q)))
    (he : -(1 + 2 * gapTime 1 x) *
          ((oneFourSpot (oneFourTwoKeys (![1, 2, 4] q) a).1 (oneFourTwoKeys (![1, 2, 4] q) a).2).1 -
            (oneFourSpot (oneFourTwoKeys (![1, 2, 4] q) a').1
              (oneFourTwoKeys (![1, 2, 4] q) a').2).1) +
        (1 - 2 * gapTime 1 x + 2 * gapTime 3 x) *
          ((oneFourSpot (oneFourTwoKeys (![1, 2, 4] q) a).1 (oneFourTwoKeys (![1, 2, 4] q) a).2).2 -
            (oneFourSpot (oneFourTwoKeys (![1, 2, 4] q) a').1
              (oneFourTwoKeys (![1, 2, 4] q) a').2).2) = 0) :
    x ∈ Icc (17 / 40 : ℝ) (143 / 40) ∧
      ((1 - 2 * gapTime 1 x + 2 * gapTime 3 x) *
          ((oneFourSpot (oneFourTwoKeys (![1, 2, 4] q) a).1 (oneFourTwoKeys (![1, 2, 4] q) a).2).1 -
            (oneFourSpot (oneFourTwoKeys (![1, 2, 4] q) a').1
              (oneFourTwoKeys (![1, 2, 4] q) a').2).1) +
        (1 + 2 * gapTime 1 x) *
          ((oneFourSpot (oneFourTwoKeys (![1, 2, 4] q) a).1 (oneFourTwoKeys (![1, 2, 4] q) a).2).2 -
            (oneFourSpot (oneFourTwoKeys (![1, 2, 4] q) a').1
              (oneFourTwoKeys (![1, 2, 4] q) a').2).2) < 0 →
        a = ![1, 0, 1] q ∧ a' = ![2, 1, 0] q) := by
  obtain ⟨⟨h₀, h₁⟩, hm⟩ := oneFourMiddle_spec
  obtain ⟨g₁₀, g₁₁⟩ := gapTime_mem 1 x
  obtain ⟨g₃₀, g₃₁⟩ := gapTime_mem 3 x
  have m₁ := monotone_gapTime 1 hx.1
  have m₂ := monotone_gapTime 1 hx.2
  have m₃ := monotone_gapTime 3 hx.1
  have m₄ := monotone_gapTime 3 hx.2
  rw [(gapTimes_twoHeight _).1] at m₁ m₂
  rw [(gapTimes_twoHeight _).2] at m₃ m₄
  have htop : gapTime 3 x < 1 → x ≤ 17 / 5 := fun hlt => by
    by_contra hn
    rw [gapTime_eq_one (by simp [gapHigh]; linarith)] at hlt
    exact lt_irrefl _ hlt
  fin_cases q <;> fin_cases a <;> fin_cases a' <;> first
    | exact absurd rfl hne
    | (simp [oneFourTwoKeys, oneFourTwoHeight, oneFourSpot] at he m₁ m₂ m₃ m₄ hx ⊢ <;>
        (try norm_num at he) <;>
        first
          | (exfalso; linarith)
          | ((repeat' apply And.intro) <;> first
              | linarith [hx.1]
              | linarith [hx.2, htop (by linarith)]))

end DefectTQFT.MoveBall

end
