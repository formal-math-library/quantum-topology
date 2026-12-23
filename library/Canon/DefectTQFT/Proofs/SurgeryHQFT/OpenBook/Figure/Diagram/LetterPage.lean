/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LaneBlocks
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterRows
import Canon.Lemmas.Autonomous.LayeredExpand

/-!
# The rows of a page during a letter

A strand of a page row is a triangle or a slit.  During a letter the strands outside its window
stand still: to each side of it the triangles at the bottom, the slits and the triangles at the
top, each in the order across.  These are the rests of the blocks of the picture of a letter, and
with them expanded the rows of the picture are the orders of all strands across.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.PageStrand`, `pagePath`: the strands and their places.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.expandStrand`: the strands of an entry of a window.

## Main results

* `pairwise_pageRow`, `pairwise_pageRow_turned`, `mem_pageRow`: the rows.
* `turn_of_pagePath_eq`: where two strands are seen at one point.
-/

open DefectTQFT.BookPicture (Strand flipDepth)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (centroid)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {n : ℕ}

/-- A strand of a page row: a triangle or a slit. -/
abbrev PageStrand (n : ℕ) : Type := Fin (4 * (n + 1)) ⊕ Fin n

/-- The point of a strand at a time of a letter, after `k` of its flips. -/
def pagePath (a : Fin (n - 1) × Bool) (k : Fin 10) (t : ℝ) : PageStrand n → ℂ :=
  Sum.elim (fun x => centroid (letterPath a t) (after (rowTable n) ((letterFlips a).take k) x))
    (letterPath a t)

/-- The slot of a slit of a window: the left one is named by the letter. -/
def slotSlit (a : Fin (n - 1) × Bool) (c : Bool) : Fin n :=
  if c = a.2 then ⟨a.1, by omega⟩ else ⟨a.1 + 1, by omega⟩

/-- The triangles of a fan to the left of a window, from left to right. -/
def fanLeft (i : Fin (n - 1)) (top : Bool) : List (Index n) :=
  (bif top then [] else [.inr (.inr false)]) ++ (List.finRange i).flatMap fun k : Fin i =>
    [.inr (.inl (⟨k, by omega⟩, top)), .inl (⟨k, by omega⟩, top)]

/-- The triangles of a fan to the right of a window, from left to right. -/
def fanRight (i : Fin (n - 1)) (top : Bool) : List (Index n) :=
  ((List.finRange (n - (i + 2))).flatMap fun k : Fin (n - (i + 2)) =>
      [.inl (⟨i + 2 + k, by omega⟩, top), .inr (.inl (⟨i + 3 + k, by omega⟩, top))]) ++
    bif top then [.inr (.inr true)] else []

/-- The strands outside a window on one side in one block, from left to right. -/
def restStrands (i : Fin (n - 1)) : Fin 3 → Bool → List (PageStrand n)
  | 0, false => (fanLeft i false).map (.inl ∘ number n)
  | 0, true => (fanRight i false).map (.inl ∘ number n)
  | 1, false => (List.finRange i).map fun k : Fin i => .inr ⟨k, by omega⟩
  | 1, true => (List.finRange (n - (i + 2))).map fun k : Fin (n - (i + 2)) =>
      .inr ⟨i + 2 + k, by omega⟩
  | 2, false => (fanLeft i true).map (.inl ∘ number n)
  | 2, true => (fanRight i true).map (.inl ∘ number n)

/-- **The strands of an entry of a window** after `k` flips of a letter: one, or those of the
rest. -/
def expandStrand (a : Fin (n - 1) × Bool) (k : Fin 10) : Strand → List (PageStrand n)
  | .rest blk right => restStrands a.1 blk right
  | .slot c => [.inr (slotSlit a c)]
  | y => ((List.finRange 10).filter fun j => laneName a.2 k j == y).map (.inl ∘ place a.1)

/-- The row of all strands of a page for a row of a window. -/
abbrev pageRow (a : Fin (n - 1) × Bool) (k : Fin 10) (W : List Strand) : List (PageStrand n) :=
  Autonomous.flatMap' (expandStrand a k) W

open scoped Classical in
/-- The entry of a window that a strand stands in. -/
def strandEntry (a : Fin (n - 1) × Bool) (k : Fin 10) : PageStrand n → Strand
  | .inr m => if m.val = a.1.val then .slot a.2 else if m.val = a.1.val + 1 then .slot (!a.2)
      else .rest 1 (decide (a.1.val < m.val))
  | .inl x => if h : ∃ j, place a.1 j = x then laneName a.2 k h.choose
      else .rest (bif isUpperIndex ((number n).symm x) then 2 else 0)
        (decide (4 * a.1.val < fanPlace ((number n).symm x)))

/-! ### The entries -/

theorem mem_fanLeft {i : Fin (n - 1)} {top : Bool} {x : Index n} :
    x ∈ fanLeft i top ↔ isUpperIndex x = top ∧ fanPlace x ≤ 4 * i.val := by
  have := i.isLt
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases top <;> cases b <;>
    simp [fanLeft, isUpperIndex, fanPlace, column, List.mem_flatMap, Fin.ext_iff,
      Fin.exists_iff] <;> omega

theorem mem_fanRight {i : Fin (n - 1)} {top : Bool} {x : Index n} :
    x ∈ fanRight i top ↔ isUpperIndex x = top ∧ 4 * i.val + 10 < fanPlace x := by
  have := i.isLt
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases top <;> cases b <;>
    simp [fanRight, isUpperIndex, fanPlace, column, List.mem_flatMap, Fin.ext_iff,
      Fin.exists_iff] <;>
    first
    | omega
    | exact ⟨fun ⟨j, _, h⟩ => by omega, fun h => ⟨k - (i + 2), by omega, by omega⟩⟩
    | exact ⟨fun ⟨j, _, h⟩ => by omega, fun h => ⟨g - (i + 3), by omega, by omega⟩⟩

/-- The places of a window are between those of its fans. -/
theorem fanPlace_windowIndex (i : Fin (n - 1)) (j : Fin 10) :
    4 * i.val < fanPlace (windowIndex i j) ∧ fanPlace (windowIndex i j) ≤ 4 * i.val + 10 := by
  have h : fanPlace (windowIndex i j) = column (windowIndex i j) + 1 := by fin_cases j <;> rfl
  rw [h, column_windowIndex]
  omega

/-- A triangle outside a window is in one of its two fans. -/
theorem mem_fan_of_outside (i : Fin (n - 1)) {x : Index n} (hx : ∀ j, windowIndex i j ≠ x) :
    x ∈ bif decide (4 * i.val < fanPlace x) then fanRight i (isUpperIndex x)
      else fanLeft i (isUpperIndex x) := by
  by_cases h : 4 * i.val < fanPlace x
  · simp only [h, decide_true, cond_true, mem_fanRight, true_and]
    by_contra h'
    have e : fanPlace x = column x + 1 := by
      rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;> first | rfl | simp [fanPlace] at h
    obtain ⟨j, hj⟩ := exists_windowIndex (i := i) (x := x) (by omega) (by omega)
    exact hx j hj
  · simp [h, mem_fanLeft]
    omega

/-- What an entry of a window lists. -/
theorem mem_expandStrand {a : Fin (n - 1) × Bool} {k : Fin 10} {y : Strand} {x : PageStrand n} :
    x ∈ expandStrand a k y →
      (∃ c, y = .slot c ∧ x = .inr (slotSlit a c)) ∨
      (∃ j, y = laneName a.2 k j ∧ x = .inl (place a.1 j)) ∨
      (∃ r m, y = .rest 1 r ∧ x = .inr m ∧ m.val ≠ a.1.val ∧ m.val ≠ a.1.val + 1 ∧
        r = decide (a.1.val < m.val)) ∨
      ∃ z r, y = .rest (bif isUpperIndex z then 2 else 0) r ∧ x = .inl (number n z) ∧
        (∀ j, windowIndex a.1 j ≠ z) ∧ r = decide (4 * a.1.val < fanPlace z) ∧
          z ∈ bif r then fanRight a.1 (isUpperIndex z) else fanLeft a.1 (isUpperIndex z) := by
  intro h
  have hout : ∀ z r, (z ∈ bif r then fanRight a.1 (isUpperIndex z)
      else fanLeft a.1 (isUpperIndex z)) →
        (∀ j, windowIndex a.1 j ≠ z) ∧ r = decide (4 * a.1.val < fanPlace z) := fun z r hz => by
    cases r <;> simp only [cond_false, cond_true, mem_fanLeft, mem_fanRight, true_and] at hz <;>
      refine ⟨fun j e => ?_, ?_⟩
    all_goals first
      | (have := fanPlace_windowIndex a.1 j; rw [e] at this; omega)
      | (simp; omega)
  rcases y with ⟨blk, r⟩ | c | j | ⟨m, c⟩
  · fin_cases blk <;> cases r <;>
      simp only [expandStrand, restStrands, List.mem_map, Function.comp_apply] at h <;>
      obtain ⟨z, hz, rfl⟩ := h
    all_goals first
    | (refine Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, ?_, ?_, ?_⟩)) <;> simp <;> omega)
    | (have hb := hz
       simp only [mem_fanLeft, mem_fanRight] at hb
       obtain ⟨hb, -⟩ := hb
       refine Or.inr (Or.inr (Or.inr ?_))
       first
       | (have hz' : z ∈ bif false then fanRight a.1 (isUpperIndex z)
             else fanLeft a.1 (isUpperIndex z) := by rw [hb]; exact hz
          exact ⟨z, false, by rw [hb]; rfl, rfl, (hout z _ hz').1, (hout z _ hz').2, hz'⟩)
       | (have hz' : z ∈ bif true then fanRight a.1 (isUpperIndex z)
             else fanLeft a.1 (isUpperIndex z) := by rw [hb]; exact hz
          exact ⟨z, true, by rw [hb]; rfl, rfl, (hout z _ hz').1, (hout z _ hz').2, hz'⟩))
  · simp only [expandStrand, List.mem_singleton] at h
    exact Or.inl ⟨c, rfl, h⟩
  all_goals
    simp only [expandStrand, List.mem_map, List.mem_filter, Function.comp_apply,
      beq_iff_eq] at h
    obtain ⟨j, ⟨-, hj⟩, rfl⟩ := h
    exact Or.inr (Or.inl ⟨j, hj.symm, rfl⟩)

/-- A strand stands in the entry that lists it. -/
theorem strandEntry_of_mem (a : Fin (n - 1) × Bool) (k : Fin 10) {y : Strand} {x : PageStrand n}
    (h : x ∈ expandStrand a k y) : strandEntry a k x = y := by
  rcases mem_expandStrand h with ⟨c, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ |
    ⟨r, m, rfl, rfl, h₁, h₂, rfl⟩ | ⟨z, r, rfl, rfl, hz, rfl, -⟩
  · obtain ⟨i, b⟩ := a
    cases b <;> cases c <;> simp [strandEntry, slotSlit]
  · have h : ∃ j', place a.1 j' = place a.1 j := ⟨j, rfl⟩
    rw [strandEntry, dif_pos h, (place a.1).injective h.choose_spec]
  · simp [strandEntry, h₁, h₂]
  · have h : ¬ ∃ j, place a.1 j = number n z := fun ⟨j, hj⟩ => hz j ((number n).injective hj)
    rw [strandEntry, dif_neg h, Equiv.symm_apply_apply]

/-- A strand is listed by its entry. -/
theorem mem_expandStrand_strandEntry (a : Fin (n - 1) × Bool) (k : Fin 10) (x : PageStrand n) :
    x ∈ expandStrand a k (strandEntry a k x) := by
  rcases x with x | m
  · by_cases h : ∃ j, place a.1 j = x
    · obtain ⟨j, rfl⟩ := h
      have h : ∃ j', place a.1 j' = place a.1 j := ⟨j, rfl⟩
      rw [strandEntry, dif_pos h, (place a.1).injective h.choose_spec]
      have : ∀ b k j, ∀ blk r c, laneName b k j ≠ .rest blk r ∧ laneName b k j ≠ .slot c := by
        decide +kernel
      rcases hy : laneName a.2 k j with ⟨blk, r⟩ | c | o | ⟨f, c⟩
      · exact absurd hy (this _ _ _ blk r true).1
      · exact absurd hy (this _ _ _ 0 true c).2
      all_goals simp [expandStrand, hy]
    · obtain ⟨z, rfl⟩ := (number n).surjective x
      rw [strandEntry, dif_neg h, Equiv.symm_apply_apply]
      have := mem_fan_of_outside a.1 (x := z) fun j hj => h ⟨j, by rw [place_apply, hj]⟩
      cases hu : isUpperIndex z <;> cases hr : decide (4 * a.1.val < fanPlace z) <;>
        simp only [hu, hr, cond_false, cond_true] at this <;>
        exact List.mem_map.2 ⟨z, this, rfl⟩
  · have := a.1.isLt
    have := m.isLt
    simp only [strandEntry]
    split_ifs with h₁ h₂
    · simp [expandStrand, slotSlit, Fin.ext_iff, h₁]
    · cases hb : a.2 <;> simp [expandStrand, slotSlit, Fin.ext_iff, h₂, hb]
    · by_cases h : a.1.val < m.val
      · simp [expandStrand, restStrands, h, Fin.ext_iff, Fin.exists_iff]
        exact ⟨m - (a.1 + 2), by omega, by omega⟩
      · simp [expandStrand, restStrands, h, Fin.ext_iff, Fin.exists_iff]
        omega

/-- Every strand of a page is in the row of a window that has all its entries. -/
theorem mem_pageRow (a : Fin (n - 1) × Bool) (k : Fin 10) {W : List Strand}
    (hW : W.Perm (pictureRow (windowStep a.2 k))) (x : PageStrand n) :
    x ∈ pageRow a k W := by
  have hin : ∀ (b : Bool) (k : Fin 10) (j : Fin 10), laneName b k j ∈ pictureRow (windowStep b k) :=
    fun b k j => (List.mem_filter.1 ((perm_laneName b k).mem_iff.2
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩))))).1
  have hrest : ∀ k : Fin 10, ∀ blk r c,
      Strand.rest blk r ∈ pictureRow k ∧ Strand.slot c ∈ pictureRow k := by
    decide +kernel
  refine List.mem_flatMap.2 ⟨strandEntry a k x, hW.mem_iff.2 ?_, mem_expandStrand_strandEntry a k x⟩
  rcases mem_expandStrand (mem_expandStrand_strandEntry a k x) with ⟨c, h, -⟩ | ⟨j, h, -⟩ |
    ⟨r, m, h, -⟩ | ⟨z, r, h, -⟩ <;> rw [h]
  · exact (hrest _ 0 true c).2
  · exact hin _ _ _
  · exact (hrest _ 1 r true).1
  · exact (hrest _ _ r true).1

/-! ### The blocks and the order -/

/-- The block of an entry of a window: that of its extremity, `1` without one. -/
def strandBlock : Strand → Fin 3
  | .rest blk _ => blk
  | .slot _ => 1
  | .old j => if .bot ∈ List.ofFn (windowStart j) then 0 else
      if .top ∈ List.ofFn (windowStart j) then 2 else 1
  | .new m c =>
      let t := (bif c then (flipped m).2 else (flipped m).1).2
      if .bot ∈ List.ofFn t then 0 else if .top ∈ List.ofFn t then 2 else 1

/-- The place of an entry of a window among the nine parts of a row. -/
def strandPart : Strand → ℕ
  | .rest blk r => 3 * blk.val + bif r then 2 else 0
  | y => 3 * (strandBlock y).val + 1

theorem strandPart_div (y : Strand) : strandPart y / 3 = (strandBlock y).val := by
  rcases y with ⟨blk, r⟩ | c | j | ⟨m, c⟩ <;> simp only [strandPart]
  · cases r <;> simp [strandBlock]; omega
  all_goals omega

theorem strandBlock_laneName : ∀ (b : Bool) (k j : Fin 10),
    ((∃ m, (windowTable b k j).1 m = .bot) ↔ strandBlock (laneName b k j) = 0) ∧
      ((∃ m, (windowTable b k j).1 m = .top) ↔ strandBlock (laneName b k j) = 2) := by
  decide +kernel

theorem laneName_injective : ∀ (b : Bool) (k j j' : Fin 10),
    laneName b k j = laneName b k j' → j = j' := by
  decide +kernel

theorem inside_laneName : ∀ (b : Bool) (k j : Fin 10), inside (laneName b k j) = true ∧
    strandPart (laneName b k j) = 3 * (strandBlock (laneName b k j)).val + 1 := by
  decide +kernel

theorem pairwise_fanPlace (i : Fin (n - 1)) (top : Bool) :
    (fanLeft i top).Pairwise (fun x y => fanPlace x < fanPlace y) ∧
      (fanRight i top).Pairwise fun x y => fanPlace x < fanPlace y := by
  constructor <;> cases top <;>
    simp [fanLeft, fanRight, List.pairwise_append, List.pairwise_flatMap, fanPlace, column] <;>
    (repeat' apply And.intro) <;>
    first
    | exact (List.pairwise_lt_finRange _).imp fun h => by omega
    | (intros; omega)

variable (a : Fin (n - 1) × Bool) (k : Fin 10) {t : ℝ}

/-- The centres of a letter are those of a direction of length one. -/
theorem exists_letterPath_eq (t : ℝ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ letterPath a t = crossingCentres a.1 ζ := by
  obtain ⟨i, b⟩ := a
  exact ⟨_, by cases b <;> simp [norm_direction], letterPath_eq i b t⟩

theorem pagePath_place (j : Fin 10) : pagePath a k t (.inl (place a.1 j)) =
    centroid (letterPath a t) (renameTri (embed a.1) (windowTable a.2 k j)) := by
  show centroid _ _ = _
  rw [(after_take_letterFlips a k).1 j]

theorem pagePath_outside {z : Index n} (hz : ∀ j, windowIndex a.1 j ≠ z) :
    pagePath a k t (.inl (number n z)) =
      centroid (letterPath a t) (rowTable n (number n z)) := by
  show centroid _ _ = _
  rw [(after_take_letterFlips a k).2 _ fun j hj => hz j ((number n).injective hj)]

theorem pagePath_rest {m : Fin n} (h₁ : m.val ≠ a.1.val) (h₂ : m.val ≠ a.1.val + 1) :
    pagePath a k t (.inr m) = (m.val : ℂ) := by
  obtain ⟨ζ, -, e⟩ := exists_letterPath_eq a t
  show letterPath a t m = _
  rw [e, crossingCentres_of_ne _ _ h₁ h₂]
  rfl

/-- **A strand of a window is where its name says.** -/
theorem pagePath_inside {y : Strand} (hy : inside y = true) {x : PageStrand n}
    (hx : x ∈ expandStrand a k y) :
    pagePath a k t x = lanePoint a.1 (direction (share a.2 t)) y := by
  obtain ⟨i, b⟩ := a
  rcases mem_expandStrand hx with ⟨c, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨r, m, rfl, -⟩ |
    ⟨z, r, rfl, -⟩
  · show letterPath (i, b) t _ = _
    cases b <;> cases c <;>
      simp only [slotSlit, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] <;>
      first | exact letterPath_left i _ t rfl | exact letterPath_right i _ t rfl
  · rw [pagePath_place]
    dsimp only
    rw [letterPath_eq, centroid_windowTable]
  · simp [inside] at hy
  · simp [inside] at hy

theorem across_lanePoint (i : Fin (n - 1)) (ζ : ℂ) (y : Strand) :
    (Coordinates.slant (lanePoint i ζ y)).re = (i.val + 1 / 2) + (corners i).across ζ y ∧
      (lanePoint i ζ y).im = ((corners i).lanePlace ζ y).im := by
  simp [lanePoint, crossingMid, Corners.across, Coordinates.slant]
  ring

/-- The range across of a block. -/
def blockRange (n : ℕ) : Fin 3 → Set ℝ
  | 0 => Set.Iic (Model.mid n - 15 * (n + 1))
  | 1 => Set.Icc (Model.mid n - 2 * (n + 1)) (Model.mid n + 2 * (n + 1))
  | 2 => Set.Ici (Model.mid n + 15 * (n + 1))

theorem lt_of_blockRange {n : ℕ} {p q : Fin 3} (h : p < q) {u v : ℝ}
    (hu : u ∈ blockRange n p) (hv : v ∈ blockRange n q) : u < v := by
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  fin_cases p <;> fin_cases q <;> simp [blockRange] at h hu hv <;> linarith

variable (ht : t ∈ Set.Icc (turnTime a.2 k) (turnTime a.2 (k + 1)))
include ht

/-- An entry lies in the range of its block. -/
theorem across_mem_blockRange {y : Strand} {x : PageStrand n} (hx : x ∈ expandStrand a k y) :
    (Coordinates.slant (pagePath a k t x)).re ∈ blockRange n (strandBlock y) := by
  have hst := isStage_letterFlips a k ht
  obtain ⟨ζ, hζ, e⟩ := exists_letterPath_eq a t
  have hc := isCentres_crossingCentres (n := n) a.1 hζ
  rw [← e] at hc
  have hmid : ∀ m : Fin n, (Coordinates.slant (letterPath a t m)).re ∈ blockRange n 1 := fun m => by
    have h₁ := hc.re_mem m
    have h₂ := abs_le.1 (hc.abs_im_le m)
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [blockRange, Coordinates.slant_re, Model.mid, Set.mem_Icc] at h₁ ⊢
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  rcases mem_expandStrand hx with ⟨c, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨r, m, rfl, rfl, -⟩ |
    ⟨z, r, rfl, rfl, hz, -⟩
  · exact hmid _
  · rw [pagePath_place]
    have hi : Function.Injective (renameTri (embed a.1) (windowTable a.2 k j)).1 := by
      have := hst.injective_corners (place a.1 j)
      rwa [(after_take_letterFlips a k).1 j] at this
    have hne : ∀ u : Local, (u ≠ .bot → embed (n := n) a.1 u ≠ .bottom) ∧
        (u ≠ .top → embed (n := n) a.1 u ≠ .top) := fun u => by
      cases u <;> simp [embed, gapLeft, gapRight] <;> split_ifs <;> simp
    obtain ⟨hb, htop⟩ := strandBlock_laneName a.2 k j
    by_cases h0 : strandBlock (laneName a.2 k j) = 0
    · obtain ⟨m, hm⟩ := hb.2 h0
      have := (hc.centroid_bottom hi (m := m) (by simp [renameTri, hm, embed]) fun l =>
        (hne _).2 fun e => by simp [h0] at htop; exact htop l e).1
      rw [h0]
      exact this.2
    by_cases h2 : strandBlock (laneName a.2 k j) = 2
    · obtain ⟨m, hm⟩ := htop.2 h2
      have := (hc.centroid_top hi (m := m) (by simp [renameTri, hm, embed]) fun l =>
        (hne _).1 fun e => by simp [h0] at hb; exact hb l e).1
      rw [h2]
      exact this.1
    have h1 : strandBlock (laneName a.2 k j) = 1 := by omega
    have := (hc.centroid_middle (t := renameTri (embed a.1) (windowTable a.2 k j))
      (fun l => (hne _).1 fun e => h0 (hb.1 ⟨l, e⟩))
      fun l => (hne _).2 fun e => h2 (htop.1 ⟨l, e⟩)).1
    rw [h1]
    obtain ⟨h₁, h₂⟩ := abs_le.1 this
    exact ⟨by linarith, by linarith⟩
  · exact hmid _
  · rw [pagePath_outside a k hz]
    have hi : Function.Injective (rowTable n (number n z)).1 := by
      have := hst.injective_corners (number n z)
      rwa [(after_take_letterFlips a k).2 _ fun j hj => hz j ((number n).injective hj)] at this
    obtain ⟨⟨m, hm⟩, ho⟩ := rowTable_corners z
    cases hu : isUpperIndex z <;> simp only [hu, cond_true, cond_false] at hm ho
    · exact (hc.centroid_bottom hi hm ho).1.2
    · exact (hc.centroid_top hi hm ho).1.1

/-- **Entries in different parts of a row** stand in their order across. -/
theorem across_lt_of_strandPart {y y' : Strand} {x x' : PageStrand n}
    (hx : x ∈ expandStrand a k y) (hx' : x' ∈ expandStrand a k y')
    (h : strandPart y < strandPart y') :
    (Coordinates.slant (pagePath a k t x)).re < (Coordinates.slant (pagePath a k t x')).re := by
  have hyd := strandPart_div y
  have hyd' := strandPart_div y'
  have hle : (strandBlock y).val ≤ (strandBlock y').val := by
    rw [← hyd, ← hyd']; exact Nat.div_le_div_right h.le
  by_cases hblk : strandBlock y < strandBlock y'
  · exact lt_of_blockRange hblk (across_mem_blockRange a k ht hx)
      (across_mem_blockRange a k ht hx')
  have hb : strandBlock y = strandBlock y' := le_antisymm hle (not_lt.1 hblk)
  obtain ⟨ζ, hζ, e⟩ := exists_letterPath_eq a t
  obtain ⟨i, b⟩ := a
  dsimp only at *
  -- a triangle of the window in the block of a triangle outside
  have hext : ∀ (j : Fin 10) (z : Index n),
      strandBlock (laneName b k j) = (bif isUpperIndex z then 2 else 0) →
        ∃ m, (windowTable b k j).1 m = (bif isUpperIndex z then .top else .bot) ∧
          ∀ l, l ≠ m → (windowTable b k j).1 l ≠ .bot ∧ (windowTable b k j).1 l ≠ .top := by
    intro j z hj
    obtain ⟨hbot, htop⟩ := strandBlock_laneName b k j
    obtain ⟨m, hm⟩ : ∃ m, (windowTable b k j).1 m =
        (bif isUpperIndex z then .top else .bot) := by
      cases hu : isUpperIndex z <;> simp only [hu, cond_true, cond_false] at hj
      exacts [hbot.2 hj, htop.2 hj]
    refine ⟨m, hm, fun l hl => ?_⟩
    have := fun hl' => hl (windowTable_extremity_unique b k j l m hl'
      (by rw [hm]; cases isUpperIndex z <;> simp))
    exact ⟨fun e => this (Or.inl e), fun e => this (Or.inr e)⟩
  have hslot : ∀ c, |(corners i).across (direction (share b t)) (.slot c)| ≤ 21 / 40 := fun c => by
    have h₁ := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_direction (share b t)).le)
    have h₂ := abs_le.1 ((Complex.abs_im_le_norm _).trans (norm_direction (share b t)).le)
    cases c <;> simp [Corners.across_eq, Corners.lanePlace, abs_le] <;> constructor <;> linarith
  have hR : ∀ (blk : Fin 3) (r : Bool), strandBlock (.rest blk r) = blk ∧
      strandPart (.rest blk r) = 3 * blk.val + bif r then 2 else 0 := fun _ _ => ⟨rfl, rfl⟩
  have hS : ∀ c, strandBlock (.slot c) = 1 ∧ strandPart (.slot c) = 4 := fun _ => ⟨rfl, rfl⟩
  have hL := fun j => (inside_laneName b k j).2
  have hne : ∀ u : Bool, (1 : Fin 3) ≠ bif u then 2 else 0 := by decide
  rcases mem_expandStrand hx with ⟨c, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ |
      ⟨r, m, rfl, rfl, hm₁, hm₂, hr⟩ | ⟨z, r, rfl, rfl, hz, hr, hmem⟩ <;>
    rcases mem_expandStrand hx' with ⟨c', rfl, rfl⟩ | ⟨j', rfl, rfl⟩ |
      ⟨r', m', rfl, rfl, hm₁', hm₂', hr'⟩ | ⟨z', r', rfl, rfl, hz', hr', hmem'⟩ <;>
    try dsimp only at *
  -- slot of the window and slot to the right
  case inl.inr.inr.inl =>
    cases r' <;> simp [hR, hS] at h
    simp at hr'
    have : (i.val : ℝ) + 2 ≤ m'.val := by exact_mod_cast (by omega : i.val + 2 ≤ m'.val)
    rw [pagePath_inside _ k (by rfl) hx, pagePath_rest _ k hm₁' hm₂', (across_lanePoint _ _ _).1]
    have := abs_le.1 (hslot c)
    simp [Coordinates.slant]
    linarith
  -- triangle of the window and slot to the right
  case inr.inl.inr.inr.inl =>
    cases r' <;> simp [hR, hL] at h hb
    · omega
    simp at hr'
    obtain ⟨hbot, htop⟩ := strandBlock_laneName b k j
    rw [hb] at hbot htop
    simp at hbot htop
    rw [pagePath_place, pagePath_rest _ k hm₁' hm₂', e]
    have h₁ := (across_window_mem (i := i) hζ.le (t := windowTable b k j)
      fun l => ⟨hbot l, htop l⟩).2
    have h₂ := window_lt_slot (i := i) (k := m') (by omega)
    simp [Coordinates.slant] at h₁ h₂ ⊢
    linarith
  -- slot to the left and what follows
  case inr.inr.inl.inl =>
    cases r <;> simp [hR, hS] at h
    simp at hr
    have : (m.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (by omega : m.val + 1 ≤ i.val)
    rw [pagePath_inside _ k (by rfl) hx', pagePath_rest _ k hm₁ hm₂, (across_lanePoint _ _ _).1]
    have := abs_le.1 (hslot c')
    simp [Coordinates.slant]
    linarith
  case inr.inr.inl.inr.inl =>
    cases r <;> simp [hR, hL] at h hb
    · simp at hr
      obtain ⟨hbot, htop⟩ := strandBlock_laneName b k j'
      rw [← hb] at hbot htop
      simp at hbot htop
      rw [pagePath_place, pagePath_rest _ k hm₁ hm₂, e]
      have h₁ := (across_window_mem (i := i) hζ.le (t := windowTable b k j')
        fun l => ⟨hbot l, htop l⟩).1
      have h₂ := slot_lt_window (i := i) (k := m) (by omega)
      simp [Coordinates.slant] at h₁ h₂ ⊢
      linarith
    · omega
  case inr.inr.inl.inr.inr.inl =>
    cases r <;> cases r' <;> simp [hR] at h
    simp at hr hr'
    rw [pagePath_rest _ k hm₁ hm₂, pagePath_rest _ k hm₁' hm₂']
    simp [Coordinates.slant]
    omega
  -- a triangle outside and one of the window
  case inr.inl.inr.inr.inr =>
    cases r' <;> cases hu : isUpperIndex z' <;>
      simp [hR, hL, hu] at h hb <;>
      try omega
    all_goals
      simp only [cond_true, mem_fanRight, true_and] at hmem'
      obtain ⟨m, hm, hl⟩ := hext j z' (by simp [hu, hb])
      rw [pagePath_place, pagePath_outside _ k hz', e]
      exact across_window_lt_row hζ.le
        (by simp [fanPlace, column, hu] at hmem' ⊢; omega) hz' hm hl
  case inr.inr.inr.inr.inl =>
    cases r <;> cases hu : isUpperIndex z <;>
      simp [hR, hL, hu] at h hb <;>
      try omega
    all_goals
      simp only [cond_false, mem_fanLeft, true_and] at hmem
      obtain ⟨m, hm, hl⟩ := hext j' z (by simp [hu, ← hb])
      rw [pagePath_place, pagePath_outside _ k hz, e]
      exact across_row_lt_window hζ.le
        (by simp [fanPlace, column, hu] at hmem ⊢; omega) hz hm hl
  case inr.inr.inr.inr.inr.inr =>
    cases r <;> cases r' <;> cases hu : isUpperIndex z <;> cases hu' : isUpperIndex z' <;>
      simp [hR, hu, hu'] at h hb
    all_goals
      simp only [cond_true, cond_false, mem_fanLeft, mem_fanRight, true_and] at hmem hmem'
      rw [pagePath_outside _ k hz, pagePath_outside _ k hz', e]
      exact across_row_lt (position_row_of_outside _ hz) (position_row_of_outside _ hz')
        (by rw [hu, hu']) (by omega)
  all_goals
    exfalso
    try simp [hR, hS, hL] at h hb
    all_goals first
    | omega
    | exact hne _ hb
    | exact hne _ hb.symm

omit ht in
/-- The strands of one rest stand in their order across. -/
theorem pairwise_expandStrand (y : Strand) :
    (expandStrand a k y).Pairwise fun x x' =>
      (Coordinates.slant (pagePath a k t x)).re < (Coordinates.slant (pagePath a k t x')).re := by
  obtain ⟨ζ, hζ, e⟩ := exists_letterPath_eq a t
  rcases y with ⟨blk, r⟩ | c | j | ⟨m, c⟩
  · fin_cases blk <;> cases r <;> simp only [expandStrand, restStrands, List.pairwise_map]
    all_goals first
    | (refine (List.pairwise_lt_finRange _).imp fun {p q} h => ?_
       rw [pagePath_rest a k (by simp; omega) (by simp; omega),
         pagePath_rest a k (by simp; omega) (by simp; omega)]
       simpa [Coordinates.slant] using h)
    | (refine List.Pairwise.imp_of_mem (fun {p q} hp hq h => ?_)
         (by first | exact (pairwise_fanPlace a.1 _).1 | exact (pairwise_fanPlace a.1 _).2)
       have hp' := hp
       have hq' := hq
       simp only [mem_fanLeft, mem_fanRight] at hp' hq'
       have houtp : ∀ j, windowIndex a.1 j ≠ p := fun j e => by
         have := fanPlace_windowIndex a.1 j; rw [e] at this; omega
       have houtq : ∀ j, windowIndex a.1 j ≠ q := fun j e => by
         have := fanPlace_windowIndex a.1 j; rw [e] at this; omega
       simp only [Function.comp_apply]
       rw [pagePath_outside a k houtp, pagePath_outside a k houtq, e]
       exact across_row_lt (position_row_of_outside _ houtp) (position_row_of_outside _ houtq)
         (hp'.1.trans hq'.1.symm) h)
  · exact List.pairwise_singleton _ _
  all_goals
    simp only [expandStrand, List.pairwise_map, List.pairwise_filter]
    refine (List.nodup_finRange 10).imp fun {j j'} hne hj hj' => ?_
    simp only [beq_iff_eq] at hj hj'
    exact absurd (laneName_injective _ _ _ _ (hj.trans hj'.symm)) hne

/-- **A row of a page is in the order across** when that of its window is. -/
theorem pairwise_pageRow_of_inside {W : List Strand}
    (hW : W.Pairwise fun y y' => strandPart y < strandPart y' ∨
      (strandPart y = strandPart y' ∧ inside y = true ∧ inside y' = true))
    (hin : (W.filter inside).Pairwise fun y y' =>
      (corners a.1).across (direction (share a.2 t)) y <
        (corners a.1).across (direction (share a.2 t)) y') :
    (pageRow a k W).Pairwise fun x x' =>
      (Coordinates.slant (pagePath a k t x)).re < (Coordinates.slant (pagePath a k t x')).re := by
  refine List.pairwise_flatMap.2 ⟨fun y _ => pairwise_expandStrand a k y, ?_⟩
  refine (hW.and (List.pairwise_filter.1 hin)).imp fun {y y'} h x hx x' hx' => ?_
  rcases h.1 with hlt | ⟨-, hy, hy'⟩
  · exact across_lt_of_strandPart a k ht hx hx' hlt
  · rw [pagePath_inside a k hy hx, pagePath_inside a k hy' hx', (across_lanePoint _ _ _).1,
      (across_lanePoint _ _ _).1]
    exact add_lt_add_right (h.2 hy hy') _

omit ht in
theorem parts_pictureRow : (∀ k : Fin 10, (pictureRow k).Pairwise fun y y' =>
      strandPart y < strandPart y' ∨
        (strandPart y = strandPart y' ∧ inside y = true ∧ inside y' = true)) ∧
    (Autonomous.braidList turnWord (pictureRow 4)).Pairwise fun y y' =>
      strandPart y < strandPart y' ∨
        (strandPart y = strandPart y' ∧ inside y = true ∧ inside y' = true) := by
  constructor <;> decide +kernel

/-- **The row of a page during a letter**, away from the turn. -/
theorem pairwise_pageRow
    (hturn : windowStep a.2 k = 4 → (direction (share a.2 t)).re ≤ -(7 / 10)) :
    (pageRow a k (pictureRow (windowStep a.2 k))).Pairwise fun x x' =>
      (Coordinates.slant (pagePath a k t x)).re < (Coordinates.slant (pagePath a k t x')).re :=
  pairwise_pageRow_of_inside a k ht (parts_pictureRow.1 _)
    ((corners a.1).pairwise_pictureRow (norm_direction _).le (allowed_share a.2 k ht) hturn)

/-- **The row before the turn.** -/
theorem pairwise_pageRow_turned (h4 : windowStep a.2 k = 4)
    (hR : 7 / 10 ≤ (direction (share a.2 t)).re) :
    (pageRow a k (Autonomous.braidList turnWord (pictureRow 4))).Pairwise fun x x' =>
      (Coordinates.slant (pagePath a k t x)).re < (Coordinates.slant (pagePath a k t x')).re :=
  pairwise_pageRow_of_inside a k ht parts_pictureRow.2
    ((corners a.1).pairwise_turned (norm_direction _).le (h4 ▸ allowed_share a.2 k ht) hR)

/-- **Where two strands of a page are seen at one point** the letter is in its turn, and of them
the one of smaller depth is in front. -/
theorem turn_of_pagePath_eq {x x' : PageStrand n} (hne : x ≠ x')
    (h : (Coordinates.slant (pagePath a k t x)).re = (Coordinates.slant (pagePath a k t x')).re) :
    windowStep a.2 k = 4 ∧ strandEntry a k x ∈ turning ∧ strandEntry a k x' ∈ turning ∧
      ((pagePath a k t x).im < (pagePath a k t x').im ↔
        flipDepth (strandEntry a k x) < flipDepth (strandEntry a k x')) := by
  have hx := mem_expandStrand_strandEntry a k x
  have hx' := mem_expandStrand_strandEntry a k x'
  set y := strandEntry a k x with hy
  set y' := strandEntry a k x' with hy'
  have hp : strandPart y = strandPart y' := by
    rcases lt_trichotomy (strandPart y) (strandPart y') with hlt | heq | hgt
    · exact absurd h (across_lt_of_strandPart a k ht hx hx' hlt).ne
    · exact heq
    · exact absurd h.symm (across_lt_of_strandPart a k ht hx' hx hgt).ne
  have hsame : y ≠ y' := fun e => by
    have hsymm : Std.Symm fun u v : PageStrand n => (Coordinates.slant (pagePath a k t u)).re ≠
        (Coordinates.slant (pagePath a k t v)).re := ⟨fun _ _ h => h.symm⟩
    exact ((pairwise_expandStrand a k y).imp (S := fun u v => (Coordinates.slant
      (pagePath a k t u)).re ≠ (Coordinates.slant (pagePath a k t v)).re)
        fun h => ne_of_lt h).forall
        hx (e ▸ hx') hne h
  have hin : inside y = true ∧ inside y' = true := by
    rcases y with ⟨blk, r⟩ | c | j | ⟨m, c⟩ <;> rcases y' with ⟨blk', r'⟩ | c' | j' | ⟨m', c'⟩ <;>
      simp [inside] <;> simp only [strandPart] at hp
    · exact hsame (by fin_cases blk <;> fin_cases blk' <;> cases r <;> cases r' <;>
        simp at hp ⊢)
    all_goals first
      | (cases r <;> simp at hp <;> omega)
      | (cases r' <;> simp at hp <;> omega)
  have hmem : ∀ u, inside (strandEntry a k u) = true →
      strandEntry a k u ∈ (pictureRow (windowStep a.2 k)).filter inside := fun u hu => by
    refine List.mem_filter.2 ⟨?_, hu⟩
    obtain ⟨z, hz, hzu⟩ := List.mem_flatMap.1 (mem_pageRow a k (List.Perm.refl _) u)
    rwa [strandEntry_of_mem a k hzu]
  have e₁ := pagePath_inside a k hin.1 hx (t := t)
  have e₂ := pagePath_inside a k hin.2 hx' (t := t)
  rw [e₁, e₂, (across_lanePoint _ _ _).1, (across_lanePoint _ _ _).1, add_right_inj] at h
  obtain ⟨h4, hm, hm', hd⟩ := (corners a.1).turn_of_across_eq (norm_direction _).le
    (allowed_share a.2 k ht) (hmem x hin.1) (hmem x' hin.2) hsame h
  refine ⟨h4, hm, hm', ?_⟩
  rw [e₁, e₂, (across_lanePoint _ _ _).2, (across_lanePoint _ _ _).2]
  exact hd

omit ht

/-! ### Two letters -/

/-- The point of a strand at rest. -/
def restPath (n : ℕ) : PageStrand n → ℂ :=
  Sum.elim (fun x => centroid (slots n) (rowTable n x)) (slots n)

theorem crossingCentres_one (i : Fin (n - 1)) : crossingCentres i 1 = slots n := by
  funext m
  simp only [crossingCentres, slots]
  split_ifs with h₁ h₂
  · apply Complex.ext <;> simp [crossingMid, h₁]
  · apply Complex.ext <;> simp [crossingMid, h₂]
    ring
  · rfl

theorem letterPath_ends : letterPath a 0 = slots n ∧
    letterPath a 1 = slots n ∘ Braid.BraidGroup.adjSwap n a.1 := by
  obtain ⟨i, b⟩ := a
  have h₀ : direction 0 = 1 := by apply Complex.ext <;> simp [direction]
  have h₁ : direction 1 = -1 := by apply Complex.ext <;> simp [direction]
  have hs : crossingCentres i (-1) = slots n ∘ Braid.BraidGroup.adjSwap n i := by
    rw [← crossingCentres_swap, crossingCentres_one]
  rw [letterPath_eq, letterPath_eq]
  cases b <;> simp [share, Real.smoothTransition.zero, Real.smoothTransition.one, h₀, h₁, hs,
    crossingCentres_one]

/-- A letter starts at rest. -/
theorem pagePath_zero : pagePath a 0 0 = restPath n := by
  funext x
  rcases x with x | m <;> simp [pagePath, restPath, (letterPath_ends a).1]

/-- A letter ends at rest, renumbered. -/
theorem pagePath_one (x : PageStrand n) : pagePath a 9 1 x =
    restPath n (Sum.map (closeIndex a) (Braid.BraidGroup.adjSwap n a.1) x) := by
  rcases x with x | m <;> simp only [pagePath, restPath, Sum.elim_inl, Sum.elim_inr, Sum.map_inl,
    Sum.map_inr, (letterPath_ends a).2]
  · have h : (letterFlips a).take (9 : Fin 10).val = letterFlips a :=
      List.take_of_length_le (length_letterFlips a).le
    rw [h, ← after_letterFlips a x]
    simp [centroid, renameTri, Model.position_rename]
  · rfl

/-- **The row after a letter is the row before any letter**, renumbered. -/
theorem pageRow_join (a' : Fin (n - 1) × Bool) :
    (pageRow a 9 (pictureRow (windowStep a.2 9))).map
        (Sum.map (closeIndex a) (Braid.BraidGroup.adjSwap n a.1)) =
      pageRow a' 0 (pictureRow (windowStep a'.2 0)) := by
  have hstep : ∀ b, windowStep b 0 ≠ 4 ∧ windowStep b 9 ≠ 4 := by decide
  have h₀ : (0 : ℝ) ∈ Set.Icc (turnTime a'.2 (0 : Fin 10)) (turnTime a'.2 ((0 : Fin 10) + 1 : ℕ)) :=
    ⟨le_of_eq (by simp [turnTime]), by
      have := turnTime_le_succ a'.2 0; simpa [turnTime] using this⟩
  have h₁ : (1 : ℝ) ∈ Set.Icc (turnTime a.2 (9 : Fin 10))
      (turnTime a.2 ((9 : Fin 10) + 1 : ℕ)) := by
    have := quarter_nonneg
    cases a.2 <;> simp [turnTime, this]
  have p₀ := pairwise_pageRow a' 0 h₀ fun h => absurd h (hstep _).1
  have p₁ := pairwise_pageRow a 9 h₁ fun h => absurd h (hstep _).2
  rw [pagePath_zero] at p₀
  simp only [pagePath_one] at p₁
  let R : PageStrand n → PageStrand n → Prop := fun u v =>
    (Coordinates.slant (restPath n u)).re < (Coordinates.slant (restPath n v)).re
  have p₁' : ((pageRow a 9 (pictureRow (windowStep a.2 9))).map
      (Sum.map (closeIndex a) (Braid.BraidGroup.adjSwap n a.1))).Pairwise R :=
    List.pairwise_map.2 p₁
  have nodup : ∀ {l : List (PageStrand n)}, l.Pairwise R → l.Nodup := fun h =>
    List.nodup_iff_pairwise_ne.2 (h.imp fun {u v} (huv : R u v) (e : u = v) =>
      lt_irrefl _ (e ▸ huv : R v v))
  refine List.Perm.eq_of_pairwise (fun u v _ _ h h' => absurd (h' : _ < _) (h : _ < _).not_gt)
    p₁' p₀ ((List.perm_ext_iff_of_nodup (nodup p₁') (nodup p₀)).2 fun x => ?_)
  refine iff_of_true ?_ (mem_pageRow a' 0 (List.Perm.refl _) x)
  obtain ⟨u, rfl⟩ := (Equiv.sumCongr (closeIndex a)
    (Braid.BraidGroup.adjSwap n a.1)).surjective x
  exact List.mem_map_of_mem (mem_pageRow a 9 (List.Perm.refl _) u)

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
