/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Screen
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Positive
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPictureRun

/-!
# The rows of a window on the screen

Seen on the screen, across is the real part with a twentieth of the imaginary part and what is
lower on the page is in front.  The two slots and the barycentres of the ten triangles of a window
stand, after every number of flips, in the order of the rows of the picture of a letter.  Only
while the two slots turn between the fourth and the fifth flip do strands cross: the two slots
and the two inner triangles, each in front of those above it on the page.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.windowName`: the strand at a place of the window.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.pictureRow`, `turnWord`, `turning`: the rows and the
  crossings of the turn.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Corners.lanePlace`: the place of a strand on the page.

## Main results

* `Corners.pairwise_pictureRow`, `Corners.pairwise_turned`: the order across.
* `Corners.pairwise_beside`, `Corners.turn_of_across_eq`: the turn.
* `Corners.abs_across_lt`: the middle strands stay near the middle of the window.
-/

open DefectTQFT.BookPicture (Strand startRow letterRow replaced flipDepth)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (slant)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

/-! ### The names -/

/-- The strand at a place of the window after `k` flips. -/
def windowName : ℕ → Fin 10 → Strand
  | 0 => .old
  | k + 1 => if h : k < 9 then
      Function.update (Function.update (windowName k) (flipped ⟨k, h⟩).1.1 (.new ⟨k, h⟩ false))
        (flipped ⟨k, h⟩).2.1 (.new ⟨k, h⟩ true)
    else windowName k

/-- The row of the picture of a letter that stands in the straight picture after `k` flips. -/
def pictureRow : Fin 10 → List Strand
  | 0 => startRow
  | 1 => replaced (.old 3) (.old 5) 13 (letterRow 1)
  | 2 => replaced (.old 1) (.new 1 true) 13 (letterRow 2)
  | 3 => replaced (.new 0 true) (.old 8) 3 (letterRow 3)
  | 4 => replaced (.new 0 false) (.new 1 false) 8 (letterRow 4)
  | 5 => letterRow 4
  | 6 => letterRow 5
  | 7 => letterRow 6
  | 8 => letterRow 7
  | 9 => letterRow 8

/-- The crossings of the turn, read from the row after it to the row before it. -/
def turnWord : List (ℕ × Bool) :=
  [(7, false), (8, false), (9, false), (7, false), (8, false), (7, false)]

/-- The strands of the turn, the front one first. -/
def turning : List Strand :=
  [.slot false, .new 1 false, .new 0 false, .slot true]

/-- Whether a strand is one of the window. -/
def inside : Strand → Bool
  | .rest _ _ => false
  | _ => true

theorem isLayered_turnWord : Autonomous.IsLayered flipDepth turnWord (pictureRow 4) = true := by
  decide +kernel

theorem pairwise_flipDepth_turning :
    turning.Pairwise fun x y => flipDepth x < flipDepth y := by
  decide +kernel

/-- A row has the two slots and the ten strands at the places of the window, each once. -/
theorem perm_pictureRow : ∀ k : Fin 10,
    ((pictureRow k).filter inside).Perm
      (.slot false :: .slot true :: List.ofFn (windowName k)) := by
  decide +kernel

namespace Corners

/-- **The place of a strand on the page**, seen from the middle of the crossing: a slot at its
centre, a triangle at its barycentre.  The rests of the blocks are not placed. -/
def lanePlace (F : Corners) (ζ : ℂ) : Strand → ℂ
  | .slot c => (bif c then 1 / 2 else -(1 / 2) : ℝ) • ζ
  | .old j => (1 / 3 : ℝ) • ∑ l, F.place ζ (windowStart j l)
  | .new m c => (1 / 3 : ℝ) • ∑ l, F.place ζ ((bif c then (flipped m).2 else (flipped m).1).2 l)
  | .rest _ _ => 0

theorem lanePlace_windowName (F : Corners) (ζ : ℂ) :
    ∀ (k : ℕ) (j : Fin 10),
      F.lanePlace ζ (windowName k j) = (1 / 3 : ℝ) • ∑ l, F.place ζ (window k j l)
  | 0, _ => rfl
  | k + 1, j => by
    by_cases h : k < 9
    · simp only [windowName, window, dif_pos h, Function.update_apply]
      split_ifs
      · rfl
      · rfl
      · exact lanePlace_windowName F ζ k j
    · simpa only [windowName, window, dif_neg h] using lanePlace_windowName F ζ k j

/-- Where a strand is seen across. -/
abbrev across (F : Corners) (ζ : ℂ) (x : Strand) : ℝ :=
  (slant (F.lanePlace ζ x)).re

variable (F : Corners) {ζ : ℂ}

theorem across_eq (x : Strand) :
    F.across ζ x = (F.lanePlace ζ x).re + (F.lanePlace ζ x).im / 20 := by
  simp [across, slant]

/-- A row in strict order from the comparisons of its neighbours. -/
theorem pairwise_of_isChain {ζ : ℂ} {l : List Strand}
    (h : l.IsChain fun x y => F.across ζ x < F.across ζ y) :
    l.Pairwise fun x y => F.across ζ x < F.across ζ y :=
  List.isChain_iff_pairwise.1 h

set_option maxHeartbeats 2000000 in
-- a hundred comparisons of barycentres
/-- **Between two flips, away from the turn, the window is seen in the order of its row.** -/
theorem pairwise_pictureRow {k : Fin 10} (hζ : ‖ζ‖ ≤ 1) (hk : Allowed k ζ)
    (hturn : k = 4 → ζ.re ≤ -(7 / 10)) :
    ((pictureRow k).filter inside).Pairwise fun x y => F.across ζ x < F.across ζ y := by
  refine F.pairwise_of_isChain ?_
  obtain ⟨hR, hU, hL⟩ := hk
  have hx := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ)
  have hy := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ)
  have hH := F.high_ge
  have hm := abs_le.1 F.axisAt_le
  have hl := F.left_re
  have hl' := F.left_re_ge
  have hli := abs_le.1 F.left_im
  have hr := F.right_re
  have hr' := F.right_re_le
  have hri := abs_le.1 F.right_im
  fin_cases k <;>
    simp [pictureRow, startRow, letterRow, DefectTQFT.BookPicture.strands,
      DefectTQFT.BookPicture.pairAt, Autonomous.flatMap', Autonomous.pairE, inside,
      List.filter, List.isChain_cons_cons] at hR hU hL hturn ⊢ <;>
    simp [across_eq, lanePlace, Fin.sum_univ_three, windowStart, flipped, place,
      Model.slitDir, abs_le] at * <;>
    constructorm* _ ∧ _ <;> linarith

set_option maxHeartbeats 2000000 in
-- eleven comparisons of barycentres
/-- **Before the turn** the row is the one from which the turn starts. -/
theorem pairwise_turned (hζ : ‖ζ‖ ≤ 1) (hk : Allowed 4 ζ) (hR : 7 / 10 ≤ ζ.re) :
    ((Autonomous.braidList turnWord (pictureRow 4)).filter inside).Pairwise
      fun x y => F.across ζ x < F.across ζ y := by
  refine F.pairwise_of_isChain ?_
  obtain ⟨-, hU, -⟩ := hk
  obtain ⟨hU, hU'⟩ := hU (by decide) (by decide)
  have hx := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ)
  have hy := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ)
  have hH := F.high_ge
  have hm := abs_le.1 F.axisAt_le
  have hl := F.left_re
  have hl' := F.left_re_ge
  have hli := abs_le.1 F.left_im
  have hr := F.right_re
  have hr' := F.right_re_le
  have hri := abs_le.1 F.right_im
  simp [pictureRow, letterRow, turnWord, Autonomous.braidList, Autonomous.swapAt,
    DefectTQFT.BookPicture.strands, DefectTQFT.BookPicture.pairAt, Autonomous.flatMap',
    Autonomous.pairE, inside, List.filter, List.isChain_cons_cons] at ⊢
  simp [across_eq, lanePlace, Fin.sum_univ_three, windowStart, flipped, place,
    Model.slitDir, abs_le] at *
  constructorm* _ ∧ _ <;> linarith

set_option maxHeartbeats 2000000 in
-- forty comparisons of barycentres
/-- **During the turn** every other strand keeps its place beside each of the four. -/
theorem pairwise_beside (hζ : ‖ζ‖ ≤ 1) (hk : Allowed 4 ζ) {t : Strand} (ht : t ∈ turning) :
    ((pictureRow 4).filter fun y => inside y && (y == t || !turning.contains y)).Pairwise
      fun x y => F.across ζ x < F.across ζ y := by
  refine F.pairwise_of_isChain ?_
  obtain ⟨-, hU, -⟩ := hk
  obtain ⟨hU, hU'⟩ := hU (by decide) (by decide)
  have hx := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ)
  have hy := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ)
  have hH := F.high_ge
  have hm := abs_le.1 F.axisAt_le
  have hl := F.left_re
  have hl' := F.left_re_ge
  have hli := abs_le.1 F.left_im
  have hr := F.right_re
  have hr' := F.right_re_le
  have hri := abs_le.1 F.right_im
  simp only [turning, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    simp [pictureRow, letterRow, DefectTQFT.BookPicture.strands, DefectTQFT.BookPicture.pairAt,
      Autonomous.flatMap', Autonomous.pairE, inside, turning,
      List.isChain_cons_cons] <;>
    simp [across_eq, lanePlace, Fin.sum_univ_three, windowStart, flipped, place,
      Model.slitDir, abs_le] at * <;>
    constructorm* _ ∧ _ <;> linarith

/-- **In the turn the front strand is the lower one.** -/
theorem im_lt_of_flipDepth (hζ : ‖ζ‖ ≤ 1) (hk : Allowed 4 ζ) :
    turning.Pairwise fun x y => (F.lanePlace ζ x).im < (F.lanePlace ζ y).im := by
  have hU := (hk.2.1 (by decide) (by decide)).1
  have hy := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ)
  simp [turning, lanePlace, Fin.sum_univ_three, flipped, place, Model.slitDir]
  constructorm* _ ∧ _ <;> linarith

/-- **Strands of a window that are seen at one point** are two strands of the turn, and the lower
one has the smaller depth. -/
theorem turn_of_across_eq {k : Fin 10} (hζ : ‖ζ‖ ≤ 1) (hk : Allowed k ζ) {x y : Strand}
    (hx : x ∈ (pictureRow k).filter inside) (hy : y ∈ (pictureRow k).filter inside)
    (hne : x ≠ y) (e : F.across ζ x = F.across ζ y) :
    k = 4 ∧ x ∈ turning ∧ y ∈ turning ∧
      ((F.lanePlace ζ x).im < (F.lanePlace ζ y).im ↔ flipDepth x < flipDepth y) := by
  have hsymm : Std.Symm fun a b : Strand => F.across ζ a ≠ F.across ζ b := ⟨fun _ _ h => h.symm⟩
  have key : ∀ {l : List Strand}, l.Pairwise (fun a b => F.across ζ a < F.across ζ b) →
      x ∈ l → y ∈ l → False := fun {l} hl hxl hyl =>
    ((hl.imp (S := fun a b => F.across ζ a ≠ F.across ζ b) fun {a b} h => ne_of_lt h).forall
      hxl hyl hne) e
  obtain rfl : k = 4 := by
    by_contra h4
    exact key (F.pairwise_pictureRow hζ hk fun h => absurd h h4) hx hy
  rw [List.mem_filter] at hx hy
  have hxy : x ∈ turning ∧ y ∈ turning := by
    by_contra hn
    by_cases hxt : x ∈ turning
    · exact key (F.pairwise_beside hζ hk hxt) (by simp [hx.1, hx.2])
        (by simp [hy.1, hy.2, show y ∉ turning from fun h => hn ⟨hxt, h⟩])
    · by_cases hyt : y ∈ turning
      · exact key (F.pairwise_beside hζ hk hyt) (by simp [hx.1, hx.2, hxt]) (by simp [hy.1, hy.2])
      · exact key (F.pairwise_beside hζ hk (t := .slot false) (by simp [turning]))
          (by simp [hx.1, hx.2, hxt]) (by simp [hy.1, hy.2, hyt])
  obtain ⟨hxt, hyt⟩ := hxy
  refine ⟨rfl, hxt, hyt, ?_⟩
  have h₁ := F.im_lt_of_flipDepth hζ hk
  have h₂ := pairwise_flipDepth_turning
  have h := (h₁.and h₂).imp (S := fun a b : Strand =>
    ((F.lanePlace ζ a).im < (F.lanePlace ζ b).im ↔ flipDepth a < flipDepth b) ∧
      ((F.lanePlace ζ b).im < (F.lanePlace ζ a).im ↔ flipDepth b < flipDepth a))
    fun {a b} h => ⟨iff_of_true h.1 h.2, iff_of_false h.1.not_gt h.2.not_gt⟩
  have hsymm' : Std.Symm fun a b : Strand =>
      ((F.lanePlace ζ a).im < (F.lanePlace ζ b).im ↔ flipDepth a < flipDepth b) ∧
        ((F.lanePlace ζ b).im < (F.lanePlace ζ a).im ↔ flipDepth b < flipDepth a) :=
    ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  exact (h.forall hxt hyt hne).1

/-- The corners a middle triangle may have. -/
theorem avoids_two_neighbours : ∀ (k : Fin 10) (j : Fin 10),
    (∀ l, window k j l ≠ .bot ∧ window k j l ≠ .top) →
      ∃ l, ∀ l', l' ≠ l → window k j l' ≠ .p ∧ window k j l' ≠ .q := by
  decide +kernel

/-- **A triangle away from the bottom and the top stays near the middle of its window.** -/
theorem abs_across_lt (hl : -(5 / 2) ≤ F.left.re) (hr : F.right.re ≤ 5 / 2) (hζ : ‖ζ‖ ≤ 1)
    {k : Fin 10} {j : Fin 10} (h : ∀ l, window k j l ≠ .bot ∧ window k j l ≠ .top) :
    |F.across ζ (windowName k j)| < 4 / 3 := by
  set g : Local → ℝ := fun u => (F.place ζ u).re + (F.place ζ u).im / 20
  have hx := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ)
  have hy := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ)
  have hl' := F.left_re
  have hli := abs_le.1 F.left_im
  have hr' := F.right_re
  have hri := abs_le.1 F.right_im
  have big : ∀ u, u ≠ .bot → u ≠ .top → |g u| ≤ 13 / 5 := fun u h₁ h₂ => by
    cases u <;> first | contradiction |
      (simp [g, place, Model.slitDir, abs_le]; constructor <;> linarith)
  have small : ∀ u, u ≠ .bot → u ≠ .top → u ≠ .p → u ≠ .q → |g u| ≤ 3 / 5 :=
    fun u h₁ h₂ h₃ h₄ => by
    cases u <;> first | contradiction |
      (simp [g, place, Model.slitDir, abs_le]; constructor <;> linarith)
  obtain ⟨l, hl⟩ := avoids_two_neighbours k j h
  have e : F.across ζ (windowName k j) = (∑ m, g (window k j m)) / 3 := by
    simp [across_eq, lanePlace_windowName, Fin.sum_univ_three, g]
    ring
  rw [e, abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3), div_lt_iff₀ three_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum (g := fun m =>
    if m = l then (13 / 5 : ℝ) else 3 / 5) fun m _ => ?_).trans_lt ?_)
  · split_ifs with hm
    · exact big _ (h m).1 (h m).2
    · exact small _ (h m).1 (h m).2 (hl m hm).1 (hl m hm).2
  · fin_cases l <;> simp [Fin.sum_univ_three] <;> norm_num

end Corners

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
