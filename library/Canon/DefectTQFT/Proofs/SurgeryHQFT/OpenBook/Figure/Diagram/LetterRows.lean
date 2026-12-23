/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowRows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Turning

/-!
# The strands of a letter on the screen

While the centres make one letter the strands of its window are those of the picture of a letter:
a letter with the slit from the left above runs through the rows backwards and reads the two slots
with their names exchanged.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.laneName`, `windowStep`: names and rows in a letter.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.lanePoint`: the point of a strand on the page.

## Main results

* `centroid_windowTable`, `letterPath_left`, `letterPath_right`: the strands are where named.
* `screen_lt_iff_across`, `screen_fst_lt_iff_im`: the screen.
* `pairwise_screen_letter`, `turn_of_screen_eq`: the order across and the turn.
-/

open DefectTQFT.BookPicture (Strand flipDepth)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (screen slant straightPos straightScale)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (centroid toSpace straightPoint)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (position)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {n : ℕ}

/-- The step of the table of a window that a letter is at after `k` flips. -/
def windowStep (b : Bool) (k : Fin 10) : Fin 10 :=
  bif b then k.rev else k

/-- The strand at a place of the window of a letter. -/
def laneName (b : Bool) (k : Fin 10) (j : Fin 10) : Strand :=
  windowName (windowStep b k) (bif b then turnPlace true j else j)

/-- The share of the half turn made at a time of a letter, counted as for the slit from the left
below. -/
def share (b : Bool) (t : ℝ) : ℝ :=
  bif b then 1 - Real.smoothTransition t else Real.smoothTransition t

/-- The point on the page of a strand of the window at a time of a letter. -/
def lanePoint (i : Fin (n - 1)) (ζ : ℂ) (x : Strand) : ℂ :=
  crossingMid i + (corners i).lanePlace ζ x

/-- The places of a row of a letter, each once. -/
theorem perm_laneName : ∀ (b : Bool) (k : Fin 10),
    ((pictureRow (windowStep b k)).filter inside).Perm
      (.slot b :: .slot (!b) :: List.ofFn (laneName b k)) := by
  decide +kernel

theorem place_exchange (F : Corners) (ζ : ℂ) (u : Local) :
    F.place (-ζ) (exchange u) = F.place ζ u := by
  cases u <;> simp [exchange, Corners.place]

theorem sum_anticlockwise {V : Type*} (t : Ordered V) (g : V → ℂ) :
    ∑ l, g (anticlockwise t l) = ∑ l, g (t.1 l) :=
  Equiv.sum_comp (turnover t.2) fun l => g (t.1 l)

/-- **The strand of a triangle of a letter is the one of its name.** -/
theorem centroid_windowTable (i : Fin (n - 1)) (b : Bool) (k j : Fin 10) (ζ : ℂ) :
    centroid (crossingCentres i (bif b then -ζ else ζ)) (renameTri (embed i) (windowTable b k j)) =
      lanePoint i ζ (laneName b k j) := by
  have e : ∑ l, (corners i).place (bif b then -ζ else ζ) ((windowTable b k j).1 l) =
      ∑ l, (corners i).place ζ
        (window (windowStep b k) (bif b then turnPlace true j else j) l) := by
    rw [← sum_anticlockwise]
    have h := anticlockwise_windowTable k j
    cases b
    · rw [h.1]
      rfl
    · rw [h.2]
      exact Finset.sum_congr rfl fun l _ => place_exchange _ _ _
  rw [lanePoint, laneName, Corners.lanePlace_windowName, ← e, centroid]
  simp only [renameTri, Function.comp_apply, position_embed, Fin.sum_univ_three]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The centres of a letter, by the share of its half turn. -/
theorem letterPath_eq (i : Fin (n - 1)) (b : Bool) (t : ℝ) :
    letterPath (i, b) t =
      crossingCentres i (bif b then -direction (share b t) else direction (share b t)) := by
  rw [show letterPath (i, b) t = fun k => Braid.halfTurn (i, b) k t from rfl, centres_letter]
  cases b <;> rfl

/-- The slit from the left is the slot of the letter's name. -/
theorem letterPath_left (i : Fin (n - 1)) (b : Bool) (t : ℝ) {k : Fin n} (hk : k.val = i.val) :
    letterPath (i, b) t k = lanePoint i (direction (share b t)) (.slot b) := by
  rw [letterPath_eq]
  cases b <;> simp [crossingCentres, lanePoint, Corners.lanePlace, hk]
  ring

/-- The slit from the right is the other slot. -/
theorem letterPath_right (i : Fin (n - 1)) (b : Bool) (t : ℝ) {k : Fin n}
    (hk : k.val = i.val + 1) :
    letterPath (i, b) t k = lanePoint i (direction (share b t)) (.slot (!b)) := by
  rw [letterPath_eq]
  cases b <;> simp [crossingCentres, lanePoint, Corners.lanePlace, hk]

/-- Between its flips a letter has a direction at which its step of the window is allowed. -/
theorem allowed_share (b : Bool) (k : Fin 10) {t : ℝ}
    (ht : t ∈ Set.Icc (turnTime b k) (turnTime b (k + 1))) :
    Corners.Allowed (windowStep b k) (direction (share b t)) :=
  allowed_of_mem (share_mem_interval b k ht)

/-! ### The screen -/

theorem screen_snd_eq (ε : ℝ) (z : ℂ) (t : ℝ) :
    (screen n ε (toSpace z t)).2.1 =
      4 / 3 * straightScale n * (slant z).re +
        (4 / 3 * ((straightPos n 0).re - Model.mid n) + 1 / 2) := by
  simp [screen, slant, straightPos, straightPoint, toSpace]
  ring

/-- **Across on the screen is across.** -/
theorem screen_lt_iff_across (i : Fin (n - 1)) (ζ : ℂ) (ε t : ℝ) (x y : Strand) :
    (screen n ε (toSpace (lanePoint i ζ x) t)).2.1 <
        (screen n ε (toSpace (lanePoint i ζ y) t)).2.1 ↔
      (corners i).across ζ x < (corners i).across ζ y := by
  have hs : (0 : ℝ) < 4 / 3 * straightScale n :=
    mul_pos (by norm_num) (Coordinates.straightScale_pos n)
  rw [screen_snd_eq, screen_snd_eq, add_lt_add_iff_right, mul_lt_mul_iff_of_pos_left hs]
  simp [lanePoint, Corners.across_eq, slant, crossingMid, add_assoc]

/-- **Lower on the page is nearer on the screen.** -/
theorem screen_fst_lt_iff_im (i : Fin (n - 1)) (ζ : ℂ) (ε t : ℝ) (x y : Strand) :
    (screen n ε (toSpace (lanePoint i ζ x) t)).1 < (screen n ε (toSpace (lanePoint i ζ y) t)).1 ↔
      ((corners i).lanePlace ζ y).im < ((corners i).lanePlace ζ x).im := by
  have hs := Coordinates.straightScale_pos n
  simp [screen, slant, straightPos, straightPoint, toSpace, lanePoint, crossingMid,
    mul_lt_mul_iff_of_pos_left hs]

/-- **The rows of a letter on the screen**: away from the turn the strands stand as in the row. -/
theorem pairwise_screen_letter (i : Fin (n - 1)) (b : Bool) (k : Fin 10) {t : ℝ}
    (ht : t ∈ Set.Icc (turnTime b k) (turnTime b (k + 1)))
    (hturn : windowStep b k = 4 → (direction (share b t)).re ≤ -(7 / 10)) (ε : ℝ) :
    ((pictureRow (windowStep b k)).filter inside).Pairwise fun x y =>
      (screen n ε (toSpace (lanePoint i (direction (share b t)) x) t)).2.1 <
        (screen n ε (toSpace (lanePoint i (direction (share b t)) y) t)).2.1 :=
  ((corners i).pairwise_pictureRow (norm_direction _).le (allowed_share b k ht) hturn).imp
    fun {x y} h => (screen_lt_iff_across i _ ε t x y).2 h

/-- **The other end of the turn**: while the direction still points to the right the strands stand
as in the row before the turn. -/
theorem pairwise_screen_turned (i : Fin (n - 1)) (b : Bool) (k : Fin 10) {t : ℝ}
    (ht : t ∈ Set.Icc (turnTime b k) (turnTime b (k + 1))) (h4 : windowStep b k = 4)
    (hR : 7 / 10 ≤ (direction (share b t)).re) (ε : ℝ) :
    ((Autonomous.braidList turnWord (pictureRow 4)).filter inside).Pairwise fun x y =>
      (screen n ε (toSpace (lanePoint i (direction (share b t)) x) t)).2.1 <
        (screen n ε (toSpace (lanePoint i (direction (share b t)) y) t)).2.1 :=
  ((corners i).pairwise_turned (norm_direction _).le (h4 ▸ allowed_share b k ht) hR).imp
    fun {x y} h => (screen_lt_iff_across i _ ε t x y).2 h

/-- **Where two strands of a letter are seen at one point** it is in the turn, and of them the one
of smaller depth is in front. -/
theorem turn_of_screen_eq (i : Fin (n - 1)) (b : Bool) (k : Fin 10) {t : ℝ}
    (ht : t ∈ Set.Icc (turnTime b k) (turnTime b (k + 1))) (ε : ℝ) {x y : Strand}
    (hx : x ∈ (pictureRow (windowStep b k)).filter inside)
    (hy : y ∈ (pictureRow (windowStep b k)).filter inside) (hne : x ≠ y)
    (e : (screen n ε (toSpace (lanePoint i (direction (share b t)) x) t)).2.1 =
      (screen n ε (toSpace (lanePoint i (direction (share b t)) y) t)).2.1) :
    windowStep b k = 4 ∧ x ∈ turning ∧ y ∈ turning ∧
      ((screen n ε (toSpace (lanePoint i (direction (share b t)) x) t)).1 <
        (screen n ε (toSpace (lanePoint i (direction (share b t)) y) t)).1 ↔
          flipDepth y < flipDepth x) := by
  set ζ := direction (share b t)
  have e' : (corners i).across ζ y = (corners i).across ζ x := le_antisymm
    (not_lt.1 fun h => e.not_lt ((screen_lt_iff_across i ζ ε t x y).2 h))
    (not_lt.1 fun h => e.symm.not_lt ((screen_lt_iff_across i ζ ε t y x).2 h))
  obtain ⟨h4, hyt, hxt, hd⟩ := (corners i).turn_of_across_eq (norm_direction _).le
    (allowed_share b k ht) hy hx hne.symm e'
  exact ⟨h4, hxt, hyt, (screen_fst_lt_iff_im i ζ ε t x y).trans hd⟩

/-- The neighbours of a window are within five halves of its middle. -/
theorem corners_bounds (i : Fin (n - 1)) :
    -(5 / 2) ≤ (corners i).left.re ∧ (corners i).right.re ≤ 5 / 2 := by
  have hn : i.val + 2 ≤ n := by omega
  refine ⟨?_, ?_⟩
  · by_cases h : i.val = 0
    · have h' := (gapLeft_mem (c := slots n) ⟨i.val, by omega⟩ fun _ => rfl).2.1
      simp [corners, crossingMid, h] at h' ⊢
      linarith
    · simp [corners, gapLeft, Fin.ext_iff, h, position, crossingMid, slots, Model.slitDir,
        Fin.val_pred]
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h)]
      linarith
  · by_cases h : i.val + 2 = n
    · have h' := (gapRight_mem (c := slots n) ⟨i.val + 2, by omega⟩ fun _ => rfl).2.1
      simp [corners, crossingMid] at h' ⊢
      have : (i.val : ℝ) + 2 = n := by exact_mod_cast h
      linarith
    · simp [corners, gapRight, Fin.ext_iff, h, position, crossingMid, slots, Model.slitDir]
      linarith

/-- **A middle triangle of a letter stays strictly inside its window.** -/
theorem abs_across_laneName_lt (i : Fin (n - 1)) (b : Bool) (k j : Fin 10) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (h : ∀ l, (windowTable b k j).1 l ≠ .bot ∧ (windowTable b k j).1 l ≠ .top) :
    |(corners i).across ζ (laneName b k j)| < 4 / 3 := by
  refine (corners i).abs_across_lt (corners_bounds i).1 (corners_bounds i).2 hζ fun l => ?_
  obtain ⟨l', rfl⟩ := (turnover (windowTable b k j).2).surjective l
  cases b
  · have := congrFun (anticlockwise_windowTable k j).1 (turnover (windowTable false k j).2 l')
    simpa [windowStep, ← this, anticlockwise] using h _
  · have := congrFun (anticlockwise_windowTable k j).2 (turnover (windowTable true k j).2 l')
    rw [anticlockwise_turnover] at this
    have hh := this ▸ h l'
    constructor <;> intro e
    · exact hh.1 (by simp_all [windowStep, exchange])
    · exact hh.2 (by simp_all [windowStep, exchange])

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
