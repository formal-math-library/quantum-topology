/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.FlipFraming
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterRows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LaneBlocks

/-!
# The framings of the strands of a book are never seen as points

The strand of a triangle is framed from its last corner to its first.  A triangle of the row has
the bottom first or the top last, and no triangle has both, so there this chord is steep and, seen
a little from the side, has a place across, and it points towards the viewer.  The other triangles
of the excursions at rest are those at the faces of their flips, and those of a crossing have six
kinds of chord, none of which comes upright while its triangle is there.  So at every time every
strand of the open book of a word has a framing with a place across.

## Main results

* `Model.IsCentres.slant_chord`: the chords at the bottom and at the top.
* `Stages.slant_laneFraming_rowTable`: the triangles of the row, also towards the viewer.
* `Stages.slant_laneFraming_book`: the strands of a book.
-/

open Function Set

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open Cell (laneFraming)
open Coordinates (slant slant_re)
open Model (Vertex position slitDir mid halfWide peak rename centres)
open Stages (Ordered Local slots)

variable {n : ℕ}

theorem Cell.slant_laneFraming_re (c : Fin n → ℂ) (t : Ordered (Vertex n)) :
    (slant (laneFraming c t)).re =
      (slant (position c (t.1 0))).re - (slant (position c (t.1 2))).re := by
  simp [laneFraming, slant_re]
  ring

/-- **A chord from the bottom or to the top** has a place across and points to the viewer. -/
theorem Model.IsCentres.slant_chord {c : Fin n → ℂ} (hc : Model.IsCentres c)
    {t : Ordered (Vertex n)}
    (h : (t.1 0 = .bottom ∧ t.1 2 ≠ .bottom ∧ t.1 2 ≠ .top) ∨
      (t.1 2 = .top ∧ t.1 0 ≠ .bottom ∧ t.1 0 ≠ .top)) :
    (slant (laneFraming c t)).re ≠ 0 ∧ (laneFraming c t).im < 0 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [Cell.slant_laneFraming_re]
  have hbot : (slant (position c .bottom)).re = mid n - peak n / 20 ∧
      (position c .bottom).im = -peak n := by
    simp [position, slant_re]
    ring
  have htop : (slant (position c .top)).re = mid n + peak n / 20 ∧
      (position c .top).im = peak n := by
    simp [position, slant_re]
  rcases h with ⟨e, hb, ht⟩ | ⟨e, hb, ht⟩ <;>
  · obtain ⟨h₁, h₂⟩ := hc.band hb ht
    rw [abs_le] at h₁ h₂
    simp only [laneFraming, Complex.sub_im, e, hbot.1, hbot.2, htop.1, htop.2]
    simp only [peak, halfWide] at h₁ ⊢
    constructor
    · intro h0
      linarith
    · linarith

namespace Stages

/-- The chord of a triangle is at the bottom or at the top, or not at either. -/
theorem rowTable_chord (x : Fin (4 * (n + 1))) :
    ((rowTable n x).1 0 = .bottom ∧ (rowTable n x).1 2 ≠ .bottom ∧ (rowTable n x).1 2 ≠ .top) ∨
      ((rowTable n x).1 2 = .top ∧ (rowTable n x).1 0 ≠ .bottom ∧ (rowTable n x).1 0 ≠ .top) := by
  have key : ∀ g : Fin (n + 1),
      (gapLeft g ≠ .bottom ∧ gapLeft g ≠ .top) ∧ gapRight g ≠ .bottom ∧ gapRight g ≠ .top :=
    fun g => by
    constructor <;> simp only [gapLeft, gapRight] <;> split_ifs <;> simp
  simp only [rowTable, rowStage, comp_apply]
  rcases (number n).symm x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;>
    simp [row, rowClockwise, turnover, Equiv.swap_apply_of_ne_of_ne, key]

/-- **The strands of the row** have framings with a place across, towards the viewer. -/
theorem slant_laneFraming_rowTable {c : Fin n → ℂ} (hc : Model.IsCentres c)
    (x : Fin (4 * (n + 1))) :
    (slant (laneFraming c (rowTable n x))).re ≠ 0 ∧ (laneFraming c (rowTable n x)).im < 0 :=
  hc.slant_chord (rowTable_chord x)

/-- A triangle of a table is one of the first table or one made by a flip. -/
theorem after_eq_or_upper {V : Type*} {N : ℕ} : ∀ (l : List (Flip V N)) (T : Fin N → Ordered V)
    (i : Fin N), after T l i = T i ∨ ∃ f ∈ l, ∃ b, after T l i = f.upper b := by
  intro l
  induction l with
  | nil => simp
  | cons f l ih =>
    intro T i
    rw [after_cons]
    rcases ih (f.apply T) i with h | ⟨g, hg, b, h⟩
    · rw [h, Flip.apply]
      simp only [update_apply]
      split_ifs with h₁ h₂
      · exact Or.inr ⟨f, List.mem_cons_self, true, rfl⟩
      · exact Or.inr ⟨f, List.mem_cons_self, false, rfl⟩
      · exact Or.inl rfl
    · exact Or.inr ⟨g, List.mem_cons_of_mem f hg, b, h⟩

/-- **The strands at rest.** -/
theorem slant_laneFraming_rest (j : ℕ) (x : Fin (4 * (n + 1))) :
    (slant (laneFraming (slots n)
      (after (rowTable n) ((staticFlips n).take j) x))).re ≠ 0 := by
  rcases after_eq_or_upper ((staticFlips n).take j) (rowTable n) x with h | ⟨f, hf, b, h⟩
  · rw [h]
    exact (slant_laneFraming_rowTable isCentres_slots x).1
  · rw [h]
    obtain ⟨s, back, rfl⟩ := Cell.exists_restFlip (List.mem_of_mem_take hf)
    set i := upperFace (Cell.restFlip s back).order b
    have hchord := right_ne_zero_of_mul (Cell.chord_rest_pos s i).ne'
    have e : DualModel.firstVertex i = i.succAbove 0 ∧ DualModel.lastVertex i = i.succAbove 2 :=
      (by decide : ∀ i : Fin 4, DualModel.firstVertex i = i.succAbove 0 ∧
        DualModel.lastVertex i = i.succAbove 2) i
    rw [Cell.acrossForm, Cell.dot3_vertexForm_chord, e.1, e.2,
      ← Cell.position_restFlip s back] at hchord
    rw [Cell.slant_laneFraming_re, slant_re, slant_re]
    simpa only [Flip.upper, comp_apply] using hchord

/-- The kinds of chord of the window of a crossing, and when there are those to the far slit. -/
theorem windowTable_chord : ∀ (b : Bool) (k j : Fin 10),
    ((windowTable b k j).1 0 = .bot ∧
        (windowTable b k j).1 2 ≠ .bot ∧ (windowTable b k j).1 2 ≠ .top) ∨
      ((windowTable b k j).1 2 = .top ∧
        (windowTable b k j).1 0 ≠ .bot ∧ (windowTable b k j).1 0 ≠ .top) ∨
      ((windowTable b k j).1 0, (windowTable b k j).1 2) ∈
        [((.a : Local), (.b : Local)), (.c, .e), (.a, .p), (.c, .p), (.q, .e), (.q, .b)] ∨
      (4 < (windowStep b k).val ∧ ((windowTable b k j).1 0, (windowTable b k j).1 2) =
        bif b then ((.c : Local), (.b : Local)) else (.a, .e)) := by
  decide +kernel

/-- **The strands during a letter.** -/
theorem slant_laneFraming_letter (a : Fin (n - 1) × Bool) (k : Fin 10) {t : ℝ}
    (ht : t ∈ Icc (turnTime a.2 k) (turnTime a.2 (k + 1))) (x : Fin (4 * (n + 1))) :
    (slant (laneFraming (letterPath a t)
      (after (rowTable n) ((letterFlips a).take k) x))).re ≠ 0 := by
  obtain ⟨i, b⟩ := a
  have hζ := norm_direction (share b t)
  have hallow := allowed_share b k ht
  rw [letterPath_eq]
  set ζ' := bif b then -direction (share b t) else direction (share b t) with hζ'
  have hc : Model.IsCentres (crossingCentres i ζ') :=
    isCentres_crossingCentres i (by cases b <;> simp [hζ', hζ])
  obtain ⟨hin, hout⟩ := after_take_letterFlips (i, b) k.val
  by_cases hx : ∃ j, place i j = x
  · obtain ⟨j, rfl⟩ := hx
    rw [hin j]
    have he := embed_injective (n := n) i
    rcases windowTable_chord b k j with ⟨e, h₁, h₂⟩ | ⟨e, h₁, h₂⟩ | hw
    · exact (hc.slant_chord (t := renameTri (embed i) (windowTable b k j))
        (Or.inl ⟨congrArg (embed i) e, he.ne h₁, he.ne h₂⟩)).1
    · exact (hc.slant_chord (t := renameTri (embed i) (windowTable b k j))
        (Or.inr ⟨congrArg (embed i) e, he.ne h₁, he.ne h₂⟩)).1
    · rw [Cell.slant_laneFraming_re, slant_re, slant_re]
      simp only [renameTri, comp_apply, position_embed]
      have hl := (corners i).left_re
      have hli := abs_le.1 (corners i).left_im
      have hr := (corners i).right_re
      have hri := abs_le.1 (corners i).right_im
      have hx := abs_le.1 ((Complex.abs_re_le_norm (direction (share b t))).trans_eq hζ)
      have hy := abs_le.1 ((Complex.abs_im_le_norm (direction (share b t))).trans_eq hζ)
      rcases hw with hw | ⟨hk, hw⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
        rcases hw with ⟨e₀, e₂⟩ | ⟨e₀, e₂⟩ | ⟨e₀, e₂⟩ | ⟨e₀, e₂⟩ | ⟨e₀, e₂⟩ | ⟨e₀, e₂⟩ <;>
          rw [e₀, e₂] <;> intro h0 <;> cases b <;>
          simp [hζ', Corners.place, slitDir] at h0 <;> linarith
      · obtain ⟨-, -, hL⟩ := hallow
        obtain ⟨hre, -⟩ := hL hk
        intro h0
        cases b <;> simp only [cond_true, cond_false, Prod.mk.injEq] at hw <;>
          rw [hw.1, hw.2] at h0 <;> simp [hζ', Corners.place, slitDir] at h0 <;> linarith
  · rw [not_exists] at hx
    rw [hout x hx]
    exact (slant_laneFraming_rowTable hc x).1

/-- Renamed centres and triangles have the same chord. -/
theorem laneFraming_rename (c : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (t : Ordered (Vertex n)) :
    laneFraming c (renameTri (rename σ) t) = laneFraming (c ∘ σ) t := by
  simp only [laneFraming, renameTri, comp_apply, Model.position_rename]

/-- **A depth of a word is in a letter**, at the table of its stage there. -/
theorem exists_letter_wordDepth : ∀ (W : List (Fin (n - 1) × Bool)) {m : ℕ},
    m ≤ (wordFlips W).length → ∀ {t : ℝ}, t ∈ Icc (wordDepth W m) (wordDepth W (m + 1)) →
      W = [] ∨ ∃ (u : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool)
        (v : List (Fin (n - 1) × Bool)) (k : Fin 10),
        W = u ++ a :: v ∧ m = 9 * u.length + k ∧ t ∈ Icc (u.length : ℝ) (u.length + 1) ∧
          t - u.length ∈ Icc (turnTime a.2 k) (turnTime a.2 (k + 1)) := by
  intro W
  induction W with
  | nil => exact fun _ _ _ => Or.inl rfl
  | cons a w ih =>
    intro m hm t ht
    refine Or.inr ?_
    rw [length_wordFlips, List.length_cons] at hm
    have h₀ : 0 ≤ t := by
      refine le_trans ?_ ht.1
      rw [← wordDepth_zero (a :: w)]
      exact monotone_nat_of_le_succ (wordDepth_le_succ (a :: w)) (Nat.zero_le m)
    by_cases h : m ≤ 9 ∧ t ≤ 1
    · refine ⟨[], a, w, ⟨m, by omega⟩, rfl, by simp, by simp [h₀, h.2], ?_⟩
      rw [List.length_nil, Nat.cast_zero, sub_zero]
      refine ⟨by simpa [wordDepth, h.1] using ht.1, ?_⟩
      rcases h.1.lt_or_eq with h' | h'
      · simpa [wordDepth, Nat.succ_le_iff.2 h'] using ht.2
      · cases hb : a.2 <;> simpa [turnTime, hb, h'] using h.2
    · have h9 : 9 ≤ m ∧ 1 ≤ t := by
        by_cases h' : m + 1 ≤ 9
        · have := ht.2.trans_eq (if_pos h')
          exact absurd ⟨by omega, this.trans (turnTime_le_one _ _)⟩ h
        · refine ⟨by omega, ?_⟩
          by_cases h'' : m ≤ 9
          · exact (not_le.1 fun ht' => h ⟨h'', ht'⟩).le
          · have h₁ := monotone_nat_of_le_succ (wordDepth_le_succ w) (Nat.zero_le (m - 9))
            rw [wordDepth_zero] at h₁
            have := ht.1
            simp only [wordDepth, if_neg h''] at this
            linarith
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h9.1
      have hp : t - 1 ∈ Icc (wordDepth w p) (wordDepth w (p + 1)) := by
        obtain ⟨ht₀, ht₁⟩ := ht
        simp only [wordDepth, if_neg (show ¬ 9 + p + 1 ≤ 9 by omega),
          show 9 + p + 1 - 9 = p + 1 by omega] at ht₁
        refine ⟨?_, by linarith⟩
        rcases Nat.eq_zero_or_pos p with rfl | hp0
        · rw [wordDepth_zero]
          linarith [h9.2]
        · simp only [wordDepth, if_neg (show ¬ 9 + p ≤ 9 by omega),
            Nat.add_sub_cancel_left] at ht₀
          linarith
      rcases ih (by rw [length_wordFlips]; omega) hp with rfl | ⟨u, c, v, k, rfl, rfl, hu, hk⟩
      · obtain rfl : p = 0 := by simpa using hm
        have : t ≤ 1 := by simpa [wordDepth] using hp.2
        exact absurd ⟨le_rfl, this⟩ h
      · refine ⟨a :: u, c, v, k, rfl, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          ring
        · simp only [List.length_cons, mem_Icc] at hu ⊢
          push_cast
          constructor <;> linarith [hu.1, hu.2]
        · simpa only [List.length_cons, Nat.cast_succ,
            show t - ((u.length : ℝ) + 1) = t - 1 - u.length by ring] using hk

variable (w : List (Fin (n - 1) × Bool))

/-- **The framings of the strands of the open book of a word** have a place across. -/
theorem slant_laneFraming_book {k : ℕ} (hk : k ≤ (bookFlips w).length) {t : ℝ}
    (ht : InSpan (bookFlips w).length k t) (x : Fin (4 * (n + 1))) :
    (slant (laneFraming ((centres (bookWord w) ∘ (bookSchedule w).time) t)
      (after (rowTable n) ((bookFlips w).take k) x))).re ≠ 0 := by
  obtain ⟨hs₀, hs₁⟩ := staircase_mem hk ((bookSchedule w).depth_le hk) ht
  set τ := (bookSchedule w).time t
  change wordDepth (bookWord w) _ ≤ τ at hs₀
  change τ ≤ wordDepth (bookWord w) _ at hs₁
  show (slant (laneFraming (centres (bookWord w) τ) _)).re ≠ 0
  have hslots : centres (bookWord w) 0 = slots n := funext fun i => Braid.strand_zero _ i
  set L := (staticFlips n).length
  rcases lt_or_ge k L with h | h
  · rw [Nat.sub_eq_zero_of_le h.le, wordDepth_zero] at hs₀
    rw [Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt h), wordDepth_zero] at hs₁
    rw [le_antisymm hs₁ hs₀, hslots, bookFlips, List.take_append_of_le_length h.le]
    exact slant_laneFraming_rest k x
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left] at hs₀
    rw [show L + m + 1 - L = m + 1 by omega] at hs₁
    rw [after_take_bookFlips]
    rw [bookFlips, List.length_append] at hk
    have hm : m ≤ (wordFlips (bookWord w)).length := by omega
    rcases exists_letter_wordDepth (bookWord w) hm ⟨hs₀, hs₁⟩ with
      hnil | ⟨u, a, v, j, hW, rfl, hu, hj⟩
    · rw [hnil, show m = 0 by simpa [hnil, wordFlips] using hm, List.take_zero, after_nil]
      exact (slant_laneFraming_rowTable (Model.isCentres_strand [] τ) x).1
    · rw [hW, after_take_wordFlips u a v (Nat.le_of_lt_succ j.isLt), centres_wordStage u a v hu,
        laneFraming_rename, comp_assoc,
        show (Braid.strandPerm u : Fin n → Fin n) ∘ (Braid.strandPerm u).symm = id from
          funext (Equiv.apply_symm_apply _), comp_id]
      exact slant_laneFraming_letter a j hj _

end Stages

end DefectTQFT.SurgeryHQFT.OpenBook

end
