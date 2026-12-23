/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookWindows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.TransferPage
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StageCover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Book

/-!
# The stages of a letter in a book

After some flips of a letter the triangles and slots of a book are the strands of the page of the
letter, renamed by the letters before it, at the time of the letter that the schedule gives.  So
the orders across of a letter hold for the stages of the book, at the ends of its flips with the
rows at the ends of their legs, and from a letter to the next one row stays in order.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.letterStrand`: the strands as the letter names them.

## Main results

* `stagePlace_letter`: the stages of a letter.
* `time_stretch`, `time_window`: the times of the letter.
* `pairwise_pageRow_outer`: the rows at the ends of the flips.
* `pairwise_between_letters`: the row from a letter to the next.
-/

open Set
open DefectTQFT.SurgeryHQFT.OpenBook.Model (centres)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (stagePlace)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {n : ℕ}

/-- **The strands as a letter names them**: triangles by their numbers in it and slits by their
slots in it, after the letters `u`. -/
abbrev letterStrand (u : List (Fin (n - 1) × Bool)) : PageStrand n ≃ PageStrand n :=
  Equiv.sumCongr (wordIndex u) (Braid.strandPerm u)

/-- The numbers after one more letter. -/
theorem wordIndex_concat : ∀ (u : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool),
    wordIndex (u ++ [a]) = closeIndex a * wordIndex u
  | [], a => (one_mul _).trans (mul_one _).symm
  | c :: u, a => by
    rw [List.cons_append, wordIndex, wordIndex_concat u a, wordIndex, mul_assoc]

/-- The names of the next letter. -/
theorem letterStrand_concat (u : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool)
    (y : PageStrand n) :
    letterStrand (u ++ [a]) y =
      Sum.map (closeIndex a) (Braid.BraidGroup.adjSwap n a.1) (letterStrand u y) := by
  rcases y with x | m
  · exact congrArg Sum.inl (Equiv.congr_fun (wordIndex_concat u a) x)
  · refine congrArg Sum.inr ?_
    show Braid.strandPerm (u ++ [a]) m = _
    rw [Braid.strandPerm_append, Braid.strandPerm_cons, Braid.strandPerm_nil, one_mul]
    rfl

variable {w u v : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool}

/-- The flips of a letter are in the book. -/
theorem letterFlip_le (hW : bookWord w = u ++ a :: v) (m : Fin 10) :
    (staticFlips n).length + (9 * u.length + m.1) ≤ (bookFlips w).length := by
  rw [bookFlips, List.length_append, length_wordFlips, hW, List.length_append, List.length_cons]
  omega

/-- The depth of a flip of a letter. -/
theorem depth_letter (hW : bookWord w = u ++ a :: v) {j : ℕ} (h₀ : 0 < j) (h₉ : j ≤ 9) :
    (bookSchedule w).depth ((staticFlips n).length + (9 * u.length + j)) =
      u.length + turnTime a.2 j := by
  show wordDepth (bookWord w)
    ((staticFlips n).length + (9 * u.length + j) - (staticFlips n).length) = _
  rw [Nat.add_sub_cancel_left, hW, wordDepth_append_cons u a v h₀ h₉]

/-- **The stages of a letter are its pages.** -/
theorem stagePlace_letter (hW : bookWord w = u ++ a :: v) (m : Fin 10) {t : ℝ}
    (ht : (bookSchedule w).time t ∈ Icc (u.length : ℝ) (u.length + 1)) (y : PageStrand n) :
    stagePlace (bookSchedule w) ((staticFlips n).length + (9 * u.length + m.1)) y t =
      pagePath a m ((bookSchedule w).time t - u.length) (letterStrand u y) := by
  have hc : (centres (bookWord w) ∘ (bookSchedule w).time) t =
      letterPath a ((bookSchedule w).time t - u.length) ∘ Braid.strandPerm u := by
    exact (congrFun (congrArg centres hW) _).trans (centres_wordStage u a v ht)
  rcases y with x | i
  · show Cell.centroid (centres (bookWord w) _) (after (rowTable n) ((bookFlips w).take _) x) = _
    rw [after_take_bookFlips]
    generalize (bookSchedule w).time t = τ at ht ⊢
    rw [hW]
    exact centroid_wordStage u a v (Fin.is_le m) ht x
  · exact congrFun hc i

/-- **Between two flips of a letter** the time of the letter is between theirs. -/
theorem time_stretch (hW : bookWord w = u ++ a :: v) {m : Fin 10} (h₀ : 0 < m.1) (h₉ : m.1 < 9)
    {t : ℝ} (ht : |((bookFlips w).length : ℝ) * t -
      ((staticFlips n).length + (9 * u.length + m.1) : ℕ)| ≤ 9 / 20) :
    (bookSchedule w).time t - u.length ∈ Icc (turnTime a.2 m) (turnTime a.2 (m + 1)) := by
  have hle := letterFlip_le hW m
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  have hspan : InSpan (bookFlips w).length ((staticFlips n).length + (9 * u.length + m.1)) t :=
    ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
  have h := staircase_mem (s := (bookSchedule w).depth) hle ((bookSchedule w).depth_le hle) hspan
  rw [depth_letter hW h₀ h₉.le, add_assoc, add_assoc,
    depth_letter hW (j := m.1 + 1) (Nat.succ_pos _) h₉] at h
  exact ⟨le_sub_iff_add_le'.2 h.1, sub_le_iff_le_add'.2 h.2⟩

/-- **Next to the middle of a flip of a letter** the time of the letter is that of the flip. -/
theorem time_window (hW : bookWord w = u ++ a :: v) (k : Fin 9) {t : ℝ}
    (ht : |((bookFlips w).length : ℝ) * t -
      (((staticFlips n).length + (9 * u.length + k.1) : ℕ) + 1 / 2)| ≤ 1 / 10) :
    (bookSchedule w).time t - u.length = turnTime a.2 (k.1 + 1) := by
  have hlt : (staticFlips n).length + (9 * u.length + k.1) < (bookFlips w).length := by
    have := letterFlip_le hW k.succ
    simp only [Fin.val_succ] at this
    omega
  rw [Schedule.time, staircase_of_window hlt ht, add_assoc, add_assoc,
    depth_letter hW (Nat.succ_pos _) k.isLt, add_sub_cancel_left]

/-- The time of a flip is between those of either step next to it. -/
theorem turnTime_flipStage (b : Bool) (k : Fin 9) (s : Bool) :
    turnTime b (k.1 + 1) ∈
      Icc (turnTime b (flipStage k s)) (turnTime b ((flipStage k s).1 + 1)) := by
  cases s
  · exact ⟨turnTime_le_succ b _, le_rfl⟩
  · exact ⟨le_rfl, turnTime_le_succ b _⟩

/-- **At a flip of a letter a page is in the order of the row at the ends of its legs.** -/
theorem pairwise_pageRow_outer (a : Fin (n - 1) × Bool) (k : Fin 9) (s : Bool) :
    (pageRow a (flipStage k s) (outerRow a.2 k s)).Pairwise fun x x' =>
      (Coordinates.slant (pagePath a (flipStage k s) (turnTime a.2 (k + 1)) x)).re <
        (Coordinates.slant (pagePath a (flipStage k s) (turnTime a.2 (k + 1)) x')).re := by
  have ht := turnTime_flipStage a.2 k s
  obtain ⟨-, hd, -⟩ := diagonal_turnTime a.2 k
  have hd' : (bif isBack a.2 k == a.2 then (direction (share a.2 (turnTime a.2 (k + 1)))).re
      else -(direction (share a.2 (turnTime a.2 (k + 1)))).re) ≥ 7 / 10 := by
    revert hd
    generalize isBack a.2 k = p
    rw [share]
    generalize turnTime a.2 (k + 1) = τ
    cases a.2 <;> cases p <;> simp
  have e : outerRow a.2 k s =
      if windowStep a.2 (flipStage k s) = 4 ∧ isBack a.2 k = a.2 then
        Autonomous.braidList turnWord (pictureRow 4)
      else pictureRow (windowStep a.2 (flipStage k s)) := rfl
  rw [e]
  split_ifs with h
  · rw [beq_iff_eq.2 h.2] at hd'
    exact pairwise_pageRow_turned a _ ht h.1 hd'
  · refine pairwise_pageRow a _ ht fun h4 => ?_
    rw [beq_eq_false_iff_ne.2 fun e' => h ⟨h4, e'⟩, cond_false] at hd'
    linarith

/-- **From a letter to the next the row stays in order.** -/
theorem pairwise_between_letters (hW : bookWord w = u ++ a :: v) {t : ℝ}
    (ht : |((bookFlips w).length : ℝ) * t -
      ((staticFlips n).length + (9 * u.length + 9) : ℕ)| ≤ 9 / 20) :
    (pageRow a 9 (pictureRow (windowStep a.2 9))).Pairwise fun x x' =>
      (Coordinates.slant (stagePlace (bookSchedule w)
          ((staticFlips n).length + (9 * u.length + 9)) ((letterStrand u).symm x) t)).re <
        (Coordinates.slant (stagePlace (bookSchedule w)
          ((staticFlips n).length + (9 * u.length + 9)) ((letterStrand u).symm x') t)).re := by
  set K := (staticFlips n).length + (9 * u.length + 9) with hK
  have hle : K ≤ (bookFlips w).length := letterFlip_le hW 9
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  have hspan : InSpan (bookFlips w).length K t := ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
  obtain ⟨hlo, hhi⟩ : (bookSchedule w).time t ∈
      Icc ((bookSchedule w).depth K) ((bookSchedule w).depth (K + 1)) :=
    staircase_mem hle ((bookSchedule w).depth_le hle) hspan
  rw [hK, depth_letter hW (by norm_num) le_rfl] at hlo
  have hstep : ∀ b, windowStep b 0 ≠ 4 ∧ windowStep b 9 ≠ 4 := by decide
  have hq : 0 ≤ turnTime a.2 9 := turnTime_nonneg _ _
  by_cases hτ : (bookSchedule w).time t ≤ u.length + 1
  · have hmem : (bookSchedule w).time t ∈ Icc (u.length : ℝ) (u.length + 1) := ⟨by linarith, hτ⟩
    have h := pairwise_pageRow a 9 (t := (bookSchedule w).time t - u.length)
      ⟨le_sub_iff_add_le'.2 hlo, (sub_le_iff_le_add'.2 hτ).trans_eq (by
        show (1 : ℝ) = turnTime a.2 10
        cases a.2 <;> simp [turnTime])⟩ fun h4 => absurd h4 (hstep _).2
    have e : ∀ y, stagePlace (bookSchedule w) K ((letterStrand u).symm y) t =
        pagePath a 9 ((bookSchedule w).time t - u.length) y := fun y =>
      (stagePlace_letter hW 9 hmem ((letterStrand u).symm y)).trans
        (by rw [Equiv.apply_symm_apply])
    exact h.imp fun {x x'} hxx => by rwa [e, e]
  cases v with
  | nil =>
    refine absurd (hhi.trans ?_) hτ
    have hlen : (bookFlips w).length = K := by
      rw [hK, bookFlips, List.length_append, length_wordFlips, hW, List.length_append,
        List.length_singleton]
      omega
    rw [← hlen, (bookSchedule w).depth_last, hW, List.length_append, List.length_singleton]
    push_cast
    rfl
  | cons a' v' =>
    have hW' : bookWord w = (u ++ [a]) ++ a' :: v' := by simp [hW]
    have hK' : K = (staticFlips n).length + (9 * (u ++ [a]).length + (0 : Fin 10).1) := by
      simp [hK]
      omega
    have hlen' : ((u ++ [a]).length : ℝ) = u.length + 1 := by simp
    rw [hK', add_assoc, add_assoc, depth_letter hW' (j := (0 : Fin 10).1 + 1) (Nat.succ_pos _)
      (by norm_num), hlen'] at hhi
    have ht' : turnTime a'.2 ((0 : Fin 10).1 + 1) ≤ 1 := turnTime_le_one _ _
    have hmem : (bookSchedule w).time t ∈
        Icc ((u ++ [a]).length : ℝ) ((u ++ [a]).length + 1) := by
      rw [hlen']
      exact ⟨(not_le.1 hτ).le, by linarith⟩
    have h := pairwise_pageRow a' 0 (t := (bookSchedule w).time t - (u ++ [a]).length)
      ⟨by
        show turnTime a'.2 0 ≤ _
        simpa [turnTime] using hmem.1, by linarith⟩ fun h4 => absurd h4 (hstep _).1
    rw [← pageRow_join a a', List.pairwise_map] at h
    have e : ∀ y, stagePlace (bookSchedule w) K ((letterStrand u).symm y) t =
        pagePath a' 0 ((bookSchedule w).time t - (u ++ [a]).length)
          (Sum.map (closeIndex a) (Braid.BraidGroup.adjSwap n a.1) y) := fun y => by
      rw [hK', stagePlace_letter hW' 0 hmem, letterStrand_concat, Equiv.apply_symm_apply]
    exact h.imp fun {x x'} hxx => by rwa [e, e]

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
