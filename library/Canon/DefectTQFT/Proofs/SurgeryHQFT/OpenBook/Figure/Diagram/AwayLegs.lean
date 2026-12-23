/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookWindows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Joins

/-!
# The legs that may turn away

In a window of a letter two legs of the table may start away from the viewer, one in each of the
first two flips of a crossing.  They are upper faces when the letter runs forwards and lower
faces when it runs backwards, and each is joined within its letter, by the triangle that also
takes part in the middle flip.  So of two joined faces at most one is such a leg.

## Main definitions

* `Cell.IsAwayLeg`: these legs of the open book of a word.

## Main results

* `Cell.not_isAwayLeg_of_partner`: of two joined faces at most one is such a leg.
-/

open Set Function
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Flip staticFlips wordFlips letterFlips bookFlips
  bookWord windowFlip)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **The legs that may start away from the viewer**: the first leg of the first flip of the table
and the last of the second, in the window of a letter. -/
def IsAwayLeg (w : List (Fin (n - 1) × Bool)) (a : Fin (bookFlips w).length × Fin 4) : Prop :=
  ∃ (u : List (Fin (n - 1) × Bool)) (x : Fin (n - 1) × Bool) (v : List (Fin (n - 1) × Bool))
    (i : Fin 9), bookWord w = u ++ x :: v ∧
      a.1.1 = (staticFlips n).length + (9 * u.length + i.1) ∧
      ((letterPlace x.2 i, a.2) = (0, 0) ∨ (letterPlace x.2 i, a.2) = (1, 3))

/-- In a crossing such a leg is an upper face before the middle flip or, run backwards, a lower
face after it, at a triangle of the middle flip. -/
private theorem away_facts : ∀ (b : Bool) (i : Fin 9) (j : Fin 4),
    ((letterPlace b i, j) = (0, 0) ∨ (letterPlace b i, j) = (1, 3)) →
      ∃ c, j = (bif b then lowerFace (windowFlip b i).order c
          else upperFace (windowFlip b i).order c) ∧
        (bif b then decide (4 < i.1) else decide (i.1 < 4)) = true ∧
        ∃ c', (windowFlip b 4).pair c' = (windowFlip b i).pair c := by
  decide +kernel

/-- A window is in one letter. -/
theorem letterWindow_unique {u u' v v' : List (Fin (n - 1) × Bool)} {x x' : Fin (n - 1) × Bool}
    {i i' : Fin 9} (h : bookWord w = u ++ x :: v) (h' : bookWord w = u' ++ x' :: v')
    (e : 9 * u.length + i.1 = 9 * u'.length + i'.1) : u = u' ∧ x = x' ∧ i = i' := by
  have hl : u.length = u'.length := by omega
  obtain ⟨hu, hx⟩ := List.append_inj (h.symm.trans h') hl
  exact ⟨hu, (List.cons.inj hx).1, Fin.ext (by omega)⟩

/-- The flip at a place of a letter is that of the crossing, renamed. -/
theorem bookFlips_letter {u v : List (Fin (n - 1) × Bool)} {x : Fin (n - 1) × Bool} {i : Fin 9}
    (h : bookWord w = u ++ x :: v) (k : Fin (bookFlips w).length)
    (hk : k.1 = (staticFlips n).length + (9 * u.length + i.1)) :
    (bookFlips w)[k.1].order = (windowFlip x.2 i).order ∧
      ∀ c, (bookFlips w)[k.1].pair c =
        (Stages.wordIndex u).symm (Stages.place x.1 ((windowFlip x.2 i).pair c)) := by
  rw [(letterWindow_eq h hk).1]
  simp [letterFlips, Flip.map, windowFlip]

/-- **Of two joined faces at most one may start away.** -/
theorem not_isAwayLeg_of_partner {a a' : Fin (bookFlips w).length × Fin 4}
    (hp : partner (bookFlips w) a = some a') (ha : IsAwayLeg w a) : ¬IsAwayLeg w a' := by
  obtain ⟨u, x, v, i, hW, hk, haway⟩ := ha
  obtain ⟨c, hface, hside, c', hc'⟩ := away_facts x.2 i a.2 haway
  have hj : IsJoined (bookFlips w) a a' := by
    unfold partner at hp
    split_ifs at hp with h
    exact Option.some.inj hp ▸ h.choose_spec
  have hmid : (staticFlips n).length + (9 * u.length + 4) < (bookFlips w).length := by
    simp only [bookFlips, List.length_append, Stages.length_wordFlips, hW, List.length_cons]
    omega
  obtain ⟨hord, hpair⟩ := bookFlips_letter hW a.1 hk
  obtain ⟨-, hpair₄⟩ := bookFlips_letter hW (i := 4) ⟨_, hmid⟩ rfl
  have hsame : (bookFlips w)[(staticFlips n).length + (9 * u.length + 4)].pair c' =
      (bookFlips w)[a.1.1].pair c := by
    rw [hpair₄, hpair, hc']
  rintro ⟨u', x', v', i', hW', hk', haway'⟩
  obtain ⟨d, hface', -, -⟩ := away_facts x'.2 i' a'.2 haway'
  obtain ⟨hord', -⟩ := bookFlips_letter hW' a'.1 hk'
  have key : (bif x.2 then (staticFlips n).length + (9 * u.length + 4) ≤ a'.1.1 ∧ a'.1.1 < a.1.1
      else a.1.1 < a'.1.1 ∧ a'.1.1 ≤ (staticFlips n).length + (9 * u.length + 4)) →
      x' = x := by
    intro hrange
    have e : u.length = u'.length := by
      cases hx : x.2 <;> simp only [hx, cond_true, cond_false] at hrange <;> omega
    exact (List.cons.inj (List.append_inj (hW'.symm.trans hW) e.symm).2).1
  obtain ⟨m, m', b, b', ⟨hlt, hm, hnone⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hj
  · replace hk : m.1 = (staticFlips n).length + (9 * u.length + i.1) := hk
    replace hk' : m'.1 = (staticFlips n).length + (9 * u'.length + i'.1) := hk'
    cases hx : x.2 <;> simp only [hx, cond_true, cond_false, decide_eq_true_eq] at hface hside
    · rw [hord, hx] at hface
      obtain rfl := upperFace_inj hface
      have hle : m'.1 ≤ (staticFlips n).length + (9 * u.length + 4) := by
        by_contra hgt
        refine hnone _ hmid c' (by omega) (by omega) ?_
        rw [hsame]
      obtain rfl := key (by simp only [hx, cond_false]; exact ⟨hlt, hle⟩)
      simp only [hx, cond_false] at hface'
      rw [hord', hx] at hface'
      exact lowerFace_ne_upperFace _ _ _ hface'
    · rw [hord, hx] at hface
      exact lowerFace_ne_upperFace _ _ _ hface.symm
  · replace hk : m'.1 = (staticFlips n).length + (9 * u.length + i.1) := hk
    replace hk' : m.1 = (staticFlips n).length + (9 * u'.length + i'.1) := hk'
    cases hx : x.2 <;> simp only [hx, cond_true, cond_false, decide_eq_true_eq] at hface hside
    · rw [hord, hx] at hface
      exact lowerFace_ne_upperFace _ _ _ hface
    · rw [hord, hx] at hface
      obtain rfl := lowerFace_injective _ hface
      have hge : (staticFlips n).length + (9 * u.length + 4) ≤ m.1 := by
        by_contra hgt
        refine hnone _ hmid c' (by omega) (by omega) ?_
        rw [hsame, hm]
      obtain rfl := key (by simp only [hx, cond_true]; exact ⟨hge, hlt⟩)
      simp only [hx, cond_true] at hface'
      rw [hord', hx] at hface'
      exact lowerFace_ne_upperFace _ _ _ hface'.symm

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
