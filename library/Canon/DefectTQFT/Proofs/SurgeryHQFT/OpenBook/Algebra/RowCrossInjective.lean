/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.WordPage
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Word

/-!
# A crossing determines the row before it

The degrees of a row multiply along its triangles, so the edges that a crossing replaces are
determined by those it makes.  Hence along excursions, letters each followed by its inverse, the
first row returns after every excursion.

## Main results

* `DefectTQFT.BookPage.IsWindow.eq_of_cross_eq`: the window before a crossing is determined.
* `DefectTQFT.BookPage.IsRow.cross_injective`: so is the row.
* `DefectTQFT.BookPage.excursion_row`: the rows after the excursions are the first one.
-/

noncomputable section

universe w'

namespace DefectTQFT.BookPage

variable {G : Type w'} [Group G] {ι : Type} {d : ι → G} {r : Rim G}

/-- **The window before a crossing is determined** by the two slots after it, given the path
before it and the edge from the bottom behind it. -/
theorem IsWindow.eq_of_cross_eq {u ut g g' q qt qt' : G} {a b a' b' : Block G ι}
    (h : IsWindow d u ut a b g q qt) (h' : IsWindow d u ut a' b' g' q qt')
    (hl : crossLeft d a b = crossLeft d a' b') (hr : crossRight d a b = crossRight d a' b') :
    a = a' ∧ b = b' ∧ g = g' := by
  obtain ⟨ag, al, atp, abt, alab⟩ := a
  obtain ⟨bg, bl, btp, bbt, blab⟩ := b
  obtain ⟨ag', al', atp', abt', alab'⟩ := a'
  obtain ⟨bg', bl', btp', bbt', blab'⟩ := b'
  obtain ⟨-, htop, -, -, hmid, -, hleg, -⟩ := h
  obtain ⟨-, htop', -, -, hmid', -, hleg', -⟩ := h'
  simp only [crossLeft, crossRight, crossLeg, Block.mk.injEq] at hl hr
  obtain ⟨hgap, hlleg, rfl, rfl, rfl⟩ := hl
  obtain ⟨-, rfl, -, hbg, rfl⟩ := hr
  obtain rfl : bg = bg' := inv_inj.1 (mul_right_cancel hbg)
  obtain rfl : bl = bl' := mul_left_cancel hlleg
  obtain rfl : ag = ag' := mul_left_cancel hgap
  obtain rfl : atp = atp' := htop.trans htop'.symm
  obtain rfl : abt = abt' := mul_left_cancel (hmid.symm.trans hmid')
  exact ⟨rfl, rfl, mul_left_cancel (hleg.symm.trans hleg')⟩

/-- The rest of a row before a crossing is determined by the rest after it. -/
theorem IsRowFrom.eq_of_crossBlocks_eq : ∀ {i : ℕ} {u ut : G} {l l' : List (Block G ι)}
    {last last' : G}, IsRowFrom d r last u ut l → IsRowFrom d r last' u ut l' →
      BookPage.crossBlocks d i l last r.bg = BookPage.crossBlocks d i l' last' r.bg →
        l = l' ∧ last = last'
  | 0, u, ut, l, l', last, last', h, h', e => by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨s, l⟩⟩⟩ <;>
      rcases l' with _ | ⟨a', _ | ⟨b', _ | ⟨s', l'⟩⟩⟩ <;>
      simp only [BookPage.crossBlocks, Prod.mk.injEq, List.cons.injEq, reduceCtorEq, false_and,
        and_false, true_and, and_true] at e
    · exact ⟨rfl, e⟩
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨rfl, rfl⟩
    · obtain ⟨⟨hl, hr⟩, -⟩ := e
      obtain ⟨rfl, rfl, hg⟩ := h.isWindow.eq_of_cross_eq h'.isWindow hl hr
      exact ⟨rfl, hg⟩
    · obtain ⟨sg, sl, stp, sbt, slab⟩ := s
      obtain ⟨sg', sl', stp', sbt', slab'⟩ := s'
      simp only [Block.mk.injEq] at e
      obtain ⟨⟨hl, hr, ⟨-, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := e
      obtain ⟨rfl, rfl, hg⟩ := h.isWindow.eq_of_cross_eq h'.isWindow hl hr
      obtain rfl : sg = sg' := hg
      exact ⟨rfl, rfl⟩
  | i + 1, _, _, [], [], _, _, _, _, e => ⟨rfl, congrArg Prod.snd e⟩
  | i + 1, _, _, [], _ :: _, _, _, _, _, e => nomatch congrArg Prod.fst e
  | i + 1, _, _, _ :: _, [], _, _, _, _, e => nomatch congrArg Prod.fst e
  | i + 1, _, _, s :: l, s' :: l', last, last', h, h', e => by
    simp only [BookPage.crossBlocks, Prod.mk.injEq, List.cons.injEq] at e
    obtain ⟨⟨rfl, e₁⟩, e₂⟩ := e
    obtain ⟨rfl, rfl⟩ := IsRowFrom.eq_of_crossBlocks_eq h.2.2.2 h'.2.2.2 (Prod.ext e₁ e₂)
    exact ⟨rfl, rfl⟩

/-- **A crossing determines the row before it.** -/
theorem IsRow.cross_injective {i : ℕ} {R R' : Row G ι} (h : IsRow d r R) (h' : IsRow d r R')
    (e : Row.cross d r i R = Row.cross d r i R') : R = R' := by
  obtain ⟨l, last⟩ := R
  obtain ⟨l', last'⟩ := R'
  obtain ⟨rfl, rfl⟩ := h.2.eq_of_crossBlocks_eq h'.2
    (Prod.ext (congrArg Row.blocks e) (congrArg Row.last e))
  rfl

/-- A letter and its inverse return to the row before them. -/
theorem IsCrossing.return_eq : ∀ {a : ℕ × Bool} {R R' R'' : Row G ι}, IsRow d r R →
    IsRow d r R'' → IsCrossing d r a R R' → IsCrossing d r (a.1, !a.2) R' R'' → R'' = R
  | (_, false), _, _, _, h, h'', e, e' => h''.cross_injective h (e'.symm.trans e)
  | (_, true), _, _, _, _, _, e, e' => e'.trans e.symm

open SurgeryHQFT.OpenBook.Stages (excursion) in
/-- **The rows after the excursions are the first one.** -/
theorem excursion_row {n : ℕ} : ∀ (l : List (Fin (n - 1) × Bool)) (R : ℕ → Row G ι),
    (∀ j, IsRow d r (R j)) →
    (∀ j (hj : j < ((excursion l).map letterCode).length),
      IsCrossing d r ((excursion l).map letterCode)[j] (R j) (R (j + 1))) →
    ∀ {j : ℕ}, 2 * j ≤ ((excursion l).map letterCode).length → R (2 * j) = R 0
  | _, _, _, _, 0, _ => rfl
  | [], _, _, _, j + 1, hj => absurd hj (by simp [excursion])
  | a :: l, R, h, hc, j + 1, hj => by
    have h₀ : R 2 = R 0 := IsCrossing.return_eq (a := letterCode a) (h 0) (h 2)
      (hc 0 (Nat.succ_pos _)) (hc 1 (Nat.succ_lt_succ (Nat.succ_pos _)))
    refine Eq.trans ?_ h₀
    exact excursion_row l (fun j => R (j + 2)) (fun _ => h _)
      (fun j hj => hc (j + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ hj)))
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj))

open SurgeryHQFT.OpenBook.Stages (excursion) in
/-- **All excursions return to the first row.** -/
theorem excursion_row_length {n : ℕ} (l : List (Fin (n - 1) × Bool)) (R : ℕ → Row G ι)
    (h : ∀ j, IsRow d r (R j))
    (hc : ∀ j (hj : j < ((excursion l).map letterCode).length),
      IsCrossing d r ((excursion l).map letterCode)[j] (R j) (R (j + 1))) :
    R ((excursion l).map letterCode).length = R 0 := by
  have e : ((excursion l).map letterCode).length = 2 * l.length := by
    simp [excursion, List.length_flatMap, mul_comm]
  rw [e]
  exact excursion_row l R h hc e.symm.le

end DefectTQFT.BookPage

end
