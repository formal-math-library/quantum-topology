/-
Words of crossings as windows.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Windows

/-!
# Windows of crossings

The bimodule of a word of crossings is the window of the word, along the arcs that follow the
crossings.  So two words of crossings whose bimodules are equivalent along these arcs give an
invariant move.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.crossingPieces`, `BorderedKnot.crossingWordArcs`: the pieces and arcs of a word.

## Main results

* `BorderedKnot.isWindow_crossingWord`: the window of a word of crossings.
* `BorderedKnot.isInvariantMove_crossingWord`: equivalent words give an invariant move.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations Diagram

variable {m k : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}

/-- The pieces of a word of crossings given with the last one first, from the top down. -/
def crossingPieces : List (Bool × ℕ) → List Piece
  | [] => []
  | x :: st => crossingPieces st ++ [Piece.crossing x.1 x.2]

/-- The arcs of a word of crossings given with the last one first. -/
def crossingWordArcs : List (Bool × ℕ) → ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | [] => Sum.swap
  | x :: st => throughArcs (crossingArcs x.2) (crossingWordArcs st)

/-- The arcs of a word of crossings on points of either line go to the other one. -/
theorem crossingWordArcs_through (st : List (Bool × ℕ)) :
    (∀ t, ∃ s, crossingWordArcs st (Sum.inl t) = Sum.inr s) ∧
      ∀ s, ∃ t, crossingWordArcs st (Sum.inr s) = Sum.inl t := by
  induction st with
  | nil => exact ⟨fun t => ⟨t, rfl⟩, fun s => ⟨s, rfl⟩⟩
  | cons x st ih =>
    refine ⟨fun t => ?_, fun s => ⟨_, rfl⟩⟩
    obtain ⟨s, hs⟩ := ih.1 (Equiv.swap x.2 (x.2 + 1) t)
    exact ⟨s, hs⟩

/-- The arcs of a word of crossings run through. -/
theorem runsThrough_crossingWordArcs (st : List (Bool × ℕ)) :
    RunsThrough m m (crossingWordArcs st) :=
  ⟨fun t _ => (crossingWordArcs_through st).1 t, fun s _ => (crossingWordArcs_through st).2 s⟩

/-- The bimodule of a word of crossings that fit is the window of the word. -/
theorem isWindow_crossingWord (hm : 1 ≤ m) (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) :
    ∀ st : List (Bool × ℕ), (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) →
      IsWindow (crossingPieces st) f (crossingWord m k S st) (crossingWordArcs st)
  | [], _ => isWindow_nil hm hf
  | x :: st, hst =>
    (isWindow_crossingWord hm hf st fun y hy => hst y (List.mem_cons_of_mem _ hy)).crossing
      (runsThrough_crossingWordArcs st) hf x.1 (hst x (List.mem_cons_self ..)).1
      (hst x (List.mem_cons_self ..)).2

/-- Crossings that take a line to another one fit, and move the upward points. -/
theorem crossingPieces_line : ∀ (st : List (Bool × ℕ)) {l n : List Bool},
    lineAfter (crossingPieces st) l = some n → n.length = l.length ∧
      upwardBelow st (upwardPoints l) = upwardPoints n ∧
        ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ l.length
  | [], l, n, h => by
    obtain rfl : l = n := Option.some.inj h
    exact ⟨rfl, rfl, fun x hx => absurd hx List.not_mem_nil⟩
  | x :: st, l, n, h => by
    rw [crossingPieces, lineAfter_append, Option.bind_eq_some_iff] at h
    obtain ⟨l₁, h₁, h₂⟩ := h
    obtain ⟨hlen, hup, hst⟩ := crossingPieces_line st h₁
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h₂
    obtain ⟨l₂, h₂, h₃⟩ := h₂
    obtain rfl : l₂ = n := Option.some.inj h₃
    obtain ⟨-, hc, hcl, hlen', -, -⟩ := Piece.nextLine_spec h₂
    obtain ⟨p, c⟩ := x
    simp only [upwardBelow, hup, List.forall_mem_cons]
    cases p <;>
      simp only [Piece.crossing, Bool.false_eq_true, if_false, if_true, Elementary.ends]
          at hc hcl hlen' h₂ <;>
      exact ⟨by omega, image_swap_of_nextLine rfl h₂, ⟨hc, by omega⟩, hst⟩

/-- Words of crossings with equivalent bimodules give an invariant move. -/
theorem isInvariantMove_crossingWord (st st' : List (Bool × ℕ))
    (hmove : PieceMove (crossingPieces st) (crossingPieces st'))
    (h : ∀ (m k : ℕ) (S : Finset ℕ), 1 ≤ m → 2 * k = m → S ⊆ Finset.Icc 1 m →
      (∀ x ∈ st ++ st', 1 ≤ x.2 ∧ x.2 + 1 ≤ m) →
        ∀ e : upwardBelow st' S = upwardBelow st S,
          (crossingWord m k S st).IsEquivalentAlong (crossingWordArcs st)
            ((crossingWord m k S st').retarget e)) :
    IsInvariantMove (crossingPieces st) (crossingPieces st') := by
  rintro l n ⟨m, k, S, M, cM, d, hl, ht⟩ f ⟨-, hm, hS, hk, hM, hMf⟩ hx hy - -
  dsimp only at hm hS hk hM hMf
  subst hm hS
  obtain ⟨hn, hux, hst⟩ := crossingPieces_line st hx
  obtain ⟨-, huy, hst'⟩ := crossingPieces_line st' hy
  rcases Nat.eq_zero_or_pos l.length with h0 | hm
  · have h1 : st = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have := hst x hx
      omega
    have h2 : st' = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have := hst' x hx
      omega
    subst h1 h2
    exact PartialProduct.EquivalentAlong.refl _ _
  have e : upwardBelow st' (upwardPoints l) = upwardBelow st (upwardPoints l) := huy.trans hux.symm
  have hline : IsPairedLine l.length f := fun t ht =>
    ⟨(pairing_spec hMf.1 ht).1, (pairing_spec hMf.1 ht).2.1, (pairing_spec hMf.1 ht).2.2.1⟩
  refine (isWindow_crossingWord hm hMf.1 st hst).equivalentAlong
    ((isWindow_crossingWord hm hMf.1 st' hst').cast e)
    (h _ k _ hm hk (upwardPoints_subset l) (fun x hx => (List.mem_append.1 hx).elim (hst x)
      (hst' x)) e) hM hMf fun t ht => ?_
  exact ((hmove.isCircleFree_and_pairing hx hy hline).2 t (hn.symm ▸ ht)).symm

end BorderedKnot
