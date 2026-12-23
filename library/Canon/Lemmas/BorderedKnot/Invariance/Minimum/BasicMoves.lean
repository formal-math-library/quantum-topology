/-
Moves from which all moves with minima follow.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Topology.DerivedMoves

/-!
# Basic moves

The moves without minima, the step that takes a minimum one place to the left across two crossings,
and a few moves with a minimum at the first place.  Chains of them through words that fit between
two given lines are kept as a relation that may be used between passive strands.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.BasicMove`: the moves.
* `BorderedKnot.BasicEquiv`: chains of them between two lines.
* `BorderedKnot.HoldsAt`: a chain on a window with a given number of strands to its left.
-/

namespace BorderedKnot

open Diagram

/-- A maximum. -/
abbrev Piece.cap (c : ℕ) (u : Bool) : Piece := (.max, c, u)

/-- A minimum. -/
abbrev Piece.cup (c : ℕ) : Piece := (.min, c, false)

/-- The moves from which the others follow. -/
inductive BasicMove : List Piece → List Piece → Prop
  /-- a move without minima -/
  | other {x y : List Piece} (h : PieceMove x y) (hx : ∀ e ∈ x ++ y, e.1 ≠ Elementary.min) :
      BasicMove x y
  /-- the direction recorded with a piece that is no maximum is not used -/
  | turn (e : Elementary) (c : ℕ) (u v : Bool) (he : e ≠ .max) : BasicMove [(e, c, u)] [(e, c, v)]
  /-- a minimum one place to the right is a minimum with two crossings above it -/
  | step (c : ℕ) (hc : 1 ≤ c) :
      BasicMove [Piece.crossing true c, Piece.crossing true (c + 1), Piece.cup c]
        [Piece.cup (c + 1)]
  /-- a maximum and the first minimum cancel -/
  | zigFirst (u : Bool) : BasicMove [Piece.cap 2 u, Piece.cup 1] []
  /-- a crossing to the right of the first minimum passes it -/
  | crossingFirst (d : ℕ) (hd : 1 ≤ d) :
      BasicMove [Piece.crossing true (d + 2), Piece.cup 1] [Piece.cup 1, Piece.crossing true d]
  /-- two first minima -/
  | minimaFirst : BasicMove [Piece.cup 3, Piece.cup 1] [Piece.cup 1, Piece.cup 1]
  /-- a maximum to the right of the first minimum passes it -/
  | maximumFirst (d : ℕ) (hd : 1 ≤ d) (u : Bool) :
      BasicMove [Piece.cap (d + 2) u, Piece.cup 1] [Piece.cup 1, Piece.cap d u]

/-- A basic move between words that both lead from the line `l` to the line `m`. -/
def BasicStep (l m : List Bool) (w w' : List Piece) : Prop :=
  lineAfter w l = some m ∧ lineAfter w' l = some m ∧
    ∃ before x y after, BasicMove x y ∧ w = before ++ x ++ after ∧ w' = before ++ y ++ after

/-- A chain of basic moves through words that lead from the line `l` to the line `m`. -/
def BasicEquiv (l m : List Bool) : List Piece → List Piece → Prop :=
  Relation.EqvGen (BasicStep l m)

/-- Chains of basic moves may be read inside a larger word. -/
theorem BasicEquiv.inside {l₀ l m m₀ : List Bool} {w w' before after : List Piece}
    (hb : lineAfter before l₀ = some l) (ha : lineAfter after m = some m₀)
    (h : BasicEquiv l m w w') :
    BasicEquiv l₀ m₀ (before ++ w ++ after) (before ++ w' ++ after) := by
  induction h with
  | rel v v' hv =>
    obtain ⟨h1, h2, p, x, y, q, hxy, rfl, rfl⟩ := hv
    refine .rel _ _ ⟨?_, ?_, before ++ p, x, y, q ++ after, hxy, by simp, by simp⟩
    · rw [lineAfter_append, lineAfter_append, hb, Option.bind_some, h1, Option.bind_some, ha]
    · rw [lineAfter_append, lineAfter_append, hb, Option.bind_some, h2, Option.bind_some, ha]
  | refl v => exact .refl _
  | symm v v' _ ih => exact .symm _ _ ih
  | trans v v' v'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A chain of basic moves on the window `l` to `m`, wherever it has `k` strands to its left. -/
def HoldsAt (k : ℕ) (l m : List Bool) (x y : List Piece) : Prop :=
  ∀ A B : List Bool, A.length = k →
    BasicEquiv (A ++ (l ++ B)) (A ++ (m ++ B)) (x.map (Piece.shift k)) (y.map (Piece.shift k))

namespace HoldsAt

variable {k : ℕ} {l m : List Bool} {x y z : List Piece}

/-- Reflexivity. -/
theorem refl (x : List Piece) : HoldsAt k l m x x := fun _ _ _ => .refl _

/-- Symmetry. -/
theorem symm (h : HoldsAt k l m x y) : HoldsAt k l m y x := fun A B hA => .symm _ _ (h A B hA)

/-- Transitivity. -/
theorem trans (h : HoldsAt k l m x y) (h' : HoldsAt k l m y z) : HoldsAt k l m x z :=
  fun A B hA => .trans _ _ _ (h A B hA) (h' A B hA)

/-- A chain inside a larger word on the same window. -/
theorem context (before after : List Piece) {l₀ m₀ : List Bool}
    (hb : lineAfter before l₀ = some l) (ha : lineAfter after m = some m₀)
    (h : HoldsAt k l m x y) :
    HoldsAt k l₀ m₀ (before ++ x ++ after) (before ++ y ++ after) := fun A B hA => by
  simp only [List.map_append]
  refine (h A B hA).inside ?_ ?_ <;> rw [← hA]
  · exact lineAfter_shift hb A B
  · exact lineAfter_shift ha A B

/-- A chain on a part of a larger window. -/
theorem widen (C D : List Bool) (h : HoldsAt (k + C.length) l m x y) :
    HoldsAt k (C ++ (l ++ D)) (C ++ (m ++ D)) (x.map (Piece.shift C.length))
      (y.map (Piece.shift C.length)) := fun A B hA => by
  have := h (A ++ C) (D ++ B) (by simp [hA])
  simp only [List.map_map, List.append_assoc] at this ⊢
  rwa [show Piece.shift k ∘ Piece.shift C.length = Piece.shift (k + C.length) from
    funext fun p => by simp [Piece.shift, Nat.add_assoc]]

/-- A move that may be made at any place. -/
theorem of_move (hm : ∀ k, BasicMove (x.map (Piece.shift k)) (y.map (Piece.shift k)))
    (h1 : lineAfter x l = some m) (h2 : lineAfter y l = some m) : HoldsAt k l m x y :=
  fun A B hA => .rel _ _ ⟨hA ▸ lineAfter_shift h1 A B, hA ▸ lineAfter_shift h2 A B,
    [], _, _, [], hm k, by simp, by simp⟩

/-- A move with no strands to its left. -/
theorem of_first (hm : BasicMove x y) (h1 : lineAfter x l = some m)
    (h2 : lineAfter y l = some m) : HoldsAt 0 l m x y := fun A B hA => by
  obtain rfl := List.length_eq_zero_iff.1 hA
  have e : ∀ w : List Piece, w.map (Piece.shift 0) = w := fun w => by
    refine (List.map_congr_left fun p _ => ?_).trans (List.map_id w)
    simp [Piece.shift]
  rw [e, e]
  have h1' := lineAfter_shift h1 [] B
  have h2' := lineAfter_shift h2 [] B
  rw [show ([] : List Bool).length = 0 from rfl, e] at h1' h2'
  exact .rel _ _ ⟨h1', h2', [], x, y, [], hm, by simp, by simp⟩

/-- A move without minima. -/
theorem of_other (h : PieceMove x y) (hx : ∀ e ∈ x ++ y, e.1 ≠ Elementary.min)
    (h1 : lineAfter x l = some m) (h2 : lineAfter y l = some m) : HoldsAt k l m x y :=
  of_move (fun k => .other (h.shift k) fun e he => by
    rw [← List.map_append] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    exact hx p hp) h1 h2

/-- A chain with one more strand to the left. -/
theorem succ (h : ∀ e, HoldsAt k (e :: l) (e :: m) (x.map (Piece.shift 1))
    (y.map (Piece.shift 1))) : HoldsAt (k + 1) l m x y := fun A B hA => by
  obtain ⟨A', e, rfl⟩ : ∃ A' e, A = A' ++ [e] := by
    rcases A.eq_nil_or_concat with rfl | ⟨A', e, rfl⟩
    · simp at hA
    · exact ⟨A', e, by simp⟩
  have := h e A' B (by simpa using hA)
  simp only [List.map_map] at this
  rw [show Piece.shift k ∘ Piece.shift 1 = Piece.shift (k + 1) from
    funext fun p => by simp [Piece.shift, Nat.add_assoc]] at this
  simpa using this

/-- A move inside a word on a window. -/
theorem move_in (before after : List Piece)
    (hm : ∀ k, BasicMove (x.map (Piece.shift k)) (y.map (Piece.shift k)))
    (h1 : lineAfter (before ++ x ++ after) l = some m)
    (h2 : lineAfter (before ++ y ++ after) l = some m) :
    HoldsAt k l m (before ++ x ++ after) (before ++ y ++ after) :=
  fun A B hA => .rel _ _ ⟨hA ▸ lineAfter_shift h1 A B, hA ▸ lineAfter_shift h2 A B,
    before.map (Piece.shift k), _, _, after.map (Piece.shift k), hm k,
    by simp only [List.map_append], by simp only [List.map_append]⟩

/-- A move without minima inside a word on a window. -/
theorem other_in (before after : List Piece) (h : PieceMove x y)
    (hx : ∀ e ∈ x ++ y, e.1 ≠ Elementary.min)
    (h1 : lineAfter (before ++ x ++ after) l = some m)
    (h2 : lineAfter (before ++ y ++ after) l = some m) :
    HoldsAt k l m (before ++ x ++ after) (before ++ y ++ after) :=
  move_in before after (fun k => .other (h.shift k) fun e he => by
    rw [← List.map_append] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    exact hx p hp) h1 h2

/-- Two opposite crossings cancel. -/
theorem cancel (p : Bool) (a b : Bool) :
    HoldsAt k [a, b] [a, b] [Piece.crossing p 1, Piece.crossing (!p) 1] [] :=
  of_other (.cancel p 1) (by cases p <;> simp [Piece.crossing])
    (by cases p <;> cases a <;> cases b <;> rfl) rfl

/-- The step of a minimum. -/
theorem step (a b : Bool) :
    HoldsAt k [b, a, !a] [b]
      [Piece.crossing true 1, Piece.crossing true 2, Piece.cup 1] [Piece.cup 2] :=
  of_move (fun k => by
    simpa [Piece.crossing, Piece.shift, Nat.add_assoc] using BasicMove.step (k + 1) (by omega))
    (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl)

end HoldsAt

end BorderedKnot
