/-
Walks through all ways in which a diagram may go on.
-/
import Canon.Lemmas.Diagram.Sketches
import Canon.Lemmas.FastDecide

/-!
# Exploring diagrams by a list of instructions

If a part of a diagram is known, then an open end of it leads to a new crossing or to another open
end round the same hole.  So the ways in which the diagram may go on make up a tree.  A number
describes how to walk through the tree: at each place it says which end is looked at next, or why
nothing has to be looked at any more.

## Main definitions

* `RefinedNotions.Sketch.follow`: all ways in which the diagram may go on at an open end.
* `RefinedNotions.Sketch.walk`: the walk described by a number.

## Main results

* `RefinedNotions.Sketch.IsDrawn.of_follow`: the diagram goes on in one of these ways.
* `RefinedNotions.Sketch.IsDrawn.of_walk`: what holds at the end of all ways holds.
-/

open Diagram

namespace RefinedNotions

namespace Sketch

/-- The number with the bits of the two pieces that an arc joins. -/
def joinBits (x y : ℕ) : ℕ := Nat.lor (Nat.pow 2 (Nat.div x 16)) (Nat.pow 2 (Nat.div y 16))

/-- All ways in which an open end may lead to one of the other ends `t` round its hole, one after
another.  The first `i` of these ends have been looked at, and `r` are the others. -/
def closeAll {β : Type} (g : ℕ → List ℕ → List ℕ → β → β) (t : List ℕ) (i : ℕ) (r : List ℕ)
    (p : β) : β :=
  r.rec (motive := fun _ => ℕ → β → β) (fun _ p => p) (fun y r f i p =>
    f (Nat.succ i) ((Nat.beq (Nat.mod i 2) 0).rec p (g y (FastDecide.take i t) r p))) i p

/-- All ways in which the diagram may go on at the end with the number `a` of the hole `i`.  Either
this end `x` is joined to another end `y`, and then `g x y` is asked, or it leads to a new crossing,
the piece `k`, and then `c x` is asked.  The holes are `H`, and the instructions are `p`; the value
`z` means that they do not fit. -/
def follow {β : Type} (z : β) (g : ℕ → ℕ → List (List ℕ) → β → β) (c : ℕ → List (List ℕ) → β → β)
    (k i a : ℕ) (H : List (List ℕ)) (p : β) : β :=
  (FastDecide.append (FastDecide.drop a (FastDecide.get [] H i))
    (FastDecide.take a (FastDecide.get [] H i))).rec z fun x t _ =>
      closeAll (fun y A B => g x y (A :: B :: FastDecide.erase H i)) t 0 t
        (c x ((Nat.add (Nat.mul 16 k) 1 :: Nat.add (Nat.mul 16 k) 2 :: Nat.add (Nat.mul 16 k) 3 ::
          t) :: FastDecide.erase H i) p)

/-- A walk through all ways in which a diagram may go on.  There are `k` pieces and the arcs `A`,
which join the pieces with the bits `M`, and the holes are `H`.  The instructions are the number
`p`; what is left of them is given back, or `0` if they do not fit. -/
def walk (f : ℕ → List (ℕ × ℕ) → List ℕ → List (List ℕ) → ℕ → ℕ) (n : ℕ) :
    ℕ → List (ℕ × ℕ) → List ℕ → List (List ℕ) → ℕ → ℕ :=
  n.rec (fun _ _ _ _ _ => 0) fun _ w k A M H p =>
    (Nat.beq (Nat.mod p 2) 0).rec
      (follow 0 (fun x y => w k ((x, y) :: A) (joinBits x y :: M))
        (fun x => w (Nat.succ k) ((x, Nat.mul 16 k) :: A) (joinBits x (Nat.mul 16 k) :: M))
        k (Nat.mod (Nat.div p 2) 8) (Nat.mod (Nat.div p 16) 32) H (Nat.div p 512))
      (f k A M H (Nat.div p 2))

section CloseAll

variable {β : Type} {z : β} {g : ℕ → List ℕ → List ℕ → β → β} {t : List ℕ}

theorem closeAll_cons (y : ℕ) (r : List ℕ) (i : ℕ) (p : β) : closeAll g t i (y :: r) p =
    closeAll g t (i + 1) r (if i % 2 = 0 then g y (t.take i) r p else p) := by
  rw [← FastDecide.take_eq]
  change closeAll g t (i + 1) r ((Nat.beq (i % 2) 0).rec p (g y (FastDecide.take i t) r p)) = _
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] <;> rfl

theorem closeAll_eq (hg : ∀ y A B, g y A B z = z) (i : ℕ) (r : List ℕ) :
    closeAll g t i r z = z := by
  induction r generalizing i with
  | nil => rfl
  | cons y r ih => rw [closeAll_cons, hg, ite_self, ih]

/-- If the instructions fit for all ways, then they fit for each of them. -/
theorem exists_of_closeAll (hg : ∀ y A B, g y A B z = z) {i : ℕ} {p : β} {A B : List ℕ} {y : ℕ}
    (h : closeAll g t i (A ++ y :: B) p ≠ z) (hA : Even (i + A.length)) :
    ∃ p', g y (t.take (i + A.length)) B p' ≠ z := by
  induction A generalizing i p with
  | nil =>
    refine ⟨p, fun h1 => h ?_⟩
    rw [List.length_nil, add_zero] at h1 hA
    rw [List.nil_append, closeAll_cons, if_pos (Nat.even_iff.1 hA), h1, closeAll_eq hg]
  | cons x A ih =>
    have h1 : i + (x :: A).length = i + 1 + A.length := by rw [List.length_cons]; ring
    rw [List.cons_append, closeAll_cons] at h
    rw [h1] at hA ⊢
    exact ih h hA

end CloseAll

variable {D : PD} {s : Sketch} {V V₀ : ℕ → Set D.Crossing} {φ φ₀ : ℕ → D.Dart} {P : Prop}
  {L : List Piece} {f : ℕ → List (ℕ × ℕ) → List ℕ → List (List ℕ) → ℕ → ℕ}

/-- **The diagram goes on in one of these ways.** -/
theorem IsDrawn.of_follow {β : Type} {z : β} {g : ℕ → ℕ → List (List ℕ) → β → β}
    {c : ℕ → List (List ℕ) → β → β} (hg : ∀ x y H, g x y H z = z) (h : s.IsDrawn D V φ) {i a : ℕ}
    {p : β} (hw : follow z g c s.pieces.length i a s.holes p ≠ z) :
    (∃ x y A B L p', (s.close x y A B L).IsDrawn D V φ ∧ g x y (A :: B :: L) p' ≠ z) ∨
      ∃ x t L V' φ', (s.grow x t L).IsDrawn D V' φ' ∧ (∀ v < s.pieces.length, V' v = V v) ∧
        (∀ q < 16 * s.pieces.length, φ' q = φ q) ∧ c x (s.grow x t L).holes p ≠ z := by
  rw [follow, FastDecide.append_eq, FastDecide.drop_eq, FastDecide.take_eq, FastDecide.get_eq,
    FastDecide.erase_eq] at hw
  cases hxt : (s.holes.getD i []).drop a ++ (s.holes.getD i []).take a with
  | nil =>
    rw [hxt] at hw
    exact absurd rfl hw
  | cons x t =>
    rw [hxt] at hw
    have hi : i < s.holes.length := by
      by_contra hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)] at hxt
      simp at hxt
    rw [← List.getElem_eq_getD (h := hi)] at hxt
    have h' := h.choose (List.getElem_cons_eraseIdx_perm hi).symm (l' := x :: t) (by
      rw [← hxt]
      conv_lhs => rw [← List.take_append_drop a s.holes[i]]
      exact List.isRotated_append)
    by_cases hx : ∃ v < s.pieces.length, (D.edge (φ x)).1 ∈ V v
    · obtain ⟨A, y, B, rfl, hA, h1⟩ := h'.close rfl hx
      obtain ⟨p', hp'⟩ := exists_of_closeAll (fun _ _ _ => hg _ _ _) hw (by rwa [zero_add])
      rw [zero_add, List.take_left] at hp'
      exact Or.inl ⟨x, y, A, B, _, p', h1, hp'⟩
    · obtain ⟨V', φ', h1, h2, h3⟩ := h'.grow rfl fun v hv hc => hx ⟨v, hv, hc⟩
      exact Or.inr ⟨x, t, _, V', φ', h1, h2, h3, fun h4 => hw <|
        (congrArg (closeAll _ t 0 t) h4).trans (closeAll_eq (fun _ _ _ => hg _ _ _) 0 t)⟩

theorem walk_zero (hf : ∀ k A M H, f k A M H 0 = 0) (n k : ℕ) (A : List (ℕ × ℕ)) (M : List ℕ)
    (H : List (List ℕ)) : walk f n k A M H 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact hf k A M H

/-- **What holds at the end of all ways holds.**  The known pieces are `V₀ 0`, `V₀ 1`, …, with the
ends `φ₀ 0`, `φ₀ 1`, …, and the other ones are single crossings. -/
theorem IsDrawn.of_walk (hf : ∀ k A M H, f k A M H 0 = 0)
    (hP : ∀ (s : Sketch) V φ j p, s.IsDrawn D V φ → (∀ v < L.length, V v = V₀ v) →
      (∀ q < 16 * L.length, φ q = φ₀ q) → s.pieces = L ++ List.replicate j ⟨4, 1, true⟩ →
        f s.pieces.length s.arcs (s.arcs.map fun e => joinBits e.1 e.2) s.holes p ≠ 0 → P)
    {n : ℕ} {j p : ℕ} (h : s.IsDrawn D V φ) (hV : ∀ v < L.length, V v = V₀ v)
    (hφ : ∀ q < 16 * L.length, φ q = φ₀ q) (hs : s.pieces = L ++ List.replicate j ⟨4, 1, true⟩)
    (hw : walk f n s.pieces.length s.arcs (s.arcs.map fun e => joinBits e.1 e.2) s.holes p ≠ 0) :
    P := by
  induction n generalizing s V φ j p with
  | zero => exact absurd rfl hw
  | succ n ih =>
    change ((Nat.beq (Nat.mod p 2) 0).rec (follow _ _ _ _ _ _ _ _) (f _ _ _ _ _) : ℕ) ≠ 0 at hw
    cases h0 : Nat.beq (Nat.mod p 2) 0 with
    | true =>
      rw [h0] at hw
      exact hP s V φ j _ h hV hφ hs hw
    | false =>
      rw [h0] at hw
      rcases h.of_follow (fun _ _ _ => walk_zero hf _ _ _ _ _) hw with
        ⟨x, y, A, B, H, p', h1, h2⟩ | ⟨x, t, H, V', φ', h1, h2, h3, h4⟩
      · exact ih h1 hV hφ hs h2
      · have h5 : L.length ≤ s.pieces.length := by simp [hs]
        refine ih (j := j + 1) (p := Nat.div p 512) h1
          (fun v hv => (h2 v (hv.trans_le h5)).trans (hV v hv))
          (fun q hq => (h3 q (hq.trans_le (Nat.mul_le_mul_left 16 h5))).trans (hφ q hq)) ?_
          fun h6 => h4 ?_
        · change s.pieces ++ _ = _
          rw [hs, List.replicate_succ', List.append_assoc]
        · change walk f n (s.pieces ++ _).length _ _ _ _ = 0 at h6
          rwa [List.length_append] at h6

end Sketch

end RefinedNotions
