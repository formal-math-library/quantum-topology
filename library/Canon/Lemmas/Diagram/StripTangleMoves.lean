import Canon.Diagram.StripTangle
import Mathlib.Tactic

/-!
# Moves of tangles in the strip

Chains of local moves between diagrams, the exchange of two rows that hold pieces side by side,
and the map that puts vertical strands on both sides of every diagram.

## Main definitions

* `Diagram.Sliced.SameTangle`: two words are diagrams of the same tangle in the strip.
* `Diagram.StripTangle.padHom`: vertical strands on both sides, as a homomorphism of monoids.

## Main results

* `Diagram.Sliced.sameTangle_of_move`: a move in context.
* `Diagram.Sliced.sameTangle_swap`: the exchange of two rows.
* `Diagram.Sliced.sameTangle_zigzag`, `Diagram.Sliced.sameTangle_second`: zigzags and opposite
  crossings removed from a diagram.
-/

namespace Diagram

namespace Sliced

/-- Vertical strands put on the sides twice. -/
theorem pad_pad (l r l' r' : ℕ) (s : List Elementary) :
    pad l r (pad l' r' s) = pad (l + l') (r' + r) s := by
  simp [pad, ← List.replicate_append_replicate, List.append_assoc]

/-- No vertical strands on the sides. -/
theorem pad_zero_zero (s : List Elementary) : pad 0 0 s = s := by
  simp [pad]

/-- The numbers of ends of a row with vertical strands on its sides. -/
theorem ends_pad (l r : ℕ) (s : List Elementary) (b : Bool) :
    simpleEnds (pad l r s) b = l + simpleEnds s b + r := by
  simp [pad, simpleEnds, Nat.add_assoc, show Elementary.id.ends b = 1 from rfl]

/-- A diagram with vertical strands on both sides of every row is a diagram. -/
theorem isSliced_padded {L : List (List Elementary)} {b t : ℕ} (hL : IsSliced L b t) (l r : ℕ) :
    IsSliced (L.map (pad l r)) (l + b + r) (l + t + r) := by
  induction L generalizing t with
  | nil => cases hL; exact rfl
  | cons s L ih =>
    obtain ⟨h1, h2⟩ := hL
    refine ⟨by rw [ends_pad, h1], ?_⟩
    rw [ends_pad]
    exact ih h2

/-- The two words are diagrams of the same tangle with `n` end points on each line. -/
def SameTangle (n : ℕ) (a b : List (List Elementary)) : Prop :=
  ∃ (ha : IsSliced a n n) (hb : IsSliced b n n), StripTangle.mk a ha = StripTangle.mk b hb

namespace SameTangle

variable {n : ℕ} {a b c : List (List Elementary)}

/-- The relation is symmetric. -/
theorem symm (h : SameTangle n a b) : SameTangle n b a :=
  let ⟨ha, hb, e⟩ := h
  ⟨hb, ha, e.symm⟩

/-- The relation is transitive. -/
theorem trans (h : SameTangle n a b) (h' : SameTangle n b c) : SameTangle n a c :=
  let ⟨ha, _, e⟩ := h
  let ⟨_, hc, e'⟩ := h'
  ⟨ha, hc, e.trans e'⟩

end SameTangle

/-- A local move in context, with both words written out. -/
theorem sameTangle_of_move {n : ℕ} {L R : List (List Elementary)} (h : IsLocalRegularMove L R)
    (u v : List (List Elementary)) (l r : ℕ) {a b : List (List Elementary)}
    (ea : a = u ++ L.map (pad l r) ++ v) (eb : b = u ++ R.map (pad l r) ++ v)
    (ha : IsSliced a n n) (hb : IsSliced b n n) : SameTangle n a b :=
  ⟨ha, hb, Quotient.sound (Relation.EqvGen.rel _ _ ⟨u, v, L, R, l, r, h, ea, eb⟩)⟩

/-- The two ways of drawing two rows side by side at different heights. -/
theorem sameTangle_swap {n : ℕ} (s t : List Elementary) (u v : List (List Elementary)) (l r : ℕ)
    {a b : List (List Elementary)}
    (ea : a = u ++ [pad l r (s ++ List.replicate (simpleEnds t true) .id),
      pad l r (List.replicate (simpleEnds s false) .id ++ t)] ++ v)
    (eb : b = u ++ [pad l r (List.replicate (simpleEnds s true) .id ++ t),
      pad l r (s ++ List.replicate (simpleEnds t false) .id)] ++ v)
    (hm : IsSliced (u ++ [pad l r (s ++ t)] ++ v) n n) (ha : IsSliced a n n)
    (hb : IsSliced b n n) : SameTangle n a b :=
  (sameTangle_of_move (Or.inr ⟨s, t, rfl, Or.inl rfl⟩) u v l r rfl ea hm ha).symm.trans
    (sameTangle_of_move (Or.inr ⟨s, t, rfl, Or.inr rfl⟩) u v l r rfl eb hm hb)

/-- The zigzag of a maximum above a minimum to its right, removed from a diagram. -/
theorem sameTangle_zigzag {n : ℕ} (u v : List (List Elementary)) (l r : ℕ)
    {a b : List (List Elementary)} (ea : a = u ++ [[.max, .id], [.id, .min]].map (pad l r) ++ v)
    (eb : b = u ++ v) (ha : IsSliced a n n)
    (hm : IsSliced (u ++ [List.replicate (l + 1 + r) Elementary.id] ++ v) n n)
    (hb : IsSliced b n n) : SameTangle n a b :=
  (sameTangle_of_move (L := [[.max, .id], [.id, .min]]) (R := [[.id]]) (Or.inl (by decide))
      u v l r ea (by simp [pad, List.replicate_succ', ← List.replicate_append_replicate]) ha hm).trans
    (sameTangle_of_move (L := [[]]) (R := []) (Or.inl (by decide)) u v (l + 1 + r) 0
      (by simp [pad]) (by simp [eb]) hm hb)

/-- The zigzag of a maximum above a minimum to its left, removed from a diagram. -/
theorem sameTangle_zigzag' {n : ℕ} (u v : List (List Elementary)) (l r : ℕ)
    {a b : List (List Elementary)} (ea : a = u ++ [[.id, .max], [.min, .id]].map (pad l r) ++ v)
    (eb : b = u ++ v) (ha : IsSliced a n n)
    (hm : IsSliced (u ++ [List.replicate (l + 1 + r) Elementary.id] ++ v) n n)
    (hb : IsSliced b n n) : SameTangle n a b :=
  (sameTangle_of_move (L := [[.id, .max], [.min, .id]]) (R := [[.id]]) (Or.inl (by decide))
      u v l r ea (by simp [pad, List.replicate_succ', ← List.replicate_append_replicate]) ha hm).trans
    (sameTangle_of_move (L := [[]]) (R := []) (Or.inl (by decide)) u v (l + 1 + r) 0
      (by simp [pad]) (by simp [eb]) hm hb)

/-- Opposite crossings one above the other, removed from a diagram. -/
theorem sameTangle_second {n : ℕ} (x : Bool) (u v : List (List Elementary)) (l r : ℕ)
    {a b : List (List Elementary)}
    (ea : a = u ++ (if x then [[.crossPos], [.crossNeg]] else [[.crossNeg], [.crossPos]]).map
      (pad l r) ++ v)
    (eb : b = u ++ v) (ha : IsSliced a n n)
    (hm : IsSliced (u ++ [List.replicate (l + 2 + r) Elementary.id] ++ v) n n)
    (hb : IsSliced b n n) : SameTangle n a b :=
  (sameTangle_of_move (L := if x then [[.crossPos], [.crossNeg]] else [[.crossNeg], [.crossPos]])
      (R := [[.id, .id]]) (Or.inl (by cases x <;> decide)) u v l r ea
      (by simp [pad, List.replicate_succ', ← List.replicate_append_replicate]) ha hm).trans
    (sameTangle_of_move (L := [[]]) (R := []) (Or.inl (by decide)) u v (l + 2 + r) 0
      (by simp [pad]) (by simp [eb]) hm hb)

end Sliced

namespace StripTangle

open Sliced

/-- Vertical strands on both sides of every diagram, as a homomorphism of monoids. -/
def padHom {k n : ℕ} (l r : ℕ) (h : l + k + r = n) : StripTangle k →* StripTangle n where
  toFun := Quotient.lift
    (fun a => mk (a.1.map (pad l r)) (h ▸ isSliced_padded a.2 l r))
    fun a b hab => by
      induction hab with
      | rel x y hxy =>
        obtain ⟨u, v, L, R, l', r', hm, hx, hy⟩ := hxy
        refine Quotient.sound (Relation.EqvGen.rel _ _
          ⟨u.map (pad l r), v.map (pad l r), L, R, l + l', r' + r, hm, ?_, ?_⟩)
        · simp [hx, List.map_append, Function.comp_def, pad_pad]
        · simp [hy, List.map_append, Function.comp_def, pad_pad]
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  map_one' := rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun a b =>
    congrArg (Quotient.mk _) (Subtype.ext List.map_append)

end StripTangle

end Diagram
