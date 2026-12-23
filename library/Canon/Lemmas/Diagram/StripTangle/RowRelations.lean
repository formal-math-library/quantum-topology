/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.RowMoves

/-!
# Relations between diagrams of one tangle in the strip

In the regular moves of diagrams in rows a crossing turns only at a maximum, and the third
Reidemeister move exchanges crossings of one kind.  The moves at a minimum follow, and so does the
third Reidemeister move for three strands in any order of depths.

## Main results

* `Diagram.Sliced.RegularEq.inside`: moves inside a diagram.
* `Diagram.Sliced.RegularEq.turnMin`: a crossing turns at a minimum.
* `Diagram.Sliced.RegularEq.braid`: the third Reidemeister move.
-/

open FurtherNotions.UndirectedTangle renaming cross → crossOf
open FurtherNotions.UndirectedTangle.SameFramed (map_pad_zero)

namespace Diagram.Sliced.RegularEq

variable {w w' L R : List (List Elementary)} {b t b' t' : ℕ}

/-- Two diagrams that differ by regular moves may be exchanged inside a diagram, between other rows
and between vertical strands. -/
theorem inside (h : RegularEq b t L R) (u v : List (List Elementary)) (l r : ℕ)
    (hw : w = u ++ L.map (pad l r) ++ v := by clear * -; decide +revert)
    (hw' : w' = u ++ R.map (pad l r) ++ v := by clear * -; decide +revert)
    (hu : IsSliced u (l + t + r) t' := by clear * -; decide +revert)
    (hv : IsSliced v b' (l + b + r) := by clear * -; decide +revert) : RegularEq b' t' w w' := by
  subst hw hw'
  refine RegularEq.append (RegularEq.prepend ?_ hu) hv
  obtain ⟨hL, hR, e⟩ := h
  refine ⟨isSliced_padded hL l r, isSliced_padded hR l r, ?_⟩
  suffices H : ∀ D E : {w // IsSliced w b t},
      Relation.EqvGen (fun x y => IsRegularMove x.1 y.1) D E →
      Relation.EqvGen (fun x y : {w // IsSliced w (l + b + r) (l + t + r)} => IsRegularMove x.1 y.1)
        ⟨_, isSliced_padded D.2 l r⟩ ⟨_, isSliced_padded E.2 l r⟩ from H _ _ e
  intro D E e
  induction e with
  | rel D E h =>
    obtain ⟨u', v', M, N, l', r', hm, hD, hE⟩ := h
    exact .rel _ _ ⟨u'.map (pad l r), v'.map (pad l r), M, N, l + l', r' + r, hm,
      by simp [hD, pad_pad], by simp [hE, pad_pad]⟩
  | refl D => exact .refl _
  | symm D E _ ih => exact .symm _ _ ih
  | trans D E F _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Diagrams that differ by regular moves may be exchanged in a stack. -/
theorem stack {m : ℕ} (h : RegularEq b m w w') (h' : RegularEq m t L R) :
    RegularEq b t (L ++ w) (R ++ w') :=
  (h'.append h.left).trans (h.prepend h'.right)

/-- The regular moves between diagrams. -/
theorem of_regular (h : IsLocalRegularMove L R := by exact .inl (by decide))
    (hL : IsSliced L b t := by decide) (hR : IsSliced R b t := by decide) : RegularEq b t L R :=
  .of_move ⟨[], [], L, R, 0, 0, h, by simp [map_pad_zero], by simp [map_pad_zero]⟩ hL hR

/-- Pieces side by side may be drawn one on top of the other in either order. -/
theorem exchange (s s' : List Elementary) :
    RegularEq (simpleEnds (s ++ s') false) (simpleEnds (s ++ s') true)
      [s ++ .replicate (simpleEnds s' true) .id, .replicate (simpleEnds s false) .id ++ s']
      [.replicate (simpleEnds s true) .id ++ s', s ++ .replicate (simpleEnds s' false) .id] := by
  simpa [pad_zero_zero] using (regularEq_split 0 0 s s').symm.trans (regularEq_split' 0 0 s s')

/-- A maximum and a minimum on the right of its left leg make a vertical strand. -/
theorem zig : RegularEq 1 1 [[.id, .max], [.min, .id]] [] := trans of_regular (regularEq_strands 1)

/-- A maximum and a minimum on the left of its right leg make a vertical strand. -/
theorem zag : RegularEq 1 1 [[.max, .id], [.id, .min]] [] := trans of_regular (regularEq_strands 1)

/-- Opposite crossings cancel. -/
theorem inv (p : Bool) : RegularEq 2 2 [[crossOf !p], [crossOf p]] [] :=
  match p with
  | true => trans of_regular (regularEq_strands 2)
  | false => trans of_regular (regularEq_strands 2)

/-- A crossing at the left leg of a maximum is the opposite crossing at its right leg. -/
theorem turnMax (p : Bool) :
    RegularEq 3 1 [[.id, .max], [crossOf p, .id]] [[.max, .id], [.id, crossOf !p]] :=
  match p with
  | true => of_regular
  | false => of_regular

/-- A crossing at the right leg of a minimum is the opposite crossing at its left leg. -/
theorem turnMin (p : Bool) :
    RegularEq 1 3 [[crossOf p, .id], [.id, .min]] [[.id, crossOf !p], [.min, .id]] :=
  trans (w' := [[.id, .max, .id, .id], [.min, .id, .id, .id], [crossOf p, .id], [.id, .min]])
    (zig.symm.inside [] [[crossOf p, .id], [.id, .min]] 0 2) <|
  trans (w' := [[.id, .max, .id, .id], [.id, .id, crossOf p, .id], [.min, .id, .id, .id],
      [.id, .min]])
    ((exchange [.min] [crossOf p, .id]).inside [[.id, .max, .id, .id]] [[.id, .min]] 0 0) <|
  trans (w' := [[.id, .id, .max, .id], [.id, crossOf !p, .id, .id], [.min, .id, .id, .id],
      [.id, .min]])
    (by simpa using
      (turnMax !p).symm.inside [] [[.min, .id, .id, .id], [.id, .min]] 1 1) <|
  trans (w' := [[.id, .id, .max, .id], [.id, crossOf !p, .id, .id], [.id, .id, .id, .min],
      [.min, .id]])
    ((exchange [.min] [.id, .min]).inside [[.id, .id, .max, .id], [.id, crossOf !p, .id, .id]]
      [] 0 0) <|
  trans (w' := [[.id, .id, .max, .id], [.id, .id, .id, .min], [.id, crossOf !p], [.min, .id]])
    ((exchange [.id, crossOf !p] [.min]).inside [[.id, .id, .max, .id]] [[.min, .id]] 0 0)
    (zag.inside [] [[.id, crossOf !p], [.min, .id]] 2 0)

/-- The third Reidemeister move for the crossings of kinds `p`, `q`, `r` of the first two strands,
of the outer two and of the last two. -/
private def BraidHolds (p q r : Bool) : Prop :=
  RegularEq 3 3 [[crossOf r, .id], [.id, crossOf q], [crossOf p, .id]]
    [[.id, crossOf p], [crossOf q, .id], [.id, crossOf r]]

private theorem BraidHolds.swapLast {p q r : Bool} (h : BraidHolds p q r) : BraidHolds q p !r :=
  trans (w' := [[crossOf !r, .id], [.id, crossOf p], [crossOf q, .id], [.id, crossOf r],
      [.id, crossOf !r]])
    (by simpa using
      (inv !r).symm.inside [[crossOf !r, .id], [.id, crossOf p], [crossOf q, .id]] [] 1 0) <|
  trans (w' := [[crossOf !r, .id], [crossOf r, .id], [.id, crossOf q], [crossOf p, .id],
      [.id, crossOf !r]])
    (h.symm.inside [[crossOf !r, .id]] [[.id, crossOf !r]] 0 0)
    ((inv r).inside [] [[.id, crossOf q], [crossOf p, .id], [.id, crossOf !r]] 0 1)

private theorem BraidHolds.swapFirst {p q r : Bool} (h : BraidHolds p q r) : BraidHolds (!p) r q :=
  trans (w' := [[.id, crossOf !p], [.id, crossOf p], [crossOf q, .id], [.id, crossOf r],
      [crossOf !p, .id]])
    ((inv p).symm.inside [] [[crossOf q, .id], [.id, crossOf r], [crossOf !p, .id]] 1 0) <|
  trans (w' := [[.id, crossOf !p], [crossOf r, .id], [.id, crossOf q], [crossOf p, .id],
      [crossOf !p, .id]])
    (h.symm.inside [[.id, crossOf !p]] [[crossOf !p, .id]] 0 0)
    (by simpa using (inv !p).inside [[.id, crossOf !p], [crossOf r, .id], [.id, crossOf q]] [] 0 1)

/-- **The third Reidemeister move**, for three strands in any order of depths: `p`, `q` and `r` say
which strand is in front at the crossings of the first two strands, of the outer two and of the
last two. -/
theorem braid (p q r : Bool)
    (h : ¬(p = true ∧ q = false ∧ r = true) ∧ ¬(p = false ∧ q = true ∧ r = false)) :
    RegularEq 3 3 [[crossOf r, .id], [.id, crossOf q], [crossOf p, .id]]
      [[.id, crossOf p], [crossOf q, .id], [.id, crossOf r]] := by
  have hp : BraidHolds true true true := of_regular
  cases p <;> cases q <;> cases r
  exacts [hp.swapLast.swapFirst.swapLast, hp.swapLast.swapFirst, absurd ⟨rfl, rfl, rfl⟩ h.2,
    hp.swapFirst, hp.swapFirst.swapLast, absurd ⟨rfl, rfl, rfl⟩ h.1, hp.swapLast, hp]

end Diagram.Sliced.RegularEq
