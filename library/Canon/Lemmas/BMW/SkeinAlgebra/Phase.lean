/-
The phase of a framed tangle: a fourth root of unity read off from its diagrams.
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.KauffmanRelations
import Mathlib.Data.ZMod.Basic

/-!
# The phase of a framed tangle

Kauffman's relations have two forms: in one of them the difference of the two crossings is a
multiple of the difference of the two smoothings, in the other one there are sums in the place of
the differences.  To pass from one to the other, a diagram in rows is multiplied by a power of a
square root `j` of `-1`.  The exponent, the phase of the diagram, is an integer modulo `4`: a
crossing counts `-1` or `1`, and a maximum or a minimum counts `0` or `2`, depending on the parity
of the number of strands on its left.  The framed Turaev moves keep the phase, so framed tangles
without directions have a phase.

## Main definitions

* `FurtherNotions.UndirectedTangle.wordPhase`: the phase of a diagram in rows.
* `FurtherNotions.UndirectedTangle.phase`: the phase of a framed tangle.

## Main results

* `FurtherNotions.UndirectedTangle.wordPhase_eq_of_isFramedStep`: a framed Turaev move keeps the phase.
* `FurtherNotions.UndirectedTangle.phase_comp`: the phases of stacked tangles add.
-/

open Diagram Diagram.Sliced
open Published3.UnorientedSlicedTangle (curl IsFramedMove IsFramedStep framedSetoid)

namespace FurtherNotions.UndirectedTangle

variable {k m n : ℕ}

/-- The phase of a piece of a diagram with `p` strands on its left, modulo `2`. -/
def piecePhase (p : ZMod 2) : Elementary → ZMod 4
  | .id => 0
  | .crossPos => -1
  | .crossNeg => 1
  | .max => if p = 0 then 2 else 0
  | .min => if p = 0 then 0 else 2

/-- The phase of a row of a diagram with `p` further strands on its left, modulo `2`. -/
def rowPhase : ZMod 2 → List Elementary → ZMod 4
  | _, [] => 0
  | p, e :: s => piecePhase p e + rowPhase (p + e.ends false) s

/-- The phase of a diagram in rows with `p` further strands on its left, modulo `2`. -/
def wordPhase (p : ZMod 2) (w : List (List Elementary)) : ZMod 4 :=
  (w.map (rowPhase p)).sum

theorem rowPhase_append (p : ZMod 2) (s t : List Elementary) :
    rowPhase p (s ++ t) = rowPhase p s + rowPhase (p + simpleEnds s false) t := by
  induction s generalizing p with
  | nil => simp [rowPhase, simpleEnds]
  | cons e s ih => simp [rowPhase, ih, simpleEnds, add_assoc]

/-- Vertical strands have phase zero. -/
theorem rowPhase_replicate (p : ZMod 2) (l : ℕ) : rowPhase p (.replicate l .id) = 0 := by
  induction l generalizing p with
  | zero => rfl
  | succ l ih => simp [List.replicate_succ, rowPhase, ih, piecePhase]

theorem rowPhase_pad (p : ZMod 2) (l r : ℕ) (s : List Elementary) :
    rowPhase p (pad l r s) = rowPhase (p + l) s := by
  simp [pad, rowPhase_append, rowPhase_replicate, simpleEnds_replicate_id]

/-- A row has as many ends at its top as at its bottom, modulo `2`. -/
theorem cast_simpleEnds (s : List Elementary) :
    (simpleEnds s true : ZMod 2) = simpleEnds s false := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have h : (e.ends true : ZMod 2) = e.ends false := by cases e <;> decide
    simpa [simpleEnds, h] using ih

theorem wordPhase_append (p : ZMod 2) (w w' : List (List Elementary)) :
    wordPhase p (w ++ w') = wordPhase p w + wordPhase p w' := by
  simp [wordPhase]

theorem wordPhase_map_pad (p : ZMod 2) (l r : ℕ) (w : List (List Elementary)) :
    wordPhase p (w.map (pad l r)) = wordPhase (p + l) w := by
  simp [wordPhase, Function.comp_def, rowPhase_pad]

/-- The two sides of a framed Turaev move have the same phase. -/
theorem wordPhase_eq_of_isFramedMove {L R : List (List Elementary)} (h : IsFramedMove L R)
    (p : ZMod 2) : wordPhase p L = wordPhase p R := by
  obtain ⟨rfl, rfl | rfl⟩ | h | ⟨s, t, rfl, rfl | rfl⟩ := h
  · decide +revert
  · decide +revert
  · revert p
    have key : ∀ x ∈ regularMoves, ∀ p, wordPhase p x.1 = wordPhase p x.2 := by decide
    exact key _ h
  · simp [wordPhase, rowPhase_append, rowPhase_replicate, simpleEnds_replicate_id]
  · simp [wordPhase, rowPhase_append, rowPhase_replicate, simpleEnds_replicate_id, cast_simpleEnds,
      add_comm]

/-- A framed Turaev move inside a diagram keeps the phase. -/
theorem wordPhase_eq_of_isFramedStep {w w' : List (List Elementary)} (h : IsFramedStep w w')
    (p : ZMod 2) : wordPhase p w = wordPhase p w' := by
  obtain ⟨u, v, L, R, l, r, hm, rfl, rfl⟩ := h
  simp only [wordPhase_append, wordPhase_map_pad, wordPhase_eq_of_isFramedMove hm]

/-- The phase of a framed tangle without directions: the phase of its diagrams in rows. -/
noncomputable def phase (x : UndirectedTangle m n) : ZMod 4 :=
  Quotient.lift (s := framedSetoid m n) (fun D => wordPhase 0 D.1) (fun D E h => by
    induction h with
    | rel x y h => exact wordPhase_eq_of_isFramedStep h 0
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih') ((framedEquiv m n).symm x)

theorem phase_ofRows (w : List (List Elementary)) (h : IsSliced w m n) :
    phase (ofRows w h) = wordPhase 0 w :=
  congrArg (Quotient.lift (s := framedSetoid m n) _ _)
    ((framedEquiv m n).symm_apply_apply (Quotient.mk _ ⟨w, h⟩))

/-- The phases of stacked tangles add. -/
theorem phase_comp (x : UndirectedTangle k m) (y : UndirectedTangle m n) :
    phase (comp x y) = phase y + phase x := by
  obtain ⟨w, h, rfl⟩ := exists_ofRows x
  obtain ⟨w', h', rfl⟩ := exists_ofRows y
  rw [comp_ofRows, phase_ofRows, phase_ofRows, phase_ofRows, wordPhase_append]

/-- Vertical strands have phase zero. -/
theorem phase_strands : phase (strands n) = 0 :=
  (congrArg phase (ofRows_nil n).symm).trans (phase_ofRows [] rfl)

end FurtherNotions.UndirectedTangle
