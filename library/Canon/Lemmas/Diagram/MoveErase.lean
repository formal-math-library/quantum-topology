/-
Erasing crossings of a combinatorial link diagram: the arcs after strands are pulled straight.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.Erase
import Canon.Lemmas.Diagram.StrandCount

/-!
# Pulling strands straight through crossings

The first and second Reidemeister moves on diagram codes (`Canon.Diagram.Reidemeister`) erase
crossings: the strands through the erased crossings are pulled straight, which is recorded by the
pairing `Diagram.PD.straightened` of the darts, built by cutting pairs out of the arc pairing with
`Diagram.detach`.  The counting is done in `Canon.Lemmas.Diagram.StrandCount`, for any functions
that satisfy the defining equations; this file applies it to the functions of the moves.

## Main results

* `Diagram.PD.isStraightening`: `Diagram.detach`, `Diagram.PD.straightened` and
  `Diagram.PD.closedStrands` satisfy the equations of `Diagram.PD.IsStraightening`.
* `Diagram.PD.straightened_involutive`, `Diagram.PD.straightened_fst_not_mem`: the arcs after
  strands are pulled straight pair the darts, and the darts at the crossings that are kept are
  paired among themselves (`Diagram.PD.straightened_ne` and `Diagram.PD.straightened_of_mem` of
  `Canon.Lemmas.Diagram.Erase` give the rest: no dart is paired with itself, and at an erased
  crossing the two ends of each strand are paired).
-/

open Equiv

namespace Diagram

/-- Cutting out a pair that is already a pair changes nothing. -/
theorem detach_eq_self {α : Type*} [DecidableEq α] {e : α → α} (he : ∀ x, e (e x) = x) {a b : α}
    (h : e a = b) : detach e a b = e :=
  swap_conj_eq_self he h

namespace PD

variable (D : PD)

/-- The cutting of pairs, the arcs with strands pulled straight and the count of the strands that
close up satisfy the equations that determine them. -/
theorem isStraightening : D.IsStraightening detach D.straightened D.closedStrands :=
  ⟨fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- The arcs of a diagram with some strands pulled straight pair the darts. -/
theorem straightened_involutive (cs : List D.Crossing) :
    Function.Involutive (D.straightened cs) :=
  D.straightened_straightened cs

/-- Pulling strands straight pairs the darts at the other crossings among themselves. -/
theorem straightened_fst_not_mem {cs : List D.Crossing} {d : D.Dart} (hd : d.1 ∉ cs) :
    (D.straightened cs d).1 ∉ cs :=
  D.isStraightening.fst_not_mem hd

end PD

end Diagram
