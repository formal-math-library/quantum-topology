/-
Parts of a diagram that are built in a disc, crossing by crossing.
-/
import Canon.Lemmas.Diagram.Rim
import Mathlib.Data.Set.Card

/-!
# Sweeps of a diagram

A disc that grows over a diagram takes in its crossings one by one.  This file names the parts of a
diagram that are reached in this way by discs with a bounded number of arcs on the rim.

* `Diagram.PD.numOut D S`: the number of arcs that lead out of the set `S` of crossings.
* `Diagram.PD.IsSwept D m S`: the part `S` is built crossing by crossing, and at every step it is
  cut out by a disc with at most `m` arcs on its rim.
* `Diagram.PD.IsRim.length_eq`: every rim of `S` has `numOut D S` darts.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- The number of arcs that lead out of a set of crossings. -/
noncomputable def numOut (D : PD) (S : Set D.Crossing) : ℕ :=
  {d : D.Dart | d.1 ∈ S ∧ (D.edge d).1 ∉ S}.ncard

/-- The rim of a part has one dart for each arc that leads out of it. -/
theorem IsRim.length_eq {S : Set D.Crossing} {l : List D.Dart} (h : D.IsRim S l) :
    l.length = D.numOut S := by
  classical
  rw [numOut, ← List.toFinset_card_of_nodup h.nodup, ← Set.ncard_coe_finset]
  congr 1
  ext d
  simp [h.mem_iff]

/-- The part `S` of a diagram is swept by a disc with at most `m` arcs on its rim: the disc starts
with one crossing and takes in one crossing after the other, each of them joined to the part before,
and what is inside and what is outside stays connected. -/
inductive IsSwept (D : PD) (m : ℕ) : Set D.Crossing → Prop
  | single (c : D.Crossing) : IsSwept D m {c}
  | insert {S : Set D.Crossing} {c : D.Crossing} (h : IsSwept D m S) (hc : c ∉ S)
      (hi : ∃ i, (D.edge (c, i)).1 ∈ S) (hS : D.IsDiscPart (insert c S))
      (hm : D.numOut (insert c S) ≤ m) : IsSwept D m (insert c S)

/-- A swept part of a prime diagram is cut out by a disc. -/
theorem IsSwept.isDiscPart {m : ℕ} {S : Set D.Crossing} (h : D.IsSwept m S) (hD : D.IsPrime) :
    D.IsDiscPart S := by
  cases h with
  | single c => exact hD.isDiscPart_singleton c
  | insert _ _ _ hS _ => exact hS

end PD

end Diagram
