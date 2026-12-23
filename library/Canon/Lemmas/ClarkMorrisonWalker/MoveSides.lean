/-
The two tangles of a third Reidemeister move and the order of their crossings.
-/
import Canon.ClarkMorrisonWalker.MoveThree

/-!
# The sides of a third Reidemeister move

In one of the two tangles of a third move the lowest strand has the triangle to its left, in the
other one to its right.  Call a crossing high, middle or low when it is the one without the lowest,
the middle or the highest strand.  In the first of these tangles the crossings are numbered in the
order middle, low, high, in the second in the order low, middle, high.

## Main results

* `ClarkMorrisonWalker.Triangle.rMove_moveSide_and_order`
-/

open BarNatan Sum

namespace ClarkMorrisonWalker.Triangle

variable (h : Equiv.Perm (Fin 3)) (a b c : Bool)

/-- **The two tangles of a third Reidemeister move and the order of their crossings.**  The two
tangles differ by a third move.  If the lowest strand has the triangle, the region `6`, on its left,
so that it comes in under another strand at a dart where this region ends, then the crossing without
the strand of height `0`, `1` or `2` has the place `2`, `0` or `1`; otherwise it has the place `2`,
`1` or `0`. -/
theorem rMove_moveSide_and_order :
    OrientedTangleDiagram.RMove (moveSide h a b c false).1 (moveSide h a b c true).1 ∧
      ∀ (s : Bool) (k : Fin 3), (moveSide h a b c s).2 k =
        (if ∃ (j : Fin (moveSide h a b c s).1.numCrossings) (p : Fin 4),
            j.val + (h.symm 0).val ≠ 2 ∧
            decide (p.val % 2 = 1) = !(moveSide h a b c s).1.oddOver j ∧
            (moveSide h a b c s).1.start (inr ⟨j, p⟩) = false ∧
            ((moveSide h a b c s).1.region (inr ⟨j, p⟩)).val = 6
          then ![2, 0, 1] else ![2, 1, 0] : Fin 3 → Fin 3) (h (Fin.rev k)) :=
  ⟨.r3 h a b c, by revert h a b c; decide +kernel⟩

end ClarkMorrisonWalker.Triangle
