/-
Long virtual knots are not determined by their closures.
-/
import Canon.GaussDiagram.BasedRealizable
import Canon.GaussDiagram.Formula.Witnesses.SecondOrder
import Canon.Virtual.VirtualKnot

/-!
# Long virtual knots and virtual knots

For classical knots the theories of long knots and of knots on a circle agree.  The source remarks
that this fails for virtual knots.  Here is an example: two crossed arrows of opposite signs, whose
heads are neighbours on the line and whose tails are the first and the last point.  On the circle
the tails are neighbours as well and the two arrows cancel; on the line the basepoint lies between
them, and no moves remove the arrows.

## Main results

* `Checks.LongVirtualKnots.exists_ne_of_closure_eq`: two different long virtual knots with the same
  closure.
-/

namespace Checks.LongVirtualKnots

open BasedGaussDiagram

/-- The positive arrow from the point `0` to the point `2`, crossed by the negative arrow from the
point `3` to the point `1`. -/
def crossedPair : BasedGaussDiagram where
  arrows := 2
  partner := ![2, 3, 0, 1]
  isHead := ![false, true, true, false]
  sign := ![1, -1, 1, -1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- The Gauss diagram on the circle from which the crossed pair is cut. -/
def closedPair : GaussDiagramB 1 :=
  ⟨2, fun _ => ↑[((0 : Fin 2), false), (1, true), (0, true), (1, false)], by decide, by decide,
    ![1, -1]⟩

/-- The Gauss diagram on the circle without arrows. -/
def closedEmpty : GaussDiagramB 1 :=
  ⟨0, fun _ => ↑([] : List (Fin 0 × Bool)), by decide, by decide, Fin.elim0⟩

/-- **The theories differ**: two different long virtual knots can have the same closure. -/
theorem exists_ne_of_closure_eq :
    ∃ (D D' : BasedGaussDiagram) (G G' : GaussDiagramB 1), D.IsCutOf G ∧ D'.IsCutOf G' ∧
      Virtual.VirtualKnot.ofDiagram G = Virtual.VirtualKnot.ofDiagram G' ∧
      Virtual.VirtualLongKnot.ofDiagram D ≠ Virtual.VirtualLongKnot.ofDiagram D' := by
  refine ⟨Tests.empty, crossedPair, closedEmpty, closedPair, ⟨Fin.elim0, rfl, fun i => i.elim0⟩,
    ⟨![((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false)], rfl,
      fun i => ?_⟩, Quot.sound ?_, fun h => ?_⟩
  · change Fin 4 at i
    fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  · exact .rel _ _ (by decide +kernel)
  · have h' := congrArg Virtual.VirtualLongKnot.crossedInvariant h
    rw [Virtual.VirtualLongKnot.crossedInvariant_ofDiagram,
      Virtual.VirtualLongKnot.crossedInvariant_ofDiagram] at h'
    revert h'
    decide

end Checks.LongVirtualKnots
