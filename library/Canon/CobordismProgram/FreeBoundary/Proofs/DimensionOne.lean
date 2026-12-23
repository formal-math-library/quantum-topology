import Canon.CobordismProgram.FreeBoundary.Proofs.Retract
import Canon.CobordismProgram.FreeBoundary.Statements
import Canon.CobordismProgram.Wall.Proofs.Line.Evaluation

/-!
# The cobordism hypothesis with boundary conditions in dimension one: proof

The one-dimensional bordisms with free boundary are a retract of those with a domain wall once
the negative side is collapsed, so the theorem follows from evaluation at the crossing in
dimension one.

## Main results

* `CobordismProgram.cobordism_hypothesis_free_boundary_one_proved`: the theorem.
-/

open CategoryTheory HigherCat

noncomputable section

namespace CobordismProgram

/-- **The framed cobordism hypothesis with boundary conditions in dimension one.**

Route: the source states this as a case of its hypothesis with singularities and derives it there
from the cobordism hypothesis by adjoining one kind of singular stratum.  Here too it rests on
`HigherBord.cobordism_hypothesis_framed_proved`.  Departures: the theories with a domain wall are
classified first, by `Line.isWeakEquivalence_evalCrossing`: time is made to increase along the
frame at the wall, the curves off the wall add nothing by the framed theorem, and the rest are
strands labelled by classes, which are points.  A free boundary is then a wall with nothing on
one side (`freeBoundary_of_evalCrossing`): that side is framed bordisms, so it is determined by
its point (`Retract.isEquivFor_minusPointMap`), and doubling makes the boundary a retract of the
wall (`Retract.isEquivFor_halfMap`).  That the functors form an ∞-groupoid is
`isEssentiallyConstant_symmMonoidalFun_freeBoundaryBord`, and the comparison with the fibre over
the unit is `Retract.isWeakEquivalence_ofFiber`. -/
theorem cobordism_hypothesis_free_boundary_one_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (freeBoundaryBord 0) C) ∧
      IsWeakEquivalence (evalHalfInterval 0 C) ∧
        ∀ e : (C.obj (0 : ℕ)).Obj, IsWeakEquivalence (unitSourceArrows.ofFiber (n := 0) C e) :=
  freeBoundary_of_evalCrossing hC hD (Line.isWeakEquivalence_evalCrossing hC hD)

end CobordismProgram
