import Canon.CobordismProgram.DomainWall.Proofs.DimensionTwo
import Canon.CobordismProgram.FreeBoundary.Proofs.Retract
import Canon.CobordismProgram.FreeBoundary.Statements

/-!
# The cobordism hypothesis with boundary conditions in dimension two: proof

The surfaces with free boundary are a retract of those with a domain wall once the negative side
is collapsed, so the theorem follows from the one with domain walls in dimension two.

## Main results

* `CobordismProgram.cobordism_hypothesis_free_boundary_two_proved`: the theorem.
-/

open CategoryTheory HigherCat

noncomputable section

namespace CobordismProgram

/-- **The framed cobordism hypothesis with boundary conditions in dimension two.**

Route: the source states this as a case of its hypothesis with singularities and derives it
there by adjoining one kind of singular stratum.  Departures: the theories with a domain wall
are classified first, by `Wall.cobordism_hypothesis_framed_domain_wall_dimension_two`; a free
boundary is then a wall with nothing on one side, which is
`isWeakEquivalence_evalHalfInterval_of_evalCrossing`: that side is framed bordisms, so it is
determined by its point (`Retract.isEquivFor_minusPointMap`, from
`HigherBord.cobordism_hypothesis_framed_proved`), and doubling makes the boundary a retract of
the wall (`Retract.isEquivFor_halfMap`).  That the functors form an ∞-groupoid is
`isEssentiallyConstant_symmMonoidalFun_freeBoundaryBord`, and the comparison with the fibre over
the unit is `Retract.isWeakEquivalence_ofFiber`. -/
theorem cobordism_hypothesis_free_boundary_two_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (freeBoundaryBord 1) C) ∧
      IsWeakEquivalence (evalHalfInterval 1 C) ∧
        ∀ e : (C.obj (0 : ℕ)).Obj, IsWeakEquivalence (unitSourceArrows.ofFiber (n := 1) C e) :=
  freeBoundary_of_evalCrossing hC hD
    (Wall.cobordism_hypothesis_framed_domain_wall_dimension_two hC hD).2

end CobordismProgram
