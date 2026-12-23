import Canon.CobordismProgram.DomainWall.Proofs
import Canon.CobordismProgram.FreeBoundary.Proofs.Retract
import Canon.CobordismProgram.FreeBoundary.Statements

/-!
# The cobordism hypothesis with boundary conditions: proof

In every dimension the bordisms with free boundary are a retract of those with a domain wall once
the negative side is collapsed, so the theorem follows from the one with domain walls.

## Main results

* `CobordismProgram.cobordism_hypothesis_free_boundary_proved`: the theorem.
-/

open CategoryTheory HigherCat

noncomputable section

namespace CobordismProgram

/-- **The framed cobordism hypothesis with boundary conditions.**

Route: the source states this as an example of its hypothesis with singularities and derives it
there by adjoining one kind of singular stratum.  Departures: the theories with a domain wall
are classified first, by `cobordism_hypothesis_framed_domain_wall_proved`; a free boundary is
then a wall with nothing on one side (`freeBoundary_of_evalCrossing`): that side is framed
bordisms, so it is determined by its point (`Retract.isEquivFor_minusPointMap`, from
`HigherBord.cobordism_hypothesis_framed_proved`), and doubling makes the boundary a retract of
the wall (`Retract.isEquivFor_halfMap`).  That the functors form an ∞-groupoid is
`isEssentiallyConstant_symmMonoidalFun_freeBoundaryBord`, and the comparison with the fibre over
the unit is `Retract.isWeakEquivalence_ofFiber`. -/
theorem cobordism_hypothesis_free_boundary_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (freeBoundaryBord n) C) ∧
      IsWeakEquivalence (evalHalfInterval n C) ∧
        ∀ e : (C.obj (0 : ℕ)).Obj, IsWeakEquivalence (unitSourceArrows.ofFiber C e) :=
  freeBoundary_of_evalCrossing hC hD
    (cobordism_hypothesis_framed_domain_wall_proved n C hC hD).2

end CobordismProgram
