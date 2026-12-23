import Canon.CobordismProgram.FreeBoundary.Proofs.Constancy
import Canon.CobordismProgram.Retract.Proofs.Formal.HalfInterval
import Canon.CobordismProgram.Retract.Proofs.Formal.Retract
import Canon.CobordismProgram.Retract.Proofs.Minus.Point

/-!
# Free boundaries from domain walls

The bordisms with free boundary are, up to the collapse of the negative side, a retract of those
with a wall, by the double and the positive part.  So if evaluation at the crossing interval is a
weak equivalence for a target with duals, so is evaluation at the half-interval.

## Main results

* `CobordismProgram.isWeakEquivalence_evalHalfInterval_of_evalCrossing`
* `CobordismProgram.freeBoundary_of_evalCrossing`: the three conclusions about free boundaries.
-/

open CategoryTheory Simplicial HigherCat HigherBord CobordismLow

noncomputable section

namespace CobordismProgram

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- Evaluation at the half-interval is a weak equivalence if evaluation at the crossing is. -/
theorem isWeakEquivalence_evalHalfInterval_of_evalCrossing (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) (h : IsWeakEquivalence (PBordFrWallGamma.evalCrossing n C)) :
    IsWeakEquivalence (evalHalfInterval n C) :=
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  Retract.isWeakEquivalence_evalHalfInterval_of_isEquivFor hT (Retract.inl_arrowMap _)
    (Retract.inr_arrowMap _) (Retract.isEquivFor_halfMap hT
      (Retract.isEquivFor_crossingMap hC h) (Retract.isEquivFor_minusPointMap hC hD))

/-- The cobordism hypothesis with free boundary follows from the one with a domain wall. -/
theorem freeBoundary_of_evalCrossing (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) (h : IsWeakEquivalence (PBordFrWallGamma.evalCrossing n C)) :
    IsEssentiallyConstant (symmMonoidalFun (freeBoundaryBord n) C) ∧
      IsWeakEquivalence (evalHalfInterval n C) ∧
        ∀ e : (C.obj (0 : ℕ)).Obj, IsWeakEquivalence (unitSourceArrows.ofFiber C e) :=
  ⟨isEssentiallyConstant_symmMonoidalFun_freeBoundaryBord n C hC,
    isWeakEquivalence_evalHalfInterval_of_evalCrossing hC hD h,
    Retract.isWeakEquivalence_ofFiber hC⟩

end CobordismProgram
