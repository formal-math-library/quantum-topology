import Canon.CobordismSingularities.Structured.LoopTheories
import Canon.CobordismSingularities.Structured.Proofs.Looping.Evaluation

/-!
# Theories with values in a looping are objects and arrows out of the unit

For a target with duals, evaluation at the framed point identifies the framed theories with values
in the looping with its objects, and evaluation at the half-interval those with free boundary with
its arrows out of the unit.

## Main results

* `CobordismSingularities.Looping.isWeakEquivalence_evalLoopPoint`
* `CobordismSingularities.Looping.isWeakEquivalence_evalLoopHalfInterval`
-/

open CategoryTheory HigherCat HigherBord CobordismLow.Local

noncomputable section

namespace CobordismSingularities.Looping

variable {n : ℕ} (k d : ℕ) (e : k + (d + 1) = n) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Framed theories with values in the looping are its objects**, for targets with duals. -/
theorem isWeakEquivalence_evalLoopPoint (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    HigherCat.IsWeakEquivalence (evalLoopPoint k d e C) :=
  isWeakEquivalence_precomp_cubeProductCell_framedBlockMod e hC hD

/-- **Theories with free boundary and values in the looping are its arrows out of the unit**, for
targets with duals. -/
theorem isWeakEquivalence_evalLoopHalfInterval (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) : HigherCat.IsWeakEquivalence (evalLoopHalfInterval k d e C) :=
  isWeakEquivalence_precomp_cubeProductUnitCell_halfIntervalEndMod e hC hD _

end CobordismSingularities.Looping
