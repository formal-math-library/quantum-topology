import Canon.CobordismSingularities.Proofs.Looping.Comparison
import Canon.CobordismSingularities.Proofs.Looping.DualsCells
import Canon.CobordismSingularities.Proofs.Looping.DualsObjects
import Canon.CobordismSingularities.Proofs.Looping.Target

/-!
# The looped target of a target with duals is one

The looped target of a symmetric monoidal complete target is again one, as it is the looping at
`⟨1⟩`.  When the target has duals in `d + 2` directions so has the looped one: its objects have
duals because the 1-morphisms of the target have adjoints, and its `j`-morphisms adjoints because
the `(j+1)`-morphisms have them.

## Main results

* `CobordismSingularities.Looping.isSymmetricMonoidalComplete_loopTarget`
* `CobordismSingularities.Looping.hasDuals_loopTarget`
-/

open CategoryTheory Opposite HigherCat CobordismLow

noncomputable section

namespace CobordismSingularities.Looping

variable {d : ℕ}

/-- The comparison of the looped target with the looping is a weak equivalence at `⟨1⟩`. -/
theorem isWeakEquivalence_loopTargetToLoopCells_one
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)} (hC : IsSymmetricMonoidalComplete C)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((loopTargetToLoopCells C).app (1 : ℕ)).app K) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_loopRanToLoopCells_app K.unop
      (Local.isTarget_of_isSymmetricMonoidalComplete hC))

/-- **The looped target is symmetric monoidal complete.** -/
theorem isSymmetricMonoidalComplete_loopTarget
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)} (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (loopTarget C) :=
  isSymmetricMonoidalComplete_loopTarget_of_one hC
    (isWeakEquivalence_loopTargetToLoopCells_one hC)

/-- **The looped target has duals.** -/
theorem hasDuals_loopTarget {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 2)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) : HasDuals (loopTarget C) :=
  ⟨admitsAdjoints_deloopingSpace_loopTarget hC (hD.2 1 Nat.one_pos (Nat.succ_lt_succ d.succ_pos))
      (isSymmetricMonoidalComplete_loopTarget hC).1
      fun K => isWeakEquivalence_loopTargetToLoopCells_one hC (op K),
    hasAdjoints_loopTarget_of_comparison hC hD.2 (isWeakEquivalence_loopTargetToLoopCells_one hC)⟩

end CobordismSingularities.Looping
