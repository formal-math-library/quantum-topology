import Canon.Knot.ZeroSurgeryOfLift
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses.Basic
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# First homology classes of closed curves

The chain of one turn along a closed curve has the class to which the curve carries the generator
of the first integral homology of the circle.

## Main results

* `SingularHomology.integralH1.chainClass_circleSimplex`: the class of a curve read on chains.
-/

open CategoryTheory AlgebraicTopology FundamentalGroup

noncomputable section

namespace SingularHomology

namespace integralH1

variable {X : Type} [TopologicalSpace X]

/-- The chain of one turn along a closed curve has the class to which the curve carries the
generator. -/
theorem chainClass_circleSimplex (γ : C(Circle, X)) :
    Knot.IsZeroSurgeryOfLift.chainClass
        (Finsupp.single (Knot.IsZeroSurgeryOfLift.circleSimplex γ) 1) =
      map γ circleGenerator := by
  rw [map_circleGenerator, ← cycleClass_loopChain (c := γ) ⟨Path.refl _, ?_⟩]
  · rfl
  · exact fundamentalGroupMulEquivOfPath_refl _

end integralH1

end SingularHomology
