import Canon.Bridge.Proofs.InfinityCat.SelfModule.ArrowsEnd
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Segal

/-!
# A symmetric monoidal infinity-category is a module over itself

See more: Lurie, *Higher algebra*, Section 4.5.1.

## Main results

* `InfinityCat.selfModule.isCommutativeModule`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **A symmetric monoidal infinity-category is a module over itself.** -/
theorem selfModule.isCommutativeModule (hq : IsSymmetricMonoidal q) :
    IsCommutativeModule q (selfModule.toBase q) (selfModule.toAlgebra q) := by
  have hc := hq.isCoCartesianFibration
  refine ⟨hq, selfModule.toAlgebra_comp q, ?_,
    TransformationArrows.isCoCartesianFibration_toBase (α := MarkedFin.forgetMarked) hc,
    fun e he => selfModule.isCoCartesianEdge_toAlgebra hc he, selfModule.segal hq⟩
  exact TransformationArrows.isIsofibration_finish (α := MarkedFin.forgetMarked) hc

end InfinityCat
