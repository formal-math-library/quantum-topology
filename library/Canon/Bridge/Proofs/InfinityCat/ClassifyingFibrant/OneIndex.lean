import Canon.Bridge.Proofs.HigherCat.Completion.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.ClassifyingFibrant

/-!
# The classifying diagram as a space with one index

## Main results

* `InfinityCat.isInjectivelyFibrant_classifyingDiagram_oneIndex`: it is injectively fibrant.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

namespace InfinityCat

variable (S : SSet.{u}) [SSet.Quasicategory S]

variable {S} {U : SSet.{u}} {m : ℕ}

/-- As a space with one index the classifying diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_classifyingDiagram_oneIndex :
    Canon.IsInjectivelyFibrant
      ((Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op ⋙ classifyingDiagram S) :=
  Canon.SimplicialSpace.isInjectivelyFibrant_oneIndex isInjectivelyFibrant_classifyingDiagram

end InfinityCat
