import Canon.CategoryTheory.InfinityTwo.Seq

/-!
# Tests for the mapping ∞-categories of simplicial ∞-categories

* `bijective_vertices`: the objects of the mapping ∞-category from `X` to `Y` are the maps from `X`
  to `Y`.
-/

namespace AdditionalLemmas.SeqTests

universe u

open CategoryTheory Simplicial CategoryTheory.SimplicialObject

/-- The objects of the mapping ∞-category from `X` to `Y` are the maps from `X` to `Y`. -/
theorem bijective_vertices (X Y : SimplicialObject SSet.{u}) (hY : Y.IsJoyalReedyFibrant) :
    Function.Bijective fun f : X ⟶ Y =>
      (SSet.unitHomEquiv (innerMappingSpace X Y hY)
        (Enriched.FunctorCategory.homEquiv SSet.{u} f) : (innerMappingSpace X Y hY) _⦋0⦌) :=
  (SSet.unitHomEquiv _).bijective.comp (Enriched.FunctorCategory.homEquiv SSet.{u}).bijective

end AdditionalLemmas.SeqTests
