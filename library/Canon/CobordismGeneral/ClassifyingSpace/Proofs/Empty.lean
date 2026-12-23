import Canon.CobordismGeneral.ClassifyingSpace

/-!
# The empty bordism and the maps of Segal's category

The empty manifold is fixed by every map of Segal's category from `⟨1⟩` to itself, in particular
by the one through `⟨0⟩`, so it is the unit of disjoint union.

## Main results

* `CobordismGeneral.map_emptyFramedObject`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismGeneral

/-- A map of Segal's category from `⟨1⟩` to itself fixes the empty manifold. -/
theorem map_emptyFramedObject (n : ℕ) (f : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :
    (((PBordFrGamma n n).map f).app (op (zeroIndex n))).app (op ⦋0⦌) (emptyFramedObject n) =
      emptyFramedObject n :=
  StableStrTuple.empty_gamma _ _ _

end CobordismGeneral
