import Canon.HigherFusion.Ribbon.Directions
import Canon.Lemmas.HigherCat.HomSpaceDiscrete
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridSegal
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Reading

/-!
# The spaces of morphisms of the grid delooping are discrete

The levels `(1, 1, •)` of the grid delooping of a braided category are the classification
diagram of the category of grids with one step in both directions, whose spaces of arrows are
homotopically discrete.

## Main results

* `HigherFusion.isHomotopicallyDiscrete_homSpace_gridDelooping`: the spaces of morphisms.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

/-- **The spaces of morphisms of the grid delooping are homotopically discrete.** -/
theorem isHomotopicallyDiscrete_homSpace_gridDelooping
    (p q : NUpleSimplicialSpace.Obj ((firstDirection (gridDelooping E) ⦋1⦌).obj (op ⦋1⦌))) :
    IsHomotopicallyDiscrete (NUpleSimplicialSpace.homSpace
      ((firstDirection (gridDelooping E) ⦋1⦌).obj (op ⦋1⦌)) p q).core :=
  HigherCat.isHomotopicallyDiscrete_homSpace_of_isWeakEquivalence
    (gridLevelIso E ⦋1⦌ ⦋1⦌).hom (fun _ => kanComplex_isoNerve_obj _ _)
    (fun _ => kanComplex_gridDelooping E _) (fun _ => isWeakEquivalence_of_isIso _)
    (HigherCat.isHomotopicallyDiscrete_homSpace_ofSimplicial_isoNerve _) p q

end HigherFusion

end
