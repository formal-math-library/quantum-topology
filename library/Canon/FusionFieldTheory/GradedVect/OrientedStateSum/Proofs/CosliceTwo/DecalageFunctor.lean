import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Levels

/-!
# The décalage at the unit, as a functor

The maps of décalages preserve identities and composites, so the décalage at the unit is a
functor of the target.

## Main definitions

* `FusionFieldTheory.Codiagonal.decalageFunctor`: the décalage, functorially in the target.
-/

open CategoryTheory HigherCat

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- The décalage at the unit, functorially in the target. -/
def decalageFunctor :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) where
  obj := decalage
  map := decalageMap
  map_id := decalageMap_id
  map_comp := decalageMap_comp

end FusionFieldTheory.Codiagonal
