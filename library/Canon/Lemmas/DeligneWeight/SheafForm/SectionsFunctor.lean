/-
The sections of the direct image of Godement's resolution as a functor of the continuous map.
-/
import Canon.Lemmas.DeligneWeight.SheafForm.DerivedFunctor

/-!
# The sections of the direct image of Godement's resolution

The terms of the complex `R j_* ℚ` are flabby, so its global sections compute `RΓ(X, R j_* ℚ)`, also
near the points of `X` and with the canonical truncations.

## Main definitions

* `FurtherNotions.DeligneWeight.sectionsFunctor`: the functor `j ↦ Γ(X, R j_* ℚ)` with its canonical
  truncations.
* `FurtherNotions.DeligneWeight.sectionsToDerived`: the natural map to `RΓ(X, R j_* ℚ)`.

## Main results

* `FurtherNotions.DeligneWeight.isLocalQuasiIso_sectionsToDerived`
-/

open CategoryTheory

noncomputable section

namespace FurtherNotions.DeligneWeight

/-- The functor that gives the complex of the global sections of `R j_* ℚ` for a continuous map `j`,
with its canonical truncations. -/
def sectionsFunctor : MapFunctor.{0} where
  obj j := (globalSections (derivedImageCoboundary j) (derivedImageCoboundary_comp j)
    coarseSteps).truncate
  map f := (sectionsPullBack (derivedImageMap f) (derivedImageCoboundary_comp_derivedImageMap f)
    (derivedImageCoboundary_comp _) (derivedImageCoboundary_comp _) coarseSteps).truncate
  map_comp g f a := funext fun q => pullSection_comp (derivedImageMap_comp g f) 0 q (a q)

/-- The natural map from the global sections to the derived sections. -/
def sectionsToDerived : sectionsFunctor.Hom derivedFunctor where
  app j := toDerivedTruncation (derivedImageCoboundary_comp j)
  app_map f a := toDerivedSections_sectionsPullBack (derivedImageMap f)
    (derivedImageCoboundary_comp_derivedImageMap f) _ _ canonicalSteps a

/-- The global sections of `R j_* ℚ` are locally quasi-isomorphic to its derived sections, with the
canonical truncations. -/
theorem isLocalQuasiIso_sectionsToDerived (j : Arrow TopCat.{0}) (m : ℤ) :
    (sectionsToDerived.app j).IsLocalQuasiIso m :=
  isLocalQuasiIso_toDerivedTruncation _ (fun _ _ => surjective_germAt_pushforward j.hom _) m

end FurtherNotions.DeligneWeight

end
