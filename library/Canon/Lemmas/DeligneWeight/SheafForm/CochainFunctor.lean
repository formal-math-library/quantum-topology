/-
The derived sections of the singular cochains as a functor of a continuous map.
-/
import Canon.Lemmas.DeligneWeight.SheafForm.SectionsPullBack
import Canon.Lemmas.DeligneWeight.Total.MapFunctor
import Canon.Lemmas.DeligneWeight.Comparison.DirectImage

/-!
# The derived sections of the singular cochains

The presheaves of singular cochains of a space `U` have pull-backs along continuous maps.  So their
derived sections are a functor from continuous maps `j : U → X` to complexes with local conditions
on `X`.  They also compute `R j_* ℚ`, and both the singular cochains of `U` and the direct image of
Godement's resolution of `ℚ` map to them.

## Main definitions

* `FurtherNotions.DeligneWeight.cochainFunctor`: the functor.
-/

open AlgebraicTopology ComparisonTheorems.DeligneWeight CategoryTheory FarTopology.CochainSheaf Opposite
  TopCat.Presheaf TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {U'' U' U : TopCat.{0}}

/-- The pull-back of the presheaves of singular cochains along a continuous map. -/
def cochainPullback (f : U' ⟶ U) (q : ℕ) :
    cochainPresheaf ℚ U q ⟶ f _* cochainPresheaf ℚ U' q where
  app V := ModuleCat.ofHom (singularCochainMap ℚ ℚ q (f.hom.restrictPreimage V.unop))
  naturality _ _ _ := rfl

/-- The pull-backs commute with the coboundaries. -/
theorem cochainPresheafD_comp_cochainPullback (f : U' ⟶ U) (q : ℕ) :
    cochainPresheafD ℚ U q ≫ cochainPullback f (q + 1) =
      cochainPullback f q ≫ (pushforward _ f).map (cochainPresheafD ℚ U' q) :=
  NatTrans.ext <| funext fun V => ModuleCat.hom_ext <| LinearMap.ext fun a =>
    singularCochainMap_singularCoboundary ℚ ℚ q (f.hom.restrictPreimage V.unop) a

/-- The **derived sections of the singular cochains** of the source of a continuous map, with their
canonical truncations, as a complex with local conditions on the target. -/
def cochainFunctor : MapFunctor.{0} where
  obj j := ((derivedSections (cochainPresheafD ℚ j.left) (cochainPresheafD_comp j.left)
    coarseSteps).pushforward j.hom).truncate
  map f := ((derivedPullBack (cochainPullback f.left) (cochainPresheafD_comp_cochainPullback f.left)
    (cochainPresheafD_comp _) (cochainPresheafD_comp _) coarseSteps).pushforward fun y =>
      (congrArg (fun h => h y) f.w).symm).truncate
  map_comp g f a := funext fun b => funext fun q =>
    pullSection_comp (ψ := cochainPullback f.left) (χ := cochainPullback g.left) (fun _ => rfl)
      (b + 1) q (a b q)

end FurtherNotions.DeligneWeight

end
