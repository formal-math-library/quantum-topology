import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.UniversalDeformation
import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Connected
import Canon.AlgebraicGeometry.Spectral.FormalGroup.Orientation
import Canon.AlgebraicTopology.Chromatic.Height
import Canon.AlgebraicTopology.Chromatic.KnLocal
import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.Corepresented
import Mathlib.CategoryTheory.Localization.Bousfield

universe u

open CategoryTheory MonoidalCategory Limits Pretriangulated

noncomputable section

namespace EInfinityRingSpace

open ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}

/-- The spaces `Pre(X_A)` of preorientations of a pointed formal hyperplane `X` over the connective
`E∞`-algebras `A` over `R`, as a functor of `A`: a map `f : A → B` sends `e` to `f_*e`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 4.3.6, p. 181.
Catalogue: ht-def-orientation-classifier-of-a-formal-hyperplane-orientation-cl. -/
def HyperplaneFunctions.preorientations {X : PointedFormalHyperplaneCat R₀}
    (O : HyperplaneFunctions X) : Under R ⥤ TopCat.{u} where
  obj A := TopCat.of (O.Preorientation A)
  map f := TopCat.ofHom ⟨fun e => e.push f,
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end EInfinityRingSpace

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [HasShift 𝒞 ℤ] [MonoidalCategory 𝒞]
  {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟]
  [HasShift 𝒟 ℤ] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟]
  {P : Operad.EInfinityPair.{u}} {U : 𝒟 ⥤ 𝒞} [U.LaxMonoidal]
