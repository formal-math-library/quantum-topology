import Canon.Lemmas.Algebra.Homology.TotalisationExchange
import Canon.Lemmas.ClassicalLanglands.SixOperations.ResolutionExchange

/-!
# The exchange map on complexes

Over a square of spaces with a map of bimodules there is a map
`T ⊗^L f_* K ⟶ f'_* (T' ⊗^L K)`, natural in the complex `K`, with direct images taken termwise.
Through the augmentations it lies over the termwise exchange map.

## Main results

* `ClassicalLanglands.RelativeBimodule.tensorComplexExchange`
* `ClassicalLanglands.RelativeBimodule.tensorComplexExchange_augmentation`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y X' Y' : TopCat.{u}} {k : Type u} [CommRing k] {f : X ⟶ Y} {g : Y' ⟶ Y}
  {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y') RingCat.{u}}
  {S' : Sheaf (Opens.grothendieckTopology X') RingCat.{u}}
  {φ : R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R'}
  {ψ : S ⟶ ((Opens.map f').sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y') (Opens.grothendieckTopology X')).obj S'}
  {w : f' ≫ g = g' ≫ f} {T : RelativeBimodule g S.obj R.obj}
  {T' : RelativeBimodule g' S'.obj R'.obj} (θ : SquareHom φ.hom ψ.hom w T T')
  {α : constRing Y k ⟶ R.obj} {α' : constRing X k ⟶ R'.obj}
  (hφ : ∀ (U : Opens Y) (c : k),
    (φ.hom.app (op U)).hom ((α.app (op U)).hom c) =
      (α'.app (op ((Opens.map f).obj U))).hom c)

local instance directImage_additive : (SheafOfModules.pushforward.{u} φ).Additive where
  map_add := rfl

local instance directImage_additive' : (SheafOfModules.pushforward.{u} ψ).Additive where
  map_add := rfl

/-- The exchange map of sheaves of modules, natural on sheaves. -/
def exchangeOnSheaves :
    SheafOfModules.pushforward.{u} φ ⋙ T.sheafTensorOnSheaves ⟶
      T'.sheafTensorOnSheaves ⋙ SheafOfModules.pushforward.{u} ψ where
  app M := (resolvedExchange θ).app M.val
  naturality _ _ a := (resolvedExchange θ).naturality a.val

include hφ

/-- The map `T ⊗^L f_* K ⟶ f'_* (T' ⊗^L K)`, natural in the complex `K`. -/
def tensorComplexExchange :
    (SheafOfModules.pushforward.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        totalisation (tensorResolution α T) ⟶
      totalisation (tensorResolution α' T') ⋙
        (SheafOfModules.pushforward.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ) :=
  totalisationExchange (SheafOfModules.pushforward.{u} ψ)
    (F := SheafOfModules.pushforward.{u} φ) (Φ := tensorResolution α T)
    (Φ' := tensorResolution α' T') (tensorResolutionExchange θ hφ)

/-- The exchange on complexes lies over the termwise exchange map. -/
theorem tensorComplexExchange_augmentation :
    tensorComplexExchange θ hφ ≫ Functor.whiskerRight (tensorComplexAugmentation α' T')
        ((SheafOfModules.pushforward.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ)) =
      Functor.whiskerLeft ((SheafOfModules.pushforward.{u} φ).mapHomologicalComplex _)
          (tensorComplexAugmentation α T) ≫
        termwiseExchange (SheafOfModules.pushforward.{u} ψ) (exchangeOnSheaves θ) :=
  totalisationExchange_whiskerRight_augmentation (SheafOfModules.pushforward.{u} ψ)
    (F := SheafOfModules.pushforward.{u} φ) (Φ := tensorResolution α T)
    (Φ' := tensorResolution α' T') (E := T.sheafTensorOnSheaves) (E' := T'.sheafTensorOnSheaves)
    (tensorResolutionExchange θ hφ) (exchangeOnSheaves θ) (tensorResolutionAugmentation α T)
    (tensorResolutionAugmentation α' T') fun M => tensorResolutionExchange_augmentation θ hφ M

end ClassicalLanglands.RelativeBimodule
