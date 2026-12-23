import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.CategoryTheory.Functor.DerivedExchange
import Canon.Lemmas.CategoryTheory.Functor.RightDeformation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComplexExchange

/-!
# The derived exchange map

Over a square of spaces with a map of bimodules, any right derived direct images `Rf_*`, `Rf'_*`,
the first computed on K-injective complexes, admit a natural map
`T ⊗^L Rf_* K ⟶ Rf'_* (T' ⊗^L K)`. For bimodules that are locally free from the right it is
invertible on complexes bounded above that are adapted to both direct images.

## Main results

* `ClassicalLanglands.RelativeBimodule.derivedTensorExchange`
* `ClassicalLanglands.RelativeBimodule.isIso_derivedTensorExchange_app_of_augmentation`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w₁ w₂ w₃ w₄ u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y X' Y' : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y} {g : Y' ⟶ Y}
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

local instance directImage_additive₀ : (SheafOfModules.pushforward.{u} φ).Additive where
  map_add := rfl

local instance directImage_additive₁ : (SheafOfModules.pushforward.{u} ψ).Additive where
  map_add := rfl

variable (φ) in
/-- Direct image of complexes of sheaves of modules, termwise. -/
abbrev complexDirectImage :
    CochainComplex (SheafOfModules.{u} R') ℤ ⥤ CochainComplex (SheafOfModules.{u} R) ℤ :=
  (SheafOfModules.pushforward.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} R')]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w₄} (SheafOfModules.{u} S')]
  {RF : DerivedCategory (SheafOfModules.{u} R') ⥤ DerivedCategory (SheafOfModules.{u} R)}
  (η : complexDirectImage φ ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
  {RF' : DerivedCategory (SheafOfModules.{u} S') ⥤ DerivedCategory (SheafOfModules.{u} S)}
  (η' : (SheafOfModules.pushforward.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF')
  (hη : ∀ I : CochainComplex (SheafOfModules.{u} R') ℤ, I.IsKInjective → IsIso (η.app I))

include hη

omit [HasDerivedCategory.{w₃} (SheafOfModules.{u} S)] in
/-- A direct image computed on K-injective complexes stays a derived functor after any functor
is applied. -/
theorem isRightDerivedFunctor_comp {E : Type*} [Category* E]
    (G : DerivedCategory (SheafOfModules.{u} R) ⥤ E) :
    (RF ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight η G ≫ (Functor.associator DerivedCategory.Q RF G).hom)
      (HomologicalComplex.quasiIso (SheafOfModules.{u} R') (ComplexShape.up ℤ)) := by
  have := SheafOfModules.isGrothendieckAbelian R'
  obtain ⟨ρ, a, h⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} R')
  exact Functor.isRightDerivedFunctor_whiskerRight_of_resolution a η G
    (fun K => (HomologicalComplex.mem_quasiIso_iff _).2 (h K).2.1)
    fun K => hη _ (h K).2.2.1

include hφ θ

/-- The exchange map `T ⊗^L Rf_* K ⟶ Rf'_* (T' ⊗^L K)`, natural in `K`. -/
def derivedTensorExchange : RF ⋙ derivedTensor α T ⟶ derivedTensor α' T' ⋙ RF' :=
  have := isRightDerivedFunctor_comp η hη (derivedTensor α T)
  Functor.derivedExchange (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) η η'
    (derivedTensorFactors α' T') (derivedTensorFactors α T) (tensorComplexExchange θ hφ)

/-- The exchange map is invertible on a complex adapted to both direct images at which the
augmentations are quasi-isomorphisms and the termwise exchange is invertible. -/
theorem isIso_derivedTensorExchange_app_of_augmentation
    (K : CochainComplex (SheafOfModules.{u} R') ℤ) [IsIso (η.app K)]
    [IsIso (η'.app ((T'.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))]
    (h₁ : QuasiIso ((tensorComplexAugmentation α' T').app K))
    (h₂ : QuasiIso ((tensorComplexAugmentation α T).app ((complexDirectImage φ).obj K)))
    (h₃ : ∀ p, IsIso ((exchangeOnSheaves θ).app (K.X p))) :
    IsIso ((derivedTensorExchange θ hφ η η' hη).app (DerivedCategory.Q.obj K)) := by
  have := isRightDerivedFunctor_comp η hη (derivedTensor α T)
  let ν : complexDirectImage φ ⋙ T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      T'.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (SheafOfModules.pushforward.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ) :=
    termwiseExchange (SheafOfModules.pushforward.{u} ψ) (exchangeOnSheaves θ)
  have : IsIso (ν.app K) := by
    have (p : ℤ) : IsIso ((ν.app K).f p) := h₃ p
    exact HomologicalComplex.Hom.isIso_of_components (ν.app K)
  have : IsIso (DerivedCategory.Q.map
      ((tensorComplexAugmentation α T).app ((complexDirectImage φ).obj K))) := inferInstance
  have : IsIso (DerivedCategory.Q.map ((tensorComplexAugmentation α' T').app K)) := inferInstance
  have key : ∀ {P : CochainComplex (SheafOfModules.{u} R') ℤ ⥤
        CochainComplex (SheafOfModules.{u} S') ℤ}
      {P₁ : CochainComplex (SheafOfModules.{u} R) ℤ ⥤ CochainComplex (SheafOfModules.{u} S) ℤ}
      (eP : DerivedCategory.Q ⋙ derivedTensor α' T' ≅ P ⋙ DerivedCategory.Q)
      (eP₁ : DerivedCategory.Q ⋙ derivedTensor α T ≅ P₁ ⋙ DerivedCategory.Q)
      (θ' : complexDirectImage φ ⋙ P₁ ⟶ P ⋙
        (SheafOfModules.pushforward.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ))
      (a : P ⟶ T'.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ))
      (a₁ : P₁ ⟶ T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ))
      (_ : θ' ≫ Functor.whiskerRight a _ = Functor.whiskerLeft _ a₁ ≫ ν)
      (_ : IsIso (DerivedCategory.Q.map (a.app K)))
      (_ : IsIso (DerivedCategory.Q.map (a₁.app ((complexDirectImage φ).obj K)))),
      IsIso ((Functor.derivedExchange (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) η η'
        eP eP₁ θ').app (DerivedCategory.Q.obj K)) :=
    fun eP eP₁ θ' a a₁ sq _ _ => Functor.isIso_derivedExchange_app_of_square
      (C := CochainComplex (SheafOfModules.{u} R') ℤ)
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) η η' eP eP₁ θ' a a₁ ν sq K
  exact key (derivedTensorFactors α' T') (derivedTensorFactors α T) (tensorComplexExchange θ hφ)
    (tensorComplexAugmentation α' T') (tensorComplexAugmentation α T)
    (tensorComplexExchange_augmentation θ hφ) ‹_› ‹_›

end ClassicalLanglands.RelativeBimodule
