import Canon.Lemmas.Algebra.Homology.LeftResolutionExchange
import Canon.Lemmas.Algebra.Homology.Totalisation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SheafTensorOnSheaves
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian

/-!
# The augmentation of the derived tensor product with a relative bimodule

The induced resolutions augment to the modules they resolve, so `T ⊗^L` of a complex maps
naturally to the termwise tensor product. The map is a quasi-isomorphism on complexes in degrees
`≤ b` whose terms are acyclic for `T`, that is whose augmented resolutions stay exact after
tensoring with `T`.

## Main results

* `ClassicalLanglands.RelativeBimodule.tensorComplexAugmentation`
* `ClassicalLanglands.RelativeBimodule.quasiIso_tensorComplexAugmentation_app`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe u

section

variable {A : Type*} [Category* A] [Preadditive A] {B : Type*} [Category.{u} B] [Abelian B]
  [EnoughInjectives B]
  [∀ K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]

/-- A natural map equal to a totalised augmentation is a quasi-isomorphism on a complex in degrees
`≤ b` on whose terms the augmentation is one. -/
theorem HomologicalComplex₂.quasiIso_app_of_totalisationMap {Φ : A ⥤ CochainComplex B ℤ}
    [Φ.PreservesZeroMorphisms] {E : A ⥤ B} [E.PreservesZeroMorphisms]
    (a : Φ ⟶ E ⋙ HomologicalComplex.single B (ComplexShape.up ℤ) 0)
    {Ψ : CochainComplex A ℤ ⥤ CochainComplex B ℤ} (hΨ : Ψ = totalisation Φ)
    (ε : Ψ ⟶ E.mapHomologicalComplex (ComplexShape.up ℤ))
    (hε : HEq ε (totalisationMap a ≫ (totalisationSingleIso E).hom))
    (K : CochainComplex A ℤ) {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p))
    (h : ∀ p, QuasiIso (a.app (K.X p))) : QuasiIso (ε.app K) := by
  subst hΨ
  obtain rfl := eq_of_heq hε
  have := quasiIso_totalisationMap_app a K hK h
  rw [NatTrans.comp_app]
  infer_instance

end

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {k : Type u} [CommRing k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj)

/-- `T` applied to the resolution of a sheaf of modules by induced modules, in degrees `≤ 0`. -/
abbrev tensorResolution : SheafOfModules.{u} R ⥤ CochainComplex (SheafOfModules.{u} S) ℤ :=
  SheafOfModules.forget R ⋙ (inducedResolution α).chainComplexFunctor ⋙
    ComplexShape.embeddingDownNat.extendFunctor _ ⋙ T.sheafTensor.mapHomologicalComplex _

/-- `T` applied to the augmented resolution of a sheaf of modules. -/
def tensorResolutionAugmentation :
    tensorResolution α T ⟶
      T.sheafTensorOnSheaves ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0 :=
  Functor.whiskerLeft (SheafOfModules.forget R)
    ((inducedResolution α).mapAugmentation T.sheafTensor)

/-- The augmentation `T ⊗^L K ⟶ T ⊗ K`. -/
def tensorComplexAugmentation :
    tensorComplex α T ⟶ T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ) :=
  totalisationMap (tensorResolutionAugmentation α T) ≫
    (totalisationSingleIso T.sheafTensorOnSheaves).hom

/-- The augmentation is a quasi-isomorphism on a complex in degrees `≤ b` with acyclic terms. -/
theorem quasiIso_tensorComplexAugmentation_app (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p))
    (h : ∀ p, QuasiIso ((tensorResolutionAugmentation α T).app (K.X p))) :
    QuasiIso ((tensorComplexAugmentation α T).app K) := by
  have := SheafOfModules.isGrothendieckAbelian S
  exact quasiIso_app_of_totalisationMap (tensorResolutionAugmentation α T)
    (Ψ := tensorComplex α T) rfl (tensorComplexAugmentation α T) HEq.rfl K hK h

end ClassicalLanglands.RelativeBimodule
