/-
Totalisations after exact functors.
-/
import Canon.Lemmas.Algebra.Homology.TotalisationTermwise

/-!
# Totalisations after exact functors

An exact functor applied termwise followed by a totalisation is the totalisation of the composite,
so where the composite resolves the identity the composite of derived functors is the identity.

## Main results

* `HomologicalComplex₂.totalisationPrecompIso`
* `HomologicalComplex₂.mapDerivedCategoryCompDerivedTotalisationIso`
-/

open CategoryTheory Limits ComplexShape

noncomputable section

namespace HomologicalComplex₂

variable {A : Type*} [Category A] [Abelian A] {A' : Type*} [Category A'] [Abelian A']
  (F : A ⥤ A') [F.Additive]

/-- A termwise functor followed by a totalisation is the totalisation of the composite. -/
def totalisationPrecompIso {B : Type*} [Category B] [Abelian B]
    [∀ L : HomologicalComplex₂ B (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
    (Φ : A' ⥤ CochainComplex B ℤ) [Φ.Additive] :
    F.mapHomologicalComplex (up ℤ) ⋙ totalisation Φ ≅ totalisation (F ⋙ Φ) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- Two termwise exact functors followed by a derived totalisation lift the totalisation of the
composite. -/
@[implicit_reducible]
def mapMapDerivedTotalisationLifting {A'' : Type*} [Category A''] [Abelian A'']
    {B : Type*} [Category B] [Abelian B]
    [∀ L : HomologicalComplex₂ B (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (F' : A' ⥤ A'') [F'.Additive]
    [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    (Φ : A'' ⥤ CochainComplex B ℤ) [Φ.Additive] [HasDerivedCategory A] [HasDerivedCategory A']
    [HasDerivedCategory A''] [HasDerivedCategory B]
    (h : (HomologicalComplex.quasiIso A'' (up ℤ)).IsInvertedBy
      (totalisation Φ ⋙ DerivedCategory.Q)) :
    Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ))
      (totalisation ((F ⋙ F') ⋙ Φ) ⋙ DerivedCategory.Q)
      ((F.mapDerivedCategory ⋙ F'.mapDerivedCategory) ⋙ derivedTotalisation Φ h) :=
  ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ F'.mapDerivedCategoryFactors ≪≫
        (Functor.associator _ _ _).symm) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (derivedTotalisationFactors Φ h) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (totalisationPrecompIso (F ⋙ F') Φ) DerivedCategory.Q⟩

variable {F} [∀ L : HomologicalComplex₂ A (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  {Φ : A' ⥤ CochainComplex A ℤ} [Φ.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [HasDerivedCategory A]
  [HasDerivedCategory A']
  (h : (HomologicalComplex.quasiIso A' (up ℤ)).IsInvertedBy (totalisation Φ ⋙ DerivedCategory.Q))
  (τ : F ⋙ Φ ⟶ 𝟭 A ⋙ HomologicalComplex.single A (up ℤ) 0)
  (hτ : ∀ L, QuasiIso ((totalisationMap τ).app L))

/-- **An exact functor followed by a derived totalisation is the identity** if the composite
resolves the identity. -/
def mapDerivedCategoryCompDerivedTotalisationIso :
    F.mapDerivedCategory ⋙ derivedTotalisation Φ h ≅ 𝟭 (DerivedCategory A) :=
  have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ))
      (totalisation (F ⋙ Φ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ derivedTotalisation Φ h) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (derivedTotalisationFactors Φ h) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (totalisationPrecompIso F Φ) DerivedCategory.Q⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ))
    (totalisation (F ⋙ Φ) ⋙ DerivedCategory.Q) DerivedCategory.Q _ _
    (qTotalisationIsoMap (𝟭 A) τ hτ ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso A (up ℤ)) DerivedCategory.Q ≪≫
      Functor.leftUnitor _)

end HomologicalComplex₂

end
