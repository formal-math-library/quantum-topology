import Canon.Lemmas.Algebra.Homology.DerivedCategory.DescendSquare
import Canon.Lemmas.Algebra.Homology.MapTotal
import Canon.Lemmas.Algebra.Homology.TotalisationDerived

/-!
# Derived totalisations in a square with exact functors

A natural isomorphism `r₀ ⋙ Φ ≅ Φ' ⋙ r₁` of complex-valued functors, with `r₀` and `r₁` exact and
`r₁` preserving coproducts, gives one of the derived totalisations.

## Main results

* `CochainComplex.descendSquareIso`
* `HomologicalComplex₂.totalisationSquare`
* `HomologicalComplex₂.derivedTotalisationSquareIso`
-/

noncomputable section

open CategoryTheory Limits ComplexShape

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasDerivedCategory.{w₃} C']
  [HasDerivedCategory.{w₄} D'] {r₀ : D ⥤ C} [r₀.Additive] [PreservesFiniteLimits r₀]
  [PreservesFiniteColimits r₀] {r₁ : D' ⥤ C'} [r₁.Additive] [PreservesFiniteLimits r₁]
  [PreservesFiniteColimits r₁] {M : CochainComplex C ℤ ⥤ CochainComplex C' ℤ} [MapsQuasiIsos M]
  {T : CochainComplex D ℤ ⥤ CochainComplex D' ℤ} [MapsQuasiIsos T]
  (e : r₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M ≅
    T ⋙ r₁.mapHomologicalComplex (ComplexShape.up ℤ))

/-- **Induced functors in a square that commutes up to isomorphism.** -/
def descendSquareIso :
    r₀.mapDerivedCategory ⋙ descend M ≅ descend T ⋙ r₁.mapDerivedCategory :=
  haveI : IsIso (descendSquare e.hom) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun L => ?_
    refine (NatTrans.isIso_app_iff_of_iso (descendSquare e.hom)
      (DerivedCategory.Q.objObjPreimageIso L)).1 ?_
    rw [descendSquare_app]
    infer_instance
  asIso (descendSquare e.hom)

end CochainComplex

namespace HomologicalComplex₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {A' : Type u₂} [Category.{v₂} A'] [Abelian A']
  {B : Type u₃} [Category.{v₃} B] [Abelian B] {B' : Type u₄} [Category.{v₄} B'] [Abelian B']
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {r₀ : A' ⥤ A} [r₀.Additive] {r₁ : B' ⥤ B} [r₁.Additive]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) r₁]
  {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {Φ' : A' ⥤ CochainComplex B' ℤ} [Φ'.Additive]
  (θ : r₀ ⋙ Φ ⟶ Φ' ⋙ r₁.mapHomologicalComplex (up ℤ))

/-- The square of totalisations. -/
def totalisationSquare :
    r₀.mapHomologicalComplex (up ℤ) ⋙ totalisation Φ ⟶
      totalisation Φ' ⋙ r₁.mapHomologicalComplex (up ℤ) :=
  ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Iso.refl (r₀ ⋙ Φ)) (up ℤ)) _).hom ≫
    totalisationMap θ ≫ (totalisationMapIso r₁ Φ').hom

instance isIso_totalisationSquare [IsIso θ] : IsIso (totalisationSquare θ) := by
  have : IsIso (totalisationMap θ) := (totalisationIso (asIso θ)).isIso_hom
  unfold totalisationSquare
  infer_instance

variable [PreservesFiniteLimits r₀] [PreservesFiniteColimits r₀] [PreservesFiniteLimits r₁]
  [PreservesFiniteColimits r₁] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} A']
  [HasDerivedCategory.{w₃} B] [HasDerivedCategory.{w₄} B']
  (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (totalisation Φ ⋙ DerivedCategory.Q))
  (h' : (HomologicalComplex.quasiIso A' (up ℤ)).IsInvertedBy (totalisation Φ' ⋙ DerivedCategory.Q))

/-- **Derived totalisations in a commutative square.** -/
def derivedTotalisationSquareIso [IsIso θ] :
    r₀.mapDerivedCategory ⋙ derivedTotalisation Φ h ≅
      derivedTotalisation Φ' h' ⋙ r₁.mapDerivedCategory :=
  haveI h₁ : CochainComplex.MapsQuasiIsos (totalisation Φ) := ⟨fun f hf =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1
      (h f ((HomologicalComplex.mem_quasiIso_iff _).2 hf))⟩
  haveI h₂ : CochainComplex.MapsQuasiIsos (totalisation Φ') := ⟨fun f hf =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1
      (h' f ((HomologicalComplex.mem_quasiIso_iff _).2 hf))⟩
  CochainComplex.descendSquareIso (r₀ := r₀) (r₁ := r₁) (asIso (totalisationSquare θ))

end HomologicalComplex₂

end
