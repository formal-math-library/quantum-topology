import Canon.AlgebraicTopology.Spectrum.Symmetric.Homology
import Canon.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Adjunction.Additive


universe w v v' u u'

open CategoryTheory MonoidalCategory Opposite

namespace SymmetricSpectrum

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalClosed D]

abbrev spanierWhiteheadDual (X : D) : D := (ihom X).obj (𝟙_ D)

variable (D) in
abbrev spanierWhiteheadDualFunctor : Dᵒᵖ ⥤ D := (derivedFunctionSpectrum D).flip.obj (𝟙_ D)

noncomputable def dualEvaluation (X : D) : spanierWhiteheadDual X ⊗ X ⟶ 𝟙_ D :=
  derivedEvaluation X (𝟙_ D)

noncomputable def dualComparison (X Y : D) : Y ⊗ spanierWhiteheadDual X ⟶ (ihom X).obj Y :=
  (derivedFunctionSpectrumAdjunction X).homEquiv _ _
    ((α_ Y (spanierWhiteheadDual X) X).hom ≫ Y ◁ dualEvaluation X ≫ (ρ_ Y).hom)

def StronglyDualizable (X : D) : Prop :=
  ∀ Y : D, IsIso (dualComparison X Y)

def IsFinite (X : D) : Prop :=
  ∃ η : 𝟙_ D ⟶ X ⊗ spanierWhiteheadDual X,
    η ▷ X ≫ (α_ X (spanierWhiteheadDual X) X).hom ≫ X ◁ dualEvaluation X =
      (λ_ X).hom ≫ (ρ_ X).inv

variable (D) in
abbrev spanierWhiteheadDuality :
    (ObjectProperty.FullSubcategory (StronglyDualizable (D := D)))ᵒᵖ ⥤ D :=
  (ObjectProperty.ι _).op ⋙ spanierWhiteheadDualFunctor D

end SymmetricSpectrum

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C}
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]
  [Preadditive D] [MonoidalPreadditive D] {L : C ⥤ D} [L.IsLocalization S.stableEquivalence]

noncomputable def dualHomologyToCohomology (P : SpherePairingData S L) (E X : D) (k : ℤ)
    [(S.trueHomotopyLift L k).Additive] :
    (S.generalizedHomology L E k).obj (spanierWhiteheadDual X) →+
      (S.generalizedCohomology L E (-k)).obj (op X) :=
  (Preadditive.leftComp E (eqToHom (congrArg (S.sphereObj L) (neg_neg k)) ▷ X)).comp <|
    ((derivedFunctionSpectrumAdjunction X).homAddEquiv _ _).symm.toAddMonoidHom.comp <|
      (AddEquiv.mk' (P.evalEquiv k _) fun f g => by
        change (S.trueHomotopyLift L k).map (f + g) _ = _
        rw [Functor.map_add]; rfl).symm.toAddMonoidHom.comp
        ((S.trueHomotopyLift L k).map (dualComparison X E)).hom

end SymmetricSpectrum.HomotopySetting
