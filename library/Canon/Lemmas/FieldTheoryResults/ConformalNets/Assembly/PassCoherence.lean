/-
The coherence of the identity passes at cells.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskeredCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassComposite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassCompositeRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassWhisker
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassWhiskerLeft

/-!
# The identity passes at cells

For the choices, the passes at vacuum sectors are given by the units, those at vertical composites
are made of two passes, and they respect whiskers on the other side, for every value of vertical
composition on the isomorphisms that enter.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.leftPass_vacuum`,
  `FieldTheoryResults.ConformalNets.Choices.rightPass_vacuum`: [D3-18] and its variant.
* `FieldTheoryResults.ConformalNets.Choices.leftPass_vertical`,
  `FieldTheoryResults.ConformalNets.Choices.rightPass_vertical`: [D3-19] and its variant.
* `FieldTheoryResults.ConformalNets.Choices.leftPass_whiskerRight`,
  `FieldTheoryResults.ConformalNets.Choices.rightPass_whiskerLeft`: [D3-22] and its variant.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)
open Operations (dewhiskerRight dewhiskerLeft)

namespace Choices

variable (K : Choices) {A B C : FiniteNet}

/-- **[D3-18]: the left pass at a vacuum sector is given by the units.** -/
theorem leftPass_vacuum (D : Defect A B) {b t} (hb : K.op.IsBottomUnit (K.op.leftUnit D) b)
    (ht : K.op.IsTopUnit (K.op.leftUnit D) t)
    {k : SectorHom ⟨A, B, K.op.comp (Defect.identity A) D, D,
        K.op.vertical (K.op.whiskerLeft (Defect.identity A) (K.op.vacuum D)) (K.op.leftUnit D)⟩
      ⟨A, B, K.op.comp (Defect.identity A) D, D,
        K.op.vertical (K.op.vacuum (K.op.comp (Defect.identity A) D)) (K.op.leftUnit D)⟩}
    (hku : upperFunctor.map k = 𝟙 (⟨A, B, K.op.comp (Defect.identity A) D⟩ : DefectObj))
    (hkl : lowerFunctor.map k = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hk : K.op.IsVerticalValue
      (Operations.expansionLeft (K.presentation (Defect.identity A) D)).hom
      (SectorHom.id ⟨A, B, K.op.comp (Defect.identity A) D, D, K.op.leftUnit D⟩) k.toCLM) :
    (K.leftPassIso (K.op.vacuum D)).hom ≫ b.hom = k ≫ t.hom :=
  (K.leftPassIso_spec (K.op.vacuum D)).comp_bottomUnit K.leftConversion.isGapCollapse_collapse
    K.leftConversion.collapse_id K.leftConversion.collapse_id (K.isGapUnit A) K.isLeftPassTwist
    hb ht hku hkl hk

/-- **[D3-18], the variant: the right pass at a vacuum sector is given by the units.** -/
theorem rightPass_vacuum (D : Defect A B) {b t} (hb : K.op.IsBottomUnit (K.op.rightUnit D) b)
    (ht : K.op.IsTopUnit (K.op.rightUnit D) t)
    {k : SectorHom ⟨A, B, K.op.comp D (Defect.identity B), D,
        K.op.vertical (K.op.whiskerRight (K.op.vacuum D) (Defect.identity B)) (K.op.rightUnit D)⟩
      ⟨A, B, K.op.comp D (Defect.identity B), D,
        K.op.vertical (K.op.vacuum (K.op.comp D (Defect.identity B))) (K.op.rightUnit D)⟩}
    (hku : upperFunctor.map k = 𝟙 (⟨A, B, K.op.comp D (Defect.identity B)⟩ : DefectObj))
    (hkl : lowerFunctor.map k = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hk : K.op.IsVerticalValue
      (Operations.expansionRight (K.presentation D (Defect.identity B))).hom
      (SectorHom.id ⟨A, B, K.op.comp D (Defect.identity B), D, K.op.rightUnit D⟩) k.toCLM) :
    (K.rightPassIso (K.op.vacuum D)).hom ≫ b.hom = k ≫ t.hom :=
  (K.rightPassIso_spec (K.op.vacuum D)).comp_bottomUnit K.rightConversion.isGapCollapse_collapse
    K.rightConversion.collapse_id K.rightConversion.collapse_id (K.isGapUnitRight B)
    K.isRightPassTwist hb ht hku hkl hk

/-- **[D3-19]: the left pass at a vertical composite is made of two passes.** -/
theorem leftPass_vertical {D E F : Defect A B} (H : DefectSector D E) (L : DefectSector E F)
    {a₁ a₂ a₃}
    (ha₁ : K.op.IsAssociatorIso (K.op.whiskerLeft (Defect.identity A) H)
      (K.op.whiskerLeft (Defect.identity A) L) (K.op.leftUnit F) a₁)
    (ha₂ : K.op.IsAssociatorIso (K.op.whiskerLeft (Defect.identity A) H) (K.op.leftUnit E) L a₂)
    (ha₃ : K.op.IsAssociatorIso (K.op.leftUnit D) H L a₃)
    {k₁ : (⟨A, B, K.op.comp (Defect.identity A) D, F, K.op.vertical
        (K.op.whiskerLeft (Defect.identity A) (K.op.vertical H L)) (K.op.leftUnit F)⟩ :
          SectorObj) ⟶
      ⟨A, B, K.op.comp (Defect.identity A) D, F, K.op.vertical (K.op.vertical
        (K.op.whiskerLeft (Defect.identity A) H) (K.op.whiskerLeft (Defect.identity A) L))
          (K.op.leftUnit F)⟩}
    (hk₁u : upperFunctor.map k₁ = 𝟙 (⟨A, B, K.op.comp (Defect.identity A) D⟩ : DefectObj))
    (hk₁l : lowerFunctor.map k₁ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₁ : K.op.IsVerticalValue
      (dewhiskerLeft H L (K.presentation (Defect.identity A) E)).hom
      (SectorHom.id ⟨A, B, K.op.comp (Defect.identity A) F, F, K.op.leftUnit F⟩)
      (SectorHom.toCLM k₁))
    {k₂ : (⟨A, B, K.op.comp (Defect.identity A) D, F, K.op.vertical
        (K.op.whiskerLeft (Defect.identity A) H)
        (K.op.vertical (K.op.whiskerLeft (Defect.identity A) L) (K.op.leftUnit F))⟩ : SectorObj) ⟶
      ⟨A, B, K.op.comp (Defect.identity A) D, F, K.op.vertical
        (K.op.whiskerLeft (Defect.identity A) H) (K.op.vertical (K.op.leftUnit E) L)⟩}
    (hk₂u : upperFunctor.map k₂ = 𝟙 (⟨A, B, K.op.comp (Defect.identity A) D⟩ : DefectObj))
    (hk₂l : lowerFunctor.map k₂ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₂ : K.op.IsVerticalValue (SectorHom.id ⟨A, B, K.op.comp (Defect.identity A) D,
      K.op.comp (Defect.identity A) E, K.op.whiskerLeft (Defect.identity A) H⟩)
      (K.leftPassIso L).hom (SectorHom.toCLM k₂))
    {k₃ : (⟨A, B, K.op.comp (Defect.identity A) D, F, K.op.vertical (K.op.vertical
        (K.op.whiskerLeft (Defect.identity A) H) (K.op.leftUnit E)) L⟩ : SectorObj) ⟶
      ⟨A, B, K.op.comp (Defect.identity A) D, F,
        K.op.vertical (K.op.vertical (K.op.leftUnit D) H) L⟩}
    (hk₃u : upperFunctor.map k₃ = 𝟙 (⟨A, B, K.op.comp (Defect.identity A) D⟩ : DefectObj))
    (hk₃l : lowerFunctor.map k₃ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₃ : K.op.IsVerticalValue (K.leftPassIso H).hom (SectorHom.id ⟨A, B, E, F, L⟩)
      (SectorHom.toCLM k₃)) :
    k₁ ≫ a₁.hom ≫ k₂ ≫ a₂.inv ≫ k₃ ≫ a₃.hom = (K.leftPassIso (K.op.vertical H L)).hom :=
  IsLeftPassIso.vertical K.leftConversion.isGapCollapse_collapse K.leftConversion.collapse_id
    K.leftConversion.collapse_id (K.isGapUnit A) K.isLeftPassTwist (K.leftPassIso_spec H)
    (K.leftPassIso_spec L) (K.leftPassIso_spec _) ha₁ ha₂ ha₃ hk₁u hk₁l hk₁ hk₂u hk₂l hk₂
    hk₃u hk₃l hk₃

/-- **[D3-19], the variant: the right pass at a vertical composite is made of two passes.** -/
theorem rightPass_vertical {D E F : Defect A B} (H : DefectSector D E) (L : DefectSector E F)
    {a₁ a₂ a₃}
    (ha₁ : K.op.IsAssociatorIso (K.op.whiskerRight H (Defect.identity B))
      (K.op.whiskerRight L (Defect.identity B)) (K.op.rightUnit F) a₁)
    (ha₂ : K.op.IsAssociatorIso (K.op.whiskerRight H (Defect.identity B)) (K.op.rightUnit E) L a₂)
    (ha₃ : K.op.IsAssociatorIso (K.op.rightUnit D) H L a₃)
    {k₁ : (⟨A, B, K.op.comp D (Defect.identity B), F, K.op.vertical
        (K.op.whiskerRight (K.op.vertical H L) (Defect.identity B)) (K.op.rightUnit F)⟩ :
          SectorObj) ⟶
      ⟨A, B, K.op.comp D (Defect.identity B), F, K.op.vertical (K.op.vertical
        (K.op.whiskerRight H (Defect.identity B)) (K.op.whiskerRight L (Defect.identity B)))
          (K.op.rightUnit F)⟩}
    (hk₁u : upperFunctor.map k₁ = 𝟙 (⟨A, B, K.op.comp D (Defect.identity B)⟩ : DefectObj))
    (hk₁l : lowerFunctor.map k₁ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₁ : K.op.IsVerticalValue
      (dewhiskerRight H L (K.presentation E (Defect.identity B))).hom
      (SectorHom.id ⟨A, B, K.op.comp F (Defect.identity B), F, K.op.rightUnit F⟩)
      (SectorHom.toCLM k₁))
    {k₂ : (⟨A, B, K.op.comp D (Defect.identity B), F, K.op.vertical
        (K.op.whiskerRight H (Defect.identity B))
        (K.op.vertical (K.op.whiskerRight L (Defect.identity B)) (K.op.rightUnit F))⟩ :
          SectorObj) ⟶
      ⟨A, B, K.op.comp D (Defect.identity B), F, K.op.vertical
        (K.op.whiskerRight H (Defect.identity B)) (K.op.vertical (K.op.rightUnit E) L)⟩}
    (hk₂u : upperFunctor.map k₂ = 𝟙 (⟨A, B, K.op.comp D (Defect.identity B)⟩ : DefectObj))
    (hk₂l : lowerFunctor.map k₂ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₂ : K.op.IsVerticalValue (SectorHom.id ⟨A, B, K.op.comp D (Defect.identity B),
      K.op.comp E (Defect.identity B), K.op.whiskerRight H (Defect.identity B)⟩)
      (K.rightPassIso L).hom (SectorHom.toCLM k₂))
    {k₃ : (⟨A, B, K.op.comp D (Defect.identity B), F, K.op.vertical (K.op.vertical
        (K.op.whiskerRight H (Defect.identity B)) (K.op.rightUnit E)) L⟩ : SectorObj) ⟶
      ⟨A, B, K.op.comp D (Defect.identity B), F,
        K.op.vertical (K.op.vertical (K.op.rightUnit D) H) L⟩}
    (hk₃u : upperFunctor.map k₃ = 𝟙 (⟨A, B, K.op.comp D (Defect.identity B)⟩ : DefectObj))
    (hk₃l : lowerFunctor.map k₃ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₃ : K.op.IsVerticalValue (K.rightPassIso H).hom (SectorHom.id ⟨A, B, E, F, L⟩)
      (SectorHom.toCLM k₃)) :
    k₁ ≫ a₁.hom ≫ k₂ ≫ a₂.inv ≫ k₃ ≫ a₃.hom = (K.rightPassIso (K.op.vertical H L)).hom :=
  IsRightPassIso.vertical K.rightConversion.isGapCollapse_collapse K.rightConversion.collapse_id
    K.rightConversion.collapse_id (K.isGapUnitRight B) K.isRightPassTwist (K.rightPassIso_spec H)
    (K.rightPassIso_spec L) (K.rightPassIso_spec _) ha₁ ha₂ ha₃ hk₁u hk₁l hk₁ hk₂u hk₂l hk₂
    hk₃u hk₃l hk₃

/-- **[D3-22]: the left pass respects whiskers on the right.** -/
theorem leftPass_whiskerRight {D E : Defect A B} (H : DefectSector D E) (F : Defect B C)
    (w : SectorHom.tgt (K.leftPassIso H).hom ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ DefectHom.src (𝟙 (⟨B, C, F⟩ : DefectObj)))
    {k₂ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerRight (K.op.leftUnit D) F)
        (K.op.whiskerRight H F)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.leftUnit (K.op.comp D F)) (K.op.whiskerRight H F)⟩}
    (hk₂u : upperFunctor.map k₂ = (K.op.compAssociator (Defect.identity A) D F).hom)
    (hk₂l : lowerFunctor.map k₂ = 𝟙 (⟨A, C, K.op.comp E F⟩ : DefectObj))
    (hk₂ : K.op.IsVerticalValue (K.leftExpansionIso D F).hom
      (SectorHom.id ⟨A, C, K.op.comp D F, K.op.comp E F, K.op.whiskerRight H F⟩)
      (SectorHom.toCLM k₂))
    {k₃ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerRight
        (K.op.whiskerLeft (Defect.identity A) H) F)
        (K.op.whiskerRight (K.op.leftUnit E) F)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft (Defect.identity A) (K.op.whiskerRight H F))
        (K.op.leftUnit (K.op.comp E F))⟩}
    (hk₃u : upperFunctor.map k₃ = (K.op.compAssociator (Defect.identity A) D F).hom)
    (hk₃l : lowerFunctor.map k₃ = 𝟙 (⟨A, C, K.op.comp E F⟩ : DefectObj))
    (hk₃ : K.op.IsVerticalValue (K.op.whiskerAssociator (Defect.identity A) H F).hom
      (K.leftExpansionIso E F).hom (SectorHom.toCLM k₃)) :
    K.op.whiskerRightMap
        (H := ⟨A, B, _, _, K.op.vertical (K.op.whiskerLeft (Defect.identity A) H)
          (K.op.leftUnit E)⟩)
        (H' := ⟨A, B, _, _, K.op.vertical (K.op.leftUnit D) H⟩)
        (Y := ⟨B, C, F⟩) (Y' := ⟨B, C, F⟩) rfl rfl (K.leftPassIso H).hom (𝟙 _) w ≫
      (dewhiskerRight (K.op.leftUnit D) H (K.presentation D F)).hom ≫ k₂ =
      (dewhiskerRight (K.op.whiskerLeft (Defect.identity A) H) (K.op.leftUnit E)
        (K.presentation (K.op.comp (Defect.identity A) E) F)).hom ≫
        k₃ ≫ (K.leftPassIso (K.op.whiskerRight H F)).hom := by
  obtain ⟨hu, hd, -⟩ := K.leftPassIso_spec H
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.vertical (K.op.whiskerLeft (Defect.identity A) H) (K.op.leftUnit E))
    (H' := K.op.vertical (K.op.leftUnit D) H) (K.leftPassIso H).hom F hu hd rfl w
  exact IsLeftPassIso.whiskerRight K.leftConversion.isGapCollapse_collapse
    K.leftConversion.collapse_id K.leftConversion.collapse_id (K.isGapUnit A) K.isLeftPassTwist
    (K.isAssociativeTriple (Defect.identity A) E F) (K.leftPassIso_spec H)
    (K.leftPassIso_spec (K.op.whiskerRight H F)) (K.leftExpansionIso_spec D F).2.1
    (K.leftExpansionIso_pass D F) (K.leftExpansionIso_spec E F).1 (K.leftExpansionIso_pass E F)
    h₁.eq_id h₂.eq_id h₃ hk₂u hk₂l hk₂ hk₃u hk₃l hk₃

/-- **[D3-22], the variant: the right pass respects whiskers on the left.** -/
theorem rightPass_whiskerLeft (F : Defect A B) {D E : Defect B C} (H : DefectSector D E)
    (w : DefectHom.tgt (𝟙 (⟨A, B, F⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ SectorHom.src (K.rightPassIso H).hom)
    {k₂ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft F (K.op.rightUnit D))
        (K.op.whiskerLeft F H)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.rightUnit (K.op.comp F D)) (K.op.whiskerLeft F H)⟩}
    (hk₂u : upperFunctor.map k₂ = (K.op.compAssociator F D (Defect.identity C)).inv)
    (hk₂l : lowerFunctor.map k₂ = 𝟙 (⟨A, C, K.op.comp F E⟩ : DefectObj))
    (hk₂ : K.op.IsVerticalValue (K.rightExpansionIso F D).hom
      (SectorHom.id ⟨A, C, K.op.comp F D, K.op.comp F E, K.op.whiskerLeft F H⟩)
      (SectorHom.toCLM k₂))
    {k₃ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft F
        (K.op.whiskerRight H (Defect.identity C)))
        (K.op.whiskerLeft F (K.op.rightUnit E))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.whiskerRight (K.op.whiskerLeft F H) (Defect.identity C))
        (K.op.rightUnit (K.op.comp F E))⟩}
    (hk₃u : upperFunctor.map k₃ = (K.op.compAssociator F D (Defect.identity C)).inv)
    (hk₃l : lowerFunctor.map k₃ = 𝟙 (⟨A, C, K.op.comp F E⟩ : DefectObj))
    (hk₃ : K.op.IsVerticalValue (K.op.whiskerAssociator F H (Defect.identity C)).inv
      (K.rightExpansionIso F E).hom (SectorHom.toCLM k₃)) :
    K.op.whiskerLeftMap (Y := ⟨A, B, F⟩) (Y' := ⟨A, B, F⟩)
        (H := ⟨B, C, _, _, K.op.vertical (K.op.whiskerRight H (Defect.identity C))
          (K.op.rightUnit E)⟩)
        (H' := ⟨B, C, _, _, K.op.vertical (K.op.rightUnit D) H⟩)
        rfl rfl (𝟙 _) (K.rightPassIso H).hom w ≫
      (dewhiskerLeft (K.op.rightUnit D) H (K.presentation F D)).hom ≫ k₂ =
      (dewhiskerLeft (K.op.whiskerRight H (Defect.identity C)) (K.op.rightUnit E)
        (K.presentation F (K.op.comp E (Defect.identity C)))).hom ≫
        k₃ ≫ (K.rightPassIso (K.op.whiskerLeft F H)).hom := by
  obtain ⟨hu, hd, -⟩ := K.rightPassIso_spec H
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerLeftMap_id_spec F
    (K := K.op.vertical (K.op.whiskerRight H (Defect.identity C)) (K.op.rightUnit E))
    (K' := K.op.vertical (K.op.rightUnit D) H) (K.rightPassIso H).hom hu hd rfl w
  exact IsRightPassIso.whiskerLeft K.rightConversion.isGapCollapse_collapse
    K.rightConversion.collapse_id K.rightConversion.collapse_id (K.isGapUnitRight C)
    K.isRightPassTwist (K.isAssociativeTriple F E (Defect.identity C)) (K.rightPassIso_spec H)
    (K.rightPassIso_spec (K.op.whiskerLeft F H)) (K.rightExpansionIso_spec F D).2.1
    (K.rightExpansionIso_pass F D) (K.rightExpansionIso_spec F E).1
    (K.rightExpansionIso_pass F E) h₁.eq_id h₂.eq_id h₃ hk₂u hk₂l hk₂ hk₃u hk₃l hk₃

end Choices

end FieldTheoryResults.ConformalNets

end
