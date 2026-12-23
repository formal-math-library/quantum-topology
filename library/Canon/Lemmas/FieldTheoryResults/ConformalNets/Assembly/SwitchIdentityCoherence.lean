/-
The coherence of switches with identity 2-cells at cells.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskeredCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.LeftIdentity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.RightIdentity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchPassLeft
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchPassRight

/-!
# Switches with identity 2-cells at cells

For the choices, a switch with an upper identity 2-cell is made of a pass and flips, or gives the
pass of a whiskered sector, for every value of vertical composition on the isomorphisms that
enter. The flips use the twists of the gap shift and the passes the converted ones, which differ
by the implementations of the conversions.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.switch_leftIdentity`,
  `FieldTheoryResults.ConformalNets.Choices.switch_rightIdentity`: [D3-20] and its variant.
* `FieldTheoryResults.ConformalNets.Choices.switch_rightPass`,
  `FieldTheoryResults.ConformalNets.Choices.switch_leftPass`: [D3-21] and its variant.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)
open Operations (switchIso whiskerCompositeRight whiskerCompositeLeft dewhiskerRight
  dewhiskerLeft)

namespace Choices

variable (K : Choices) {A B C : FiniteNet}

/-- **[D3-20]: the switch with an upper left identity is made of the right pass and flips.** -/
theorem switch_leftIdentity {D D₂ : Defect A B} (H : DefectSector D D₂) (E : Defect B C)
    (w : SectorHom.tgt (K.rightPassIso H).hom ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ DefectHom.src (𝟙 (⟨B, C, E⟩ : DefectObj)))
    {m₁ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerRight H (K.op.comp (Defect.identity B) E))
        (K.op.whiskerLeft D₂ (K.op.leftUnit E))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.whiskerRight (K.op.whiskerRight H (Defect.identity B)) E)
        (K.op.whiskerRight (K.op.rightUnit D₂) E)⟩}
    (hm₁u : upperFunctor.map m₁ = (K.op.compAssociator D (Defect.identity B) E).inv)
    (hm₁l : lowerFunctor.map m₁ = 𝟙 (⟨A, C, K.op.comp D₂ E⟩ : DefectObj))
    (hm₁ : K.op.IsVerticalValue
      (whiskerCompositeRight H (K.presentation (Defect.identity B) E)).inv
      (K.flipIso D₂ E).inv (SectorHom.toCLM m₁))
    {m₂ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerRight (K.op.rightUnit D) E)
        (K.op.whiskerRight H E)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.leftUnit E))
        (K.op.whiskerRight H E)⟩}
    (hm₂u : upperFunctor.map m₂ = (K.op.compAssociator D (Defect.identity B) E).hom)
    (hm₂l : lowerFunctor.map m₂ = 𝟙 (⟨A, C, K.op.comp D₂ E⟩ : DefectObj))
    (hm₂ : K.op.IsVerticalValue (K.flipIso D E).hom
      (SectorHom.id ⟨A, C, _, _, K.op.whiskerRight H E⟩) (SectorHom.toCLM m₂)) :
    m₁ ≫ (dewhiskerRight (K.op.whiskerRight H (Defect.identity B)) (K.op.rightUnit D₂)
        (K.presentation (K.op.comp D₂ (Defect.identity B)) E)).inv ≫
      K.op.whiskerRightMap
        (H := ⟨A, B, _, _, K.op.vertical (K.op.whiskerRight H (Defect.identity B))
          (K.op.rightUnit D₂)⟩)
        (H' := ⟨A, B, _, _, K.op.vertical (K.op.rightUnit D) H⟩)
        (Y := ⟨B, C, E⟩) (Y' := ⟨B, C, E⟩) rfl rfl (K.rightPassIso H).hom (𝟙 _) w ≫
      (dewhiskerRight (K.op.rightUnit D) H (K.presentation D E)).hom ≫ m₂ =
      (switchIso H (K.op.leftUnit E) (K.presentation D₂ (K.op.comp (Defect.identity B) E))
        (K.presentation D E)).hom := by
  obtain ⟨hu, hd, -⟩ := K.rightPassIso_spec H
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.vertical (K.op.whiskerRight H (Defect.identity B)) (K.op.rightUnit D₂))
    (H' := K.op.vertical (K.op.rightUnit D) H) (K.rightPassIso H).hom E hu hd rfl w
  let j : BiInterval.BlackEmb K.rightConversion.mirrorInterval BiInterval.standard :=
    BiInterval.BlackEmb.incl K.isBlack_rightConversion.1
      (show -K.rightConversion.K.lo ≤ (1 : ℝ) by linarith [K.rightConversion.neg_one_lt])
  exact switchIso_leftIdentity (G := K.gap) K.rightConversion.collapse_id
    (fun _ => K.gap.right_translation) (fun _ => K.gap.left_translation) (K.isGapUnitRight B)
    K.isRightPassTwist K.isRightTwist j (fun _ => rfl) (K.rightPassTwist_eq D j fun _ => rfl)
    (K.rightPassTwist_eq D₂ j fun _ => rfl) (K.isLeftTwist_leftVacuumTwist E)
    (K.isAssociativeTriple D₂ (Defect.identity B) E) (K.rightPassIso_spec H)
    (K.flipIso_spec D E).2.2 (K.flipIso_spec D₂ E).1 (K.flipIso_spec D₂ E).2.2 hm₁u hm₁l hm₁
    h₁.eq_id h₂.eq_id h₃ hm₂u hm₂l hm₂

/-- **[D3-20], the variant: the switch with an upper right identity is made of the left pass and
flips.** -/
theorem switch_rightIdentity (D : Defect A B) {E E₂ : Defect B C} (L : DefectSector E E₂)
    (w : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ SectorHom.src (K.leftPassIso L).inv)
    {m₁ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerRight (K.op.rightUnit D) E)
        (K.op.whiskerLeft D L)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.leftUnit E)) (K.op.whiskerLeft D L)⟩}
    (hm₁u : upperFunctor.map m₁ = (K.op.compAssociator D (Defect.identity B) E).hom)
    (hm₁l : lowerFunctor.map m₁ = 𝟙 (⟨A, C, K.op.comp D E₂⟩ : DefectObj))
    (hm₁ : K.op.IsVerticalValue (K.flipIso D E).hom
      (SectorHom.id ⟨A, C, _, _, K.op.whiskerLeft D L⟩) (SectorHom.toCLM m₁))
    {m₂ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.whiskerLeft (Defect.identity B) L))
        (K.op.whiskerLeft D (K.op.leftUnit E₂))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft (K.op.comp D (Defect.identity B)) L)
        (K.op.whiskerRight (K.op.rightUnit D) E₂)⟩}
    (hm₂u : upperFunctor.map m₂ = (K.op.compAssociator D (Defect.identity B) E).inv)
    (hm₂l : lowerFunctor.map m₂ = 𝟙 (⟨A, C, K.op.comp D E₂⟩ : DefectObj))
    (hm₂ : K.op.IsVerticalValue
      (whiskerCompositeLeft (K.presentation D (Defect.identity B)) L).inv
      (K.flipIso D E₂).inv (SectorHom.toCLM m₂)) :
    m₁ ≫ (dewhiskerLeft (K.op.leftUnit E) L (K.presentation D E)).inv ≫
      K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
        (H := ⟨B, C, _, _, K.op.vertical (K.op.leftUnit E) L⟩)
        (H' := ⟨B, C, _, _, K.op.vertical (K.op.whiskerLeft (Defect.identity B) L)
          (K.op.leftUnit E₂)⟩)
        rfl rfl (𝟙 _) (K.leftPassIso L).inv w ≫
      (dewhiskerLeft (K.op.whiskerLeft (Defect.identity B) L) (K.op.leftUnit E₂)
        (K.presentation D (K.op.comp (Defect.identity B) E₂))).hom ≫ m₂ =
      (switchIso (K.op.rightUnit D) L (K.presentation D E)
        (K.presentation (K.op.comp D (Defect.identity B)) E₂)).hom := by
  obtain ⟨hu, hd, -⟩ := K.leftPassIso_spec L
  obtain ⟨hu', hd'⟩ := map_inv_boundary _ hu hd
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerLeftMap_id_spec D
    (K := K.op.vertical (K.op.leftUnit E) L)
    (K' := K.op.vertical (K.op.whiskerLeft (Defect.identity B) L) (K.op.leftUnit E₂))
    (K.leftPassIso L).inv hu' hd' rfl w
  let j : BiInterval.WhiteEmb K.leftConversion.K BiInterval.standard :=
    BiInterval.WhiteEmb.incl K.leftConversion.neg_one_lt.le K.leftConversion.hi_lt_zero
  exact switchIso_rightIdentity (G := K.gap) K.leftConversion.collapse_id
    (fun _ => K.gap.left_translation) (fun _ => K.gap.right_translation) (K.isGapUnit B)
    K.isLeftPassTwist K.isLeftTwist j (fun _ => rfl) (K.leftPassTwist_eq E j fun _ => rfl)
    (K.leftPassTwist_eq E₂ j fun _ => rfl) (K.isRightTwist_rightVacuumTwist D)
    (K.isAssociativeTriple D (Defect.identity B) E₂) (K.leftPassIso_spec L)
    (K.flipIso_spec D E).2.2 (K.flipIso_spec D E₂).1 (K.flipIso_spec D E₂).2.2 hm₁u hm₁l hm₁
    h₁.eq_id h₂.eq_id h₃ hm₂u hm₂l hm₂

/-- **[D3-21]: the switch with an upper right identity gives the right pass.** -/
theorem switch_rightPass {D D₂ : Defect A B} (H : DefectSector D D₂) (E : Defect B C)
    {k₁ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerRight H (K.op.comp E (Defect.identity C)))
        (K.op.whiskerLeft D₂ (K.op.rightUnit E))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.whiskerRight (K.op.whiskerRight H E) (Defect.identity C))
        (K.op.rightUnit (K.op.comp D₂ E))⟩}
    (hk₁u : upperFunctor.map k₁ = (K.op.compAssociator D E (Defect.identity C)).inv)
    (hk₁l : lowerFunctor.map k₁ = 𝟙 (⟨A, C, K.op.comp D₂ E⟩ : DefectObj))
    (hk₁ : K.op.IsVerticalValue
      (whiskerCompositeRight H (K.presentation E (Defect.identity C))).inv
      (K.rightExpansionIso D₂ E).hom (SectorHom.toCLM k₁))
    {k₂ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.rightUnit E))
        (K.op.whiskerRight H E)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.rightUnit (K.op.comp D E)) (K.op.whiskerRight H E)⟩}
    (hk₂u : upperFunctor.map k₂ = (K.op.compAssociator D E (Defect.identity C)).inv)
    (hk₂l : lowerFunctor.map k₂ = 𝟙 (⟨A, C, K.op.comp D₂ E⟩ : DefectObj))
    (hk₂ : K.op.IsVerticalValue (K.rightExpansionIso D E).hom
      (SectorHom.id ⟨A, C, _, _, K.op.whiskerRight H E⟩) (SectorHom.toCLM k₂)) :
    (switchIso H (K.op.rightUnit E) (K.presentation D₂ (K.op.comp E (Defect.identity C)))
        (K.presentation D E)).hom ≫ k₂ =
      k₁ ≫ (K.rightPassIso (K.op.whiskerRight H E)).hom :=
  Operations.switchIso_comp_idExpansionRight K.rightConversion.isGapCollapse_collapse
    K.rightConversion.collapse_id K.rightConversion.collapse_id (K.isGapUnitRight C)
    K.isRightPassTwist (K.isAssociativeTriple D₂ E (Defect.identity C))
    (K.rightExpansionIso_spec D E).2.1 (K.rightExpansionIso_pass D E)
    (K.rightExpansionIso_spec D₂ E).1 (K.rightExpansionIso_pass D₂ E)
    (K.rightPassIso_spec (K.op.whiskerRight H E)) hk₁u hk₁l hk₁ hk₂u hk₂l hk₂

/-- **[D3-21], the variant: the switch with an upper left identity undoes the left pass.** -/
theorem switch_leftPass (D : Defect A B) {E E₂ : Defect B C} (L : DefectSector E E₂)
    {k₁ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft (K.op.comp (Defect.identity A) D) L)
        (K.op.whiskerRight (K.op.leftUnit D) E₂)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft (Defect.identity A) (K.op.whiskerLeft D L))
        (K.op.leftUnit (K.op.comp D E₂))⟩}
    (hk₁u : upperFunctor.map k₁ = (K.op.compAssociator (Defect.identity A) D E).hom)
    (hk₁l : lowerFunctor.map k₁ = 𝟙 (⟨A, C, K.op.comp D E₂⟩ : DefectObj))
    (hk₁ : K.op.IsVerticalValue
      (whiskerCompositeLeft (K.presentation (Defect.identity A) D) L).hom
      (K.leftExpansionIso D E₂).hom (SectorHom.toCLM k₁))
    {k₂ : (⟨A, C, _, _, K.op.vertical (K.op.whiskerRight (K.op.leftUnit D) E)
        (K.op.whiskerLeft D L)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, K.op.vertical (K.op.leftUnit (K.op.comp D E)) (K.op.whiskerLeft D L)⟩}
    (hk₂u : upperFunctor.map k₂ = (K.op.compAssociator (Defect.identity A) D E).hom)
    (hk₂l : lowerFunctor.map k₂ = 𝟙 (⟨A, C, K.op.comp D E₂⟩ : DefectObj))
    (hk₂ : K.op.IsVerticalValue (K.leftExpansionIso D E).hom
      (SectorHom.id ⟨A, C, _, _, K.op.whiskerLeft D L⟩) (SectorHom.toCLM k₂)) :
    (switchIso (K.op.leftUnit D) L (K.presentation D E)
        (K.presentation (K.op.comp (Defect.identity A) D) E₂)).hom ≫
      k₁ ≫ (K.leftPassIso (K.op.whiskerLeft D L)).hom = k₂ :=
  Operations.switchIso_comp_idExpansionLeft K.leftConversion.isGapCollapse_collapse
    K.leftConversion.collapse_id K.leftConversion.collapse_id (K.isGapUnit A)
    K.isLeftPassTwist (K.isAssociativeTriple (Defect.identity A) D E₂)
    (K.leftExpansionIso_spec D E).2.1 (K.leftExpansionIso_pass D E)
    (K.leftExpansionIso_spec D E₂).1 (K.leftExpansionIso_pass D E₂)
    (K.leftPassIso_spec (K.op.whiskerLeft D L)) hk₁u hk₁l hk₁ hk₂u hk₂l hk₂

end Choices

end FieldTheoryResults.ConformalNets

end
