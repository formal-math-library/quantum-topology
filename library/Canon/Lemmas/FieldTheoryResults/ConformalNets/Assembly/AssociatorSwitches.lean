/-
The coherence of dewhiskers and switches with the associators of whiskers at cells.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.AssociatorCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchWhiskerLeft
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchWhiskerMiddle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchWhiskerRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerDewhisker

/-!
# Dewhiskers, switches and associators at cells

For the chosen presentations the dewhiskers and switches commute with the associators of whiskers,
for every value of vertical composition on two associators.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.dewhiskerRight_assoc`,
  `FieldTheoryResults.ConformalNets.Choices.dewhiskerLeft_assoc`,
  `FieldTheoryResults.ConformalNets.Choices.dewhisker_middle_assoc`: dewhiskers and associators.
* `FieldTheoryResults.ConformalNets.Choices.switch_whiskerRight`,
  `FieldTheoryResults.ConformalNets.Choices.switch_whiskerLeft`,
  `FieldTheoryResults.ConformalNets.Choices.switch_middle`: switches and associators.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)
open Operations (dewhiskerRight dewhiskerLeft switchIso whiskerCompositeRight whiskerCompositeLeft)

namespace Choices

variable (K : Choices) {A B C N : FiniteNet}

/-- **[D3-11]: the right dewhiskers and the associators of right whiskers.** -/
theorem dewhiskerRight_assoc {D D₂ D₃ : Defect A B} (H : DefectSector D D₂)
    (H' : DefectSector D₂ D₃) (E : Defect B C) (F : Defect C N)
    (w : SectorHom.tgt (dewhiskerRight H H' (K.presentation D₂ E)).hom ≫
      eqToHom (rfl : C = C) = eqToHom (rfl : C = C) ≫ DefectHom.src (𝟙 (⟨C, N, F⟩ : DefectObj)))
    {l : (⟨A, N, _, _, K.op.vertical (K.op.whiskerRight (K.op.whiskerRight H E) F)
        (K.op.whiskerRight (K.op.whiskerRight H' E) F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, K.op.vertical (K.op.whiskerRight H (K.op.comp E F))
        (K.op.whiskerRight H' (K.op.comp E F))⟩}
    (hlu : upperFunctor.map l = (K.op.compAssociator D E F).hom)
    (hll : lowerFunctor.map l = (K.op.compAssociator D₃ E F).hom)
    (hl : K.op.IsVerticalValue (whiskerCompositeRight H (K.presentation E F)).hom
      (whiskerCompositeRight H' (K.presentation E F)).hom (SectorHom.toCLM l)) :
    K.op.whiskerRightMap
        (H := K.op.whiskerRightObj ⟨A, B, D, D₃, K.op.vertical H H'⟩ ⟨B, C, E⟩ rfl)
        (H' := ⟨A, C, _, _, K.op.vertical (K.op.whiskerRight H E) (K.op.whiskerRight H' E)⟩)
        (Y := ⟨C, N, F⟩) (Y' := ⟨C, N, F⟩) rfl rfl
        (dewhiskerRight H H' (K.presentation D₂ E)).hom (𝟙 _) w ≫
      (dewhiskerRight (K.op.whiskerRight H E) (K.op.whiskerRight H' E)
        (K.presentation (K.op.comp D₂ E) F)).hom ≫ l =
      (whiskerCompositeRight (K.op.vertical H H') (K.presentation E F)).hom ≫
        (dewhiskerRight H H' (K.presentation D₂ (K.op.comp E F))).hom := by
  obtain ⟨hu, hd⟩ := Operations.dewhiskerRight_boundary H H' (K.presentation D₂ E)
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.whiskerRight (K.op.vertical H H') E)
    (H' := K.op.vertical (K.op.whiskerRight H E) (K.op.whiskerRight H' E))
    (dewhiskerRight H H' (K.presentation D₂ E)).hom F hu hd rfl w
  exact Operations.dewhiskerRight_whiskerComposite (K.isAssociativeTriple D₂ E F) h₁.eq_id
    h₂.eq_id h₃ hlu hll hl

/-- **[D3-11], the variant: the left dewhiskers and the associators of left whiskers.** -/
theorem dewhiskerLeft_assoc (D : Defect A B) (E : Defect B C) {F F₂ F₃ : Defect C N}
    (L : DefectSector F F₂) (L' : DefectSector F₂ F₃)
    (w : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ SectorHom.src (dewhiskerLeft L L' (K.presentation E F₂)).hom)
    {l : (⟨A, N, _, _, K.op.vertical (K.op.whiskerLeft (K.op.comp D E) L)
        (K.op.whiskerLeft (K.op.comp D E) L')⟩ : SectorObj) ⟶
      ⟨A, N, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.whiskerLeft E L))
        (K.op.whiskerLeft D (K.op.whiskerLeft E L'))⟩}
    (hlu : upperFunctor.map l = (K.op.compAssociator D E F).hom)
    (hll : lowerFunctor.map l = (K.op.compAssociator D E F₃).hom)
    (hl : K.op.IsVerticalValue (whiskerCompositeLeft (K.presentation D E) L).hom
      (whiskerCompositeLeft (K.presentation D E) L').hom (SectorHom.toCLM l)) :
    (whiskerCompositeLeft (K.presentation D E) (K.op.vertical L L')).hom ≫
        K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
          (H := K.op.whiskerLeftObj ⟨B, C, E⟩ ⟨C, N, F, F₃, K.op.vertical L L'⟩ rfl)
          (H' := ⟨B, N, _, _, K.op.vertical (K.op.whiskerLeft E L) (K.op.whiskerLeft E L')⟩)
          rfl rfl (𝟙 _) (dewhiskerLeft L L' (K.presentation E F₂)).hom w ≫
        (dewhiskerLeft (K.op.whiskerLeft E L) (K.op.whiskerLeft E L')
          (K.presentation D (K.op.comp E F₂))).hom =
      (dewhiskerLeft L L' (K.presentation (K.op.comp D E) F₂)).hom ≫ l := by
  obtain ⟨hu, hd⟩ := Operations.dewhiskerLeft_boundary L L' (K.presentation E F₂)
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerLeftMap_id_spec D
    (K := K.op.whiskerLeft E (K.op.vertical L L'))
    (K' := K.op.vertical (K.op.whiskerLeft E L) (K.op.whiskerLeft E L'))
    (dewhiskerLeft L L' (K.presentation E F₂)).hom hu hd rfl w
  exact Operations.dewhiskerLeft_whiskerComposite (K.isAssociativeTriple D E F₂) h₁.eq_id
    h₂.eq_id h₃ hlu hll hl

/-- **[D3-12]: the two dewhiskers and the middle associator.** -/
theorem dewhisker_middle_assoc (D : Defect A B) {E E₂ E₃ : Defect B C} (H : DefectSector E E₂)
    (H' : DefectSector E₂ E₃) (F : Defect C N)
    (w : SectorHom.tgt (dewhiskerLeft H H' (K.presentation D E₂)).hom ≫
      eqToHom (rfl : C = C) = eqToHom (rfl : C = C) ≫ DefectHom.src (𝟙 (⟨C, N, F⟩ : DefectObj)))
    (w' : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ SectorHom.src (dewhiskerRight H H' (K.presentation E₂ F)).hom)
    {l : (⟨A, N, _, _, K.op.vertical (K.op.whiskerRight (K.op.whiskerLeft D H) F)
        (K.op.whiskerRight (K.op.whiskerLeft D H') F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.whiskerRight H F))
        (K.op.whiskerLeft D (K.op.whiskerRight H' F))⟩}
    (hlu : upperFunctor.map l = (K.op.compAssociator D E F).hom)
    (hll : lowerFunctor.map l = (K.op.compAssociator D E₃ F).hom)
    (hl : K.op.IsVerticalValue (K.op.whiskerAssociator D H F).hom
      (K.op.whiskerAssociator D H' F).hom (SectorHom.toCLM l)) :
    K.op.whiskerRightMap
        (H := K.op.whiskerLeftObj ⟨A, B, D⟩ ⟨B, C, E, E₃, K.op.vertical H H'⟩ rfl)
        (H' := ⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft D H) (K.op.whiskerLeft D H')⟩)
        (Y := ⟨C, N, F⟩) (Y' := ⟨C, N, F⟩) rfl rfl
        (dewhiskerLeft H H' (K.presentation D E₂)).hom (𝟙 _) w ≫
      (dewhiskerRight (K.op.whiskerLeft D H) (K.op.whiskerLeft D H')
        (K.presentation (K.op.comp D E₂) F)).hom ≫ l =
      (K.op.whiskerAssociator D (K.op.vertical H H') F).hom ≫
        K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
          (H := K.op.whiskerRightObj ⟨B, C, E, E₃, K.op.vertical H H'⟩ ⟨C, N, F⟩ rfl)
          (H' := ⟨B, N, _, _, K.op.vertical (K.op.whiskerRight H F) (K.op.whiskerRight H' F)⟩)
          rfl rfl (𝟙 _) (dewhiskerRight H H' (K.presentation E₂ F)).hom w' ≫
        (dewhiskerLeft (K.op.whiskerRight H F) (K.op.whiskerRight H' F)
          (K.presentation D (K.op.comp E₂ F))).hom := by
  obtain ⟨hu, hd⟩ := Operations.dewhiskerLeft_boundary H H' (K.presentation D E₂)
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.whiskerLeft D (K.op.vertical H H'))
    (H' := K.op.vertical (K.op.whiskerLeft D H) (K.op.whiskerLeft D H'))
    (dewhiskerLeft H H' (K.presentation D E₂)).hom F hu hd rfl w
  obtain ⟨hu', hd'⟩ := Operations.dewhiskerRight_boundary H H' (K.presentation E₂ F)
  obtain ⟨h₁', h₂', h₃'⟩ := K.op.whiskerLeftMap_id_spec D
    (K := K.op.whiskerRight (K.op.vertical H H') F)
    (K' := K.op.vertical (K.op.whiskerRight H F) (K.op.whiskerRight H' F))
    (dewhiskerRight H H' (K.presentation E₂ F)).hom hu' hd' rfl w'
  exact Operations.dewhisker_whiskerAssociator (K.isAssociativeTriple D E₂ F) h₁.eq_id h₂.eq_id
    h₃ h₁'.eq_id h₂'.eq_id h₃' hlu hll hl

/-- **[D3-13]: the switch and a whisker on the right.** -/
theorem switch_whiskerRight {D D' : Defect A B} (H : DefectSector D D') {E E' : Defect B C}
    (L : DefectSector E E') (F : Defect C N)
    (w : SectorHom.tgt (switchIso H L (K.presentation D' E) (K.presentation D E')).hom ≫
      eqToHom (rfl : C = C) = eqToHom (rfl : C = C) ≫ DefectHom.src (𝟙 (⟨C, N, F⟩ : DefectObj)))
    {l : (⟨A, N, _, _, K.op.vertical (K.op.whiskerRight (K.op.whiskerRight H E) F)
        (K.op.whiskerRight (K.op.whiskerLeft D' L) F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, K.op.vertical (K.op.whiskerRight H (K.op.comp E F))
        (K.op.whiskerLeft D' (K.op.whiskerRight L F))⟩}
    (hlu : upperFunctor.map l = (K.op.compAssociator D E F).hom)
    (hll : lowerFunctor.map l = (K.op.compAssociator D' E' F).hom)
    (hl : K.op.IsVerticalValue (whiskerCompositeRight H (K.presentation E F)).hom
      (K.op.whiskerAssociator D' L F).hom (SectorHom.toCLM l))
    {l' : (⟨A, N, _, _, K.op.vertical (K.op.whiskerRight (K.op.whiskerLeft D L) F)
        (K.op.whiskerRight (K.op.whiskerRight H E') F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.whiskerRight L F))
        (K.op.whiskerRight H (K.op.comp E' F))⟩}
    (hlu' : upperFunctor.map l' = (K.op.compAssociator D E F).hom)
    (hll' : lowerFunctor.map l' = (K.op.compAssociator D' E' F).hom)
    (hl' : K.op.IsVerticalValue (K.op.whiskerAssociator D L F).hom
      (whiskerCompositeRight H (K.presentation E' F)).hom (SectorHom.toCLM l')) :
    K.op.whiskerRightMap
        (H := ⟨A, C, _, _, K.op.vertical (K.op.whiskerRight H E) (K.op.whiskerLeft D' L)⟩)
        (H' := ⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft D L) (K.op.whiskerRight H E')⟩)
        (Y := ⟨C, N, F⟩) (Y' := ⟨C, N, F⟩) rfl rfl
        (switchIso H L (K.presentation D' E) (K.presentation D E')).hom (𝟙 _) w ≫
      (dewhiskerRight (K.op.whiskerLeft D L) (K.op.whiskerRight H E')
        (K.presentation (K.op.comp D E') F)).hom ≫ l' =
      (dewhiskerRight (K.op.whiskerRight H E) (K.op.whiskerLeft D' L)
        (K.presentation (K.op.comp D' E) F)).hom ≫ l ≫
        (switchIso H (K.op.whiskerRight L F) (K.presentation D' (K.op.comp E F))
          (K.presentation D (K.op.comp E' F))).hom := by
  obtain ⟨hu, hd⟩ := Operations.switchIso_boundary H L (K.presentation D' E) (K.presentation D E')
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.vertical (K.op.whiskerRight H E) (K.op.whiskerLeft D' L))
    (H' := K.op.vertical (K.op.whiskerLeft D L) (K.op.whiskerRight H E'))
    (switchIso H L (K.presentation D' E) (K.presentation D E')).hom F hu hd rfl w
  exact Operations.switchIso_whiskerRight (K.isAssociativeTriple D' E F)
    (K.isAssociativeTriple D E' F) h₁.eq_id h₂.eq_id h₃ hlu hll hl hlu' hll' hl'

/-- **[D3-13], the variant: the switch and a whisker on the left.** -/
theorem switch_whiskerLeft (G : Defect A B) {D D' : Defect B C} (H : DefectSector D D')
    {E E' : Defect C N} (L : DefectSector E E')
    (w : DefectHom.tgt (𝟙 (⟨A, B, G⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫
        SectorHom.src (switchIso H L (K.presentation D' E) (K.presentation D E')).hom)
    {l : (⟨A, N, _, _, K.op.vertical (K.op.whiskerLeft G (K.op.whiskerRight H E))
        (K.op.whiskerLeft G (K.op.whiskerLeft D' L))⟩ : SectorObj) ⟶
      ⟨A, N, _, _, K.op.vertical (K.op.whiskerRight (K.op.whiskerLeft G H) E)
        (K.op.whiskerLeft (K.op.comp G D') L)⟩}
    (hlu : upperFunctor.map l = (K.op.compAssociator G D E).inv)
    (hll : lowerFunctor.map l = (K.op.compAssociator G D' E').inv)
    (hl : K.op.IsVerticalValue (K.op.whiskerAssociator G H E).inv
      (whiskerCompositeLeft (K.presentation G D') L).inv (SectorHom.toCLM l))
    {l' : (⟨A, N, _, _, K.op.vertical (K.op.whiskerLeft G (K.op.whiskerLeft D L))
        (K.op.whiskerLeft G (K.op.whiskerRight H E'))⟩ : SectorObj) ⟶
      ⟨A, N, _, _, K.op.vertical (K.op.whiskerLeft (K.op.comp G D) L)
        (K.op.whiskerRight (K.op.whiskerLeft G H) E')⟩}
    (hlu' : upperFunctor.map l' = (K.op.compAssociator G D E).inv)
    (hll' : lowerFunctor.map l' = (K.op.compAssociator G D' E').inv)
    (hl' : K.op.IsVerticalValue (whiskerCompositeLeft (K.presentation G D) L).inv
      (K.op.whiskerAssociator G H E').inv (SectorHom.toCLM l')) :
    K.op.whiskerLeftMap (Y := ⟨A, B, G⟩) (Y' := ⟨A, B, G⟩)
        (H := ⟨B, N, _, _, K.op.vertical (K.op.whiskerRight H E) (K.op.whiskerLeft D' L)⟩)
        (H' := ⟨B, N, _, _, K.op.vertical (K.op.whiskerLeft D L) (K.op.whiskerRight H E')⟩)
        rfl rfl (𝟙 _) (switchIso H L (K.presentation D' E) (K.presentation D E')).hom w ≫
      (dewhiskerLeft (K.op.whiskerLeft D L) (K.op.whiskerRight H E')
        (K.presentation G (K.op.comp D E'))).hom ≫ l' =
      (dewhiskerLeft (K.op.whiskerRight H E) (K.op.whiskerLeft D' L)
        (K.presentation G (K.op.comp D' E))).hom ≫ l ≫
        (switchIso (K.op.whiskerLeft G H) L (K.presentation (K.op.comp G D') E)
          (K.presentation (K.op.comp G D) E')).hom := by
  obtain ⟨hu, hd⟩ := Operations.switchIso_boundary H L (K.presentation D' E) (K.presentation D E')
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerLeftMap_id_spec G
    (K := K.op.vertical (K.op.whiskerRight H E) (K.op.whiskerLeft D' L))
    (K' := K.op.vertical (K.op.whiskerLeft D L) (K.op.whiskerRight H E'))
    (switchIso H L (K.presentation D' E) (K.presentation D E')).hom hu hd rfl w
  exact Operations.switchIso_whiskerLeft (K.isAssociativeTriple G D' E)
    (K.isAssociativeTriple G D E') h₁.eq_id h₂.eq_id h₃ hlu hll hl hlu' hll' hl'

/-- **[D3-14]: the switch and a 1-cell in the middle.** -/
theorem switch_middle {D D' : Defect A B} (H : DefectSector D D') (E : Defect B C)
    {G G' : Defect C N} (L : DefectSector G G')
    {l : (⟨A, N, _, _, K.op.vertical (K.op.whiskerRight (K.op.whiskerRight H E) G)
        (K.op.whiskerLeft (K.op.comp D' E) L)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, K.op.vertical (K.op.whiskerRight H (K.op.comp E G))
        (K.op.whiskerLeft D' (K.op.whiskerLeft E L))⟩}
    (hlu : upperFunctor.map l = (K.op.compAssociator D E G).hom)
    (hll : lowerFunctor.map l = (K.op.compAssociator D' E G').hom)
    (hl : K.op.IsVerticalValue (whiskerCompositeRight H (K.presentation E G)).hom
      (whiskerCompositeLeft (K.presentation D' E) L).hom (SectorHom.toCLM l))
    {l' : (⟨A, N, _, _, K.op.vertical (K.op.whiskerLeft (K.op.comp D E) L)
        (K.op.whiskerRight (K.op.whiskerRight H E) G')⟩ : SectorObj) ⟶
      ⟨A, N, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.whiskerLeft E L))
        (K.op.whiskerRight H (K.op.comp E G'))⟩}
    (hlu' : upperFunctor.map l' = (K.op.compAssociator D E G).hom)
    (hll' : lowerFunctor.map l' = (K.op.compAssociator D' E G').hom)
    (hl' : K.op.IsVerticalValue (whiskerCompositeLeft (K.presentation D E) L).hom
      (whiskerCompositeRight H (K.presentation E G')).hom (SectorHom.toCLM l')) :
    (switchIso (K.op.whiskerRight H E) L (K.presentation (K.op.comp D' E) G)
        (K.presentation (K.op.comp D E) G')).hom ≫ l' =
      l ≫ (switchIso H (K.op.whiskerLeft E L) (K.presentation D' (K.op.comp E G))
        (K.presentation D (K.op.comp E G'))).hom :=
  Operations.switchIso_whiskerMiddle (K.isAssociativeTriple D' E G)
    (K.isAssociativeTriple D E G') hlu hll hl hlu' hll' hl'

end Choices

end FieldTheoryResults.ConformalNets

end
