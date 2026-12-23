/-
Paragraphs whose values are `ε` and `ε†` lifted from the loop at the cup.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopLift
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# Paragraphs of `ε` and `ε†` lifted from the cup

The cells `BordismPresentation.loopClose` and `loopOpen` are values of paragraphs in the
associator, the right unitor, the left Frobeniusators and in `u ◁ ε`, `u ◁ ε†`.

## Main definitions

* `BordismPresentation.loopClosePara`, `BordismPresentation.loopOpenPara`: the paragraphs.

## Main results

* `BordismPresentation.dataValue_loopClosePara`, `BordismPresentation.dataValue_loopOpenPara`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

open RibbonGen₁ RibbonGen₂ ParagraphCalculus

/-- The torus, as a sentence. -/
abbrev torusSentence : BinarySentence RibbonGen₁.{u} A A :=
  m.comp Δ

/-- The circle with a unit put on its second input, as a sentence. -/
abbrev unitPathSentence : BinarySentence RibbonGen₁.{u} A (A.tensor A) :=
  ((one A).tensor RibbonGen₁.u).comp rUnit

/-- The paragraph closing a unit on the second input. -/
def unitClosePara : Paragraph RibbonGen₂.{u} (m.comp unitPathSentence) (one A) :=
  seq (assocHom _ _ _) <|
    seq (Paragraph.whiskerRight (.ofGen .rho) rUnit) (.ofSymInv (.unit (.rightUnitor A)))

/-- The paragraph opening a unit on the second input. -/
def unitOpenPara : Paragraph RibbonGen₂.{u} (one A) (m.comp unitPathSentence) :=
  seq (.ofSym (.unit (.rightUnitor A))) <|
    seq (Paragraph.whiskerRight (.ofGen .rhoInv) rUnit) (assocInv _ _ _)

/-- The paragraph of the inverse of the associator read through `a⁻¹`. -/
def assocCancelPara : Paragraph RibbonGen₂.{u} ((m.comp (m.tensor (one A))).comp aInv)
    (m.comp ((one A).tensor m)) :=
  seq (Paragraph.whiskerRight (.ofGen .alpha) aInv) <|
    seq (.ofSym (.assocComp _ _ _)) <|
    seq (Paragraph.whiskerLeft (m.comp ((one A).tensor m)) (.ofSym (.counit (.assoc A A A))))
      (leftUnitHom _)

/-- The paragraph of the associator read through `a⁻¹`. -/
def assocInsertPara : Paragraph RibbonGen₂.{u} (m.comp ((one A).tensor m))
    ((m.comp (m.tensor (one A))).comp aInv) :=
  seq (leftUnitInv _) <|
    seq (Paragraph.whiskerLeft (m.comp ((one A).tensor m))
      (.ofSymInv (.counit (.assoc A A A)))) <|
    seq (.ofSymInv (.assocComp _ _ _)) <|
    Paragraph.whiskerRight (.ofGen .alphaInv) aInv

/-- The paragraph which slides the torus to the second input. -/
def slideTorusPara : Paragraph RibbonGen₂.{u} (torusSentence.comp m)
    (m.comp ((one A).tensor torusSentence)) :=
  seq (ParagraphCalculus.assocInv m Δ m) <|
    cohSeq (Paragraph.whiskerLeft m frobeniusatorLeftInvPara) <|
    cohSeq (Paragraph.whiskerRight assocCancelPara ((one A).tensor Δ)) <|
    Paragraph.whiskerLeft m (tensorCompLeftInv A Δ m)

/-- The paragraph which slides the torus back to the output. -/
def slideTorusBackPara : Paragraph RibbonGen₂.{u} (m.comp ((one A).tensor torusSentence))
    (torusSentence.comp m) :=
  cohSeq (Paragraph.whiskerLeft m (tensorCompLeftHom A Δ m)) <|
    cohSeq (Paragraph.whiskerRight assocInsertPara ((one A).tensor Δ)) <|
    cohSeq (Paragraph.whiskerLeft m frobeniusatorLeftPara) (assocHom m Δ m)

/-- The paragraph of `loopClose`. -/
def loopClosePara : Paragraph RibbonGen₂.{u} torusSentence (one A) :=
  seq (leftUnitInv _) <|
    cohSeq (Paragraph.whiskerLeft torusSentence unitOpenPara) <|
    cohSeq (Paragraph.whiskerRight slideTorusPara unitPathSentence) <|
    cohSeq (Paragraph.whiskerRight (Paragraph.whiskerLeft m
      (seq (tensorCompLeftInv A RibbonGen₁.u torusSentence) ((Paragraph.idCell (one A)).tensor
        (seq (Paragraph.whiskerRight (.ofGen .epsilon) RibbonGen₁.u)
          (rightUnitHom RibbonGen₁.u))))) rUnit)
    unitClosePara

/-- The paragraph of `loopOpen`. -/
def loopOpenPara : Paragraph RibbonGen₂.{u} (one A) torusSentence :=
  cohSeq unitOpenPara <|
    cohSeq (Paragraph.whiskerRight (Paragraph.whiskerLeft m
      (seq ((Paragraph.idCell (one A)).tensor
        (seq (rightUnitInv RibbonGen₁.u)
          (Paragraph.whiskerRight (.ofGen .epsilonDagger) RibbonGen₁.u)))
        (tensorCompLeftHom A RibbonGen₁.u torusSentence))) rUnit) <|
    cohSeq (Paragraph.whiskerRight slideTorusBackPara unitPathSentence) <|
    cohSeq (Paragraph.whiskerLeft torusSentence unitClosePara) (leftUnitHom _)

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The paragraphs of the unit on the second input have for values the section and its
inverse. -/
theorem dataValue_unitPara :
    dataValue D unitClosePara.{u} = (unitSection D).hom ∧
      dataValue D unitOpenPara.{u} = (unitSection D).inv := by
  unfold dataValue unitClosePara unitOpenPara unitSection MappingClass.unitIso
  simp only [evalParagraph_seq, evalParagraph_whiskerRight, evalParagraph_ofGen,
    evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolUnit]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.symm_hom, Iso.symm_inv]
  exact ⟨rfl, (Category.assoc _ _ _).symm⟩

/-- The paragraphs of the associator read through `a⁻¹` have that cell and its inverse for
values. -/
theorem dataValue_assocShiftPara :
    dataValue D assocCancelPara.{u} = (Pseudomonoid.assocInv D.mul D.assoc).inv ∧
      dataValue D assocInsertPara.{u} = (Pseudomonoid.assocInv D.mul D.assoc).hom := by
  unfold dataValue assocCancelPara assocInsertPara Pseudomonoid.assocInv
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolCounit]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  exact ⟨by bicategory, by bicategory⟩

/-- The paragraphs of the slide have for values `iotaR` and its inverse. -/
theorem dataValue_slideTorusPara (h : D.IsRibbon) :
    dataValue D slideTorusPara.{u} = (Planar.iotaR h).hom ∧
      dataValue D slideTorusBackPara.{u} = (Planar.iotaR h).inv := by
  unfold dataValue slideTorusPara slideTorusBackPara Planar.iotaR Planar.slide tensorCompLeftInv
    tensorCompLeftHom TensorAssociator.tensorCompLeft
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofSym, evalParagraph_ofSymInv, Coh.refl_hom,
    Coh.whiskerLeft_hom, Coh.whiskerRight_hom, Coh.assoc_hom, Coh.assoc'_hom]
  rw [show N.evalParagraphWith _ _ _ _ _ assocCancelPara.{u} = _ from
      (dataValue_assocShiftPara D).1,
    show N.evalParagraphWith _ _ _ _ _ assocInsertPara.{u} = _ from (dataValue_assocShiftPara D).2,
    show N.evalParagraphWith _ _ _ _ _ frobeniusatorLeftPara.{u} = _ from
      (dataValue_frobeniusatorLeft D).1,
    show N.evalParagraphWith _ _ _ _ _ frobeniusatorLeftInvPara.{u} = _ from
      (dataValue_frobeniusatorLeft D).2]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Planar.frobeniusatorLeftIso, TensorAssociator.tensorHomIso]
  exact ⟨by bicategory, by bicategory⟩

/-- **`ε` is the value of a paragraph** in structure cells, the left Frobeniusators, the right
unitor, the associator and `u ◁ ε`. -/
theorem dataValue_loopClosePara (h : D.IsRibbon) :
    dataValue D loopClosePara.{u} = D.epsilon := by
  rw [epsilon_eq_loop D h]
  unfold dataValue loopClosePara loopClose tensorCompLeftInv TensorAssociator.tensorCompLeft
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv,
    Coh.refl_hom, Coh.whiskerLeft_hom, Coh.whiskerRight_hom, Coh.assoc_hom, Coh.assoc'_hom]
  rw [show N.evalParagraphWith _ _ _ _ _ unitOpenPara.{u} = _ from (dataValue_unitPara D).2,
    show N.evalParagraphWith _ _ _ _ _ unitClosePara.{u} = _ from (dataValue_unitPara D).1,
    show N.evalParagraphWith _ _ _ _ _ slideTorusPara.{u} = _ from
      (dataValue_slideTorusPara D h).1]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
    TensorAssociator.tensorHomIso]
  bicategory

/-- **`ε†` is the value of a paragraph** in structure cells, the left Frobeniusators, the right
unitor, the associator and `u ◁ ε†`. -/
theorem dataValue_loopOpenPara (h : D.IsRibbon) :
    dataValue D loopOpenPara.{u} = D.epsilonDagger := by
  rw [epsilonDagger_eq_loop D h]
  unfold dataValue loopOpenPara loopOpen tensorCompLeftHom TensorAssociator.tensorCompLeft
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv,
    Coh.refl_hom, Coh.whiskerLeft_hom, Coh.whiskerRight_hom, Coh.assoc_hom, Coh.assoc'_hom,
    Coh.left_hom, Coh.left'_hom]
  rw [show N.evalParagraphWith _ _ _ _ _ unitOpenPara.{u} = _ from (dataValue_unitPara D).2,
    show N.evalParagraphWith _ _ _ _ _ unitClosePara.{u} = _ from (dataValue_unitPara D).1,
    show N.evalParagraphWith _ _ _ _ _ slideTorusBackPara.{u} = _ from
      (dataValue_slideTorusPara D h).2]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

end BordismPresentation
