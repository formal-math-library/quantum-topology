/-
Paragraphs whose values are the cells which open and close a pair of legs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.CutPair
import Canon.Lemmas.BordismPresentation.Presentation.ReverseParagraph

/-!
# Paragraphs of a pair of legs cut open

The cells of `BordismPresentation.pairOpen` and `pairClose` are values of paragraphs in the
unitors `λ` and `ρ`, in `ε†`, `μ†` and in `ε`, `μ`; so `η` and `η†` are values of paragraphs in
these and in the left Frobeniusator.

## Main definitions

* `BordismPresentation.etaPara`, `BordismPresentation.etaDaggerPara`: the paragraphs, before and
  after the left Frobeniusator.

## Main results

* `BordismPresentation.dataValue_etaPara`, `BordismPresentation.dataValue_etaDaggerPara`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

open RibbonGen₁ RibbonGen₂ ParagraphCalculus

/-- The cup on the middle of three factors, as a sentence. -/
abbrev middleCup : BinarySentence RibbonGen₁.{u} (A.tensor (FreeMonoidalCategory.unit.tensor A))
    (A.tensor (A.tensor A)) :=
  (one A).tensor (RibbonGen₁.u.tensor (one A))

/-- The cap on the middle of three factors, as a sentence. -/
abbrev middleCap : BinarySentence RibbonGen₁.{u} (A.tensor (A.tensor A))
    (A.tensor (FreeMonoidalCategory.unit.tensor A)) :=
  (one A).tensor (RibbonGen₁.e.tensor (one A))

/-- The cup on the middle of three factors bracketed to the left, as a sentence. -/
abbrev middleCupLeft : BinarySentence RibbonGen₁.{u} ((A.tensor .unit).tensor A)
    ((A.tensor A).tensor A) :=
  ((one A).tensor RibbonGen₁.u).tensor (one A)

/-- The inverse associativity equivalence of `A`, `1`, `A`, as a sentence. -/
abbrev aUnitInv : BinarySentence RibbonGen₁.{u} (A.tensor (FreeMonoidalCategory.unit.tensor A))
    ((A.tensor .unit).tensor A) :=
  .word (.symInv (.assoc A .unit A))

/-- The cup before the inverse associativity equivalence, moved after it. -/
def cupShiftPara : Paragraph RibbonGen₂.{u} (aInv.comp middleCup) (middleCupLeft.comp aUnitInv) :=
  seq (leftUnitInv _) <|
    cohSeq (Paragraph.whiskerLeft (aInv.comp middleCup)
      (.ofSymInv (.counit (.assoc A .unit A)))) <|
    cohSeq (Paragraph.whiskerRight
      (Paragraph.whiskerLeft aInv (.ofSym (.assocNat (one A) RibbonGen₁.u (one A)))) aUnitInv) <|
    cohSeq (Paragraph.whiskerRight (.ofSymInv (.unit (.assoc A A A)))
      (middleCupLeft.comp aUnitInv)) <|
    rightUnitHom _

/-- The paragraph of `assocInvMiddleUnit`. -/
def middleUnitPara : Paragraph RibbonGen₂.{u} (((one A).tensor m).comp middleCup)
    (((m.tensor (one A)).comp aInv).comp middleCup) :=
  seq (Paragraph.whiskerRight (leftUnitInv _) middleCup) <|
    cohSeq (Paragraph.whiskerRight (Paragraph.whiskerLeft ((one A).tensor m)
      (.ofSymInv (.counit (.assoc A A A)))) middleCup) <|
    cohSeq (Paragraph.whiskerLeft (((one A).tensor m).comp a) cupShiftPara) <|
    cohSeq (Paragraph.whiskerRight (cohSeq (Paragraph.whiskerLeft ((one A).tensor m)
        (.ofSymInv (.assocNat (one A) RibbonGen₁.u (one A)))) <|
      cohSeq (Paragraph.whiskerRight (seq (tensorCompLeftInv A (RibbonGen₁.u.tensor (one A)) m)
        ((Paragraph.idCell (one A)).tensor (.ofGen .lam))) aUnit) <|
      seq middleUnitorPara <|
      seq ((Paragraph.ofGen .rhoInv).tensor (.idCell (one A)))
        (tensorCompRightHom ((one A).tensor RibbonGen₁.u) m A)) aUnitInv) <|
    cohSeq (Paragraph.whiskerLeft (m.tensor (one A)) (reversePara cupShiftPara)) <|
    assocHom _ _ _

/-- The paragraph of `cutOpen`. -/
def cutOpenPara : Paragraph RibbonGen₂.{u} (one (A.tensor (A.tensor A)))
    (middleCup.comp middleCap) :=
  ParagraphCalculus.leftTensorUnit A (ParagraphCalculus.rightTensorUnit (.ofGen .muDagger) A)

/-- The paragraph of `cutClose`. -/
def cutClosePara : Paragraph RibbonGen₂.{u} (middleCup.comp middleCap)
    (one (A.tensor (A.tensor A))) :=
  ParagraphCalculus.leftTensorCounit A (ParagraphCalculus.rightTensorCounit (.ofGen .mu) A)

/-- The paragraph which gives `η` before the left Frobeniusator. -/
def etaPara : Paragraph RibbonGen₂.{u} (one (A.tensor A))
    (((m.tensor (one A)).comp aInv).comp ((one A).tensor Δ)) :=
  cohSeq (ParagraphCalculus.leftTensorUnit A (.ofGen .epsilonDagger)) <|
    cohSeq (Paragraph.whiskerRight
      (Paragraph.whiskerLeft ((one A).tensor m) cutOpenPara) ((one A).tensor Δ)) <|
    cohSeq (Paragraph.whiskerRight middleUnitPara (middleCap.comp ((one A).tensor Δ))) <|
    cohSeq (Paragraph.whiskerRight (Paragraph.whiskerLeft ((m.tensor (one A)).comp aInv)
      cutClosePara) ((one A).tensor Δ)) <|
    Paragraph.whiskerRight (leftUnitHom ((m.tensor (one A)).comp aInv)) ((one A).tensor Δ)

/-- The paragraph which gives `η†` after the inverse of the left Frobeniusator. -/
def etaDaggerPara : Paragraph RibbonGen₂.{u}
    (((m.tensor (one A)).comp aInv).comp ((one A).tensor Δ)) (one (A.tensor A)) :=
  seq (Paragraph.whiskerRight (leftUnitInv _) ((one A).tensor Δ)) <|
    cohSeq (Paragraph.whiskerRight (Paragraph.whiskerLeft ((m.tensor (one A)).comp aInv)
      cutOpenPara) ((one A).tensor Δ)) <|
    cohSeq (Paragraph.whiskerRight (reversePara middleUnitPara)
      (middleCap.comp ((one A).tensor Δ))) <|
    cohSeq (Paragraph.whiskerRight
      (Paragraph.whiskerLeft ((one A).tensor m) cutClosePara) ((one A).tensor Δ)) <|
    cohSeq (Paragraph.whiskerRight (leftUnitHom ((one A).tensor m)) ((one A).tensor Δ))
      (ParagraphCalculus.leftTensorCounit A (.ofGen .epsilon))

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The paragraph of the cup moved after the associativity equivalence has for value the
comparison of the cup before and after it. -/
theorem dataValue_cupShiftPara :
    dataValue D cupShiftPara.{u} = (carriedShift (N.monoidal.assocUnitIso _ _ _)
      (N.monoidal.assocCounitIso D.obj N.monoidal.tensorUnit.unit D.obj)
      (N.monoidal.assocNat (𝟙 D.obj) D.unit (𝟙 D.obj))).hom := by
  unfold dataValue cupShiftPara carriedShift
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_ofSym, evalParagraph_ofSymInv, Coh.refl_hom,
    Coh.whiskerLeft_hom, Coh.whiskerRight_hom, Coh.assoc_hom, Coh.assoc'_hom,
    Coh.right_hom, Coh.right'_hom]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolUnit, SymMonBicat.evalSymbolCounit]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The paragraph of the cup moved after the associativity equivalence has no generators. -/
theorem gensReversible_cupShiftPara : GensReversible D cupShiftPara.{u} := by
  simp [cupShiftPara, gensReversible_seq, GensReversible, AtomGensReversible,
    Paragraph.whiskerLeft, Paragraph.whiskerRight, Paragraph.idCell, Paragraph.ofSym,
    Paragraph.ofSymInv]

/-- The paragraph of the cup moved after the associativity equivalence, read backwards, has the
inverse value. -/
theorem dataValue_reverse_cupShiftPara :
    dataValue D (reversePara cupShiftPara.{u}) = (carriedShift (N.monoidal.assocUnitIso _ _ _)
      (N.monoidal.assocCounitIso D.obj N.monoidal.tensorUnit.unit D.obj)
      (N.monoidal.assocNat (𝟙 D.obj) D.unit (𝟙 D.obj))).inv :=
  dataValue_reversePara_eq D (gensReversible_cupShiftPara D) (dataValue_cupShiftPara D)

/-- The paragraph of the middle unit has for value the comparison of the two products. -/
theorem dataValue_middleUnitPara :
    dataValue D middleUnitPara.{u} = (assocInvMiddleUnit D).hom := by
  unfold dataValue middleUnitPara tensorCompLeftInv tensorCompRightHom
    assocInvMiddleUnit carriedInverse TensorAssociator.tensorCompLeft
    TensorAssociator.tensorCompRight
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym,
    evalParagraph_ofSymInv, Coh.refl_hom, Coh.whiskerLeft_hom, Coh.whiskerRight_hom,
    Coh.assoc_hom, Coh.assoc'_hom]
  rw [show N.evalParagraphWith _ _ _ _ _ cupShiftPara.{u} = _ from dataValue_cupShiftPara D,
    show N.evalParagraphWith _ _ _ _ _ (reversePara cupShiftPara.{u}) = _ from
      dataValue_reverse_cupShiftPara D,
    show N.evalParagraphWith _ _ _ _ _ middleUnitorPara.{u} = _ from dataValue_middleUnitor D]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolCounit]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, TensorAssociator.tensorHomIso]
  bicategory

/-- The generators of the paragraph of the middle unit are invertible. -/
theorem gensReversible_middleUnitPara : GensReversible D middleUnitPara.{u} := by
  have h := gensReversible_cupShiftPara.{w, v, u₁, u} D
  have h' := gensReversible_reversePara D _ h
  simp [middleUnitPara, middleUnitorPara, rightUnitCancelPara, rightUnitCancelInvPara,
    rightUnitInsertPara, tensorCompLeftInv, tensorCompRightHom, h, h', gensReversible_seq,
    GensReversible, AtomGensReversible, dataHom₂, reverseGen, Paragraph.whiskerLeft,
    Paragraph.whiskerRight, Paragraph.tensor, Paragraph.idCell, Paragraph.ofSym,
    Paragraph.ofSymInv, Paragraph.ofGen]
  exact ⟨⟨D.leftUnit.hom_inv_id, D.leftUnit.inv_hom_id⟩, D.rightUnit.inv_hom_id,
    D.rightUnit.hom_inv_id⟩

/-- The paragraph of the middle unit, read backwards, has the inverse value. -/
theorem dataValue_reverse_middleUnitPara :
    dataValue D (reversePara middleUnitPara.{u}) = (assocInvMiddleUnit D).inv :=
  dataValue_reversePara_eq D (gensReversible_middleUnitPara D) (dataValue_middleUnitPara D)

/-- The paragraphs of the cut have for values the cells which cut and close. -/
theorem dataValue_cutPara :
    dataValue D cutOpenPara.{u} = cutOpen D ∧ dataValue D cutClosePara.{u} = cutClose D := by
  unfold dataValue cutOpenPara cutClosePara cutOpen cutClose ParagraphCalculus.leftTensorUnit
    ParagraphCalculus.leftTensorCounit ParagraphCalculus.rightTensorUnit
    ParagraphCalculus.rightTensorCounit tensorCompLeftHom tensorCompLeftInv tensorCompRightHom
    tensorCompRightInv TensorAssociator.leftTensorUnit TensorAssociator.leftTensorCounit
    TensorAssociator.rightTensorUnit TensorAssociator.rightTensorCounit
    TensorAssociator.tensorCompLeft TensorAssociator.tensorCompRight
  simp only [evalParagraph_seq, evalParagraph_tensor, evalParagraph_ofGen,
    evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    TensorAssociator.tensorHomIso]
  exact ⟨by bicategory, by bicategory⟩

/-- The paragraph before the left Frobeniusator opens a pair and joins its cut leg. -/
theorem dataValue_etaPara :
    dataValue D etaPara.{u} =
      pairOpen D ⊗≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ cutClose D ▷
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ⊗≫
          𝟙 (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
            N.monoidal.tensorHom D.mul (𝟙 D.obj)) := by
  unfold dataValue etaPara pairOpen ParagraphCalculus.leftTensorUnit tensorCompLeftHom
    TensorAssociator.leftTensorUnit TensorAssociator.tensorCompLeft
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym,
    evalParagraph_ofSymInv, Coh.refl_hom, Coh.whiskerLeft_hom, Coh.whiskerRight_hom,
    Coh.assoc_hom, Coh.assoc'_hom, Coh.left'_hom]
  rw [show N.evalParagraphWith _ _ _ _ _ cutOpenPara.{u} = _ from (dataValue_cutPara D).1,
    show N.evalParagraphWith _ _ _ _ _ cutClosePara.{u} = _ from (dataValue_cutPara D).2,
    show N.evalParagraphWith _ _ _ _ _ middleUnitPara.{u} = _ from dataValue_middleUnitPara D]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    TensorAssociator.tensorHomIso]
  bicategory

/-- The paragraph after the inverse of the left Frobeniusator closes the pair of a cut leg. -/
theorem dataValue_etaDaggerPara :
    dataValue D etaDaggerPara.{u} =
      𝟙 (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
          N.monoidal.tensorHom D.mul (𝟙 D.obj)) ⊗≫
        N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ cutOpen D ▷
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ⊗≫
          pairClose D := by
  unfold dataValue etaDaggerPara pairClose ParagraphCalculus.leftTensorCounit tensorCompLeftInv
    TensorAssociator.leftTensorCounit TensorAssociator.tensorCompLeft
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym,
    evalParagraph_ofSymInv, Coh.refl_hom, Coh.whiskerLeft_hom, Coh.whiskerRight_hom,
    Coh.assoc_hom, Coh.assoc'_hom]
  rw [show N.evalParagraphWith _ _ _ _ _ cutOpenPara.{u} = _ from (dataValue_cutPara D).1,
    show N.evalParagraphWith _ _ _ _ _ cutClosePara.{u} = _ from (dataValue_cutPara D).2,
    show N.evalParagraphWith _ _ _ _ _ (reversePara middleUnitPara.{u}) = _ from
      dataValue_reverse_middleUnitPara D]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
    TensorAssociator.tensorHomIso]
  bicategory

/-- **`η` is the value of a paragraph**: a pair opened, joined, then the left Frobeniusator. -/
theorem dataValue_seq_etaPara (h : D.IsRibbon) :
    dataValue D (seq etaPara.{u} frobeniusatorLeftPara) = D.eta := by
  rw [show dataValue D (seq etaPara.{u} frobeniusatorLeftPara) =
      dataValue D etaPara.{u} ≫ dataValue D frobeniusatorLeftPara from
        evalParagraph_seq _ _ _ _ _ _ _ _, dataValue_etaPara,
    (dataValue_frobeniusatorLeft D).1]
  exact (by bicategory : _ = _).trans (eta_eq_pairOpen D h).symm

/-- **`η†` is the value of a paragraph**: the left Frobeniusator undone, the pair closed. -/
theorem dataValue_seq_etaDaggerPara (h : D.IsRibbon) :
    dataValue D (seq frobeniusatorLeftInvPara etaDaggerPara.{u}) = D.etaDagger := by
  rw [show dataValue D (seq frobeniusatorLeftInvPara etaDaggerPara.{u}) =
      dataValue D frobeniusatorLeftInvPara ≫ dataValue D etaDaggerPara.{u} from
        evalParagraph_seq _ _ _ _ _ _ _ _, dataValue_etaDaggerPara,
    (dataValue_frobeniusatorLeft D).2]
  exact (by bicategory : _ = _).trans (etaDagger_eq_pairClose D h).symm

end BordismPresentation
