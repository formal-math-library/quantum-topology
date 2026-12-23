/-
Anomaly-free modular data as models of the anomaly-free modular presentation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.Bicategory.ModularModelData

/-!
# Models of the anomaly-free modular presentation and anomaly-free modular objects

Data `D : ModularObjectData N` give a value to every generator of the anomaly-free modular
presentation `O`.  The paragraphs of each relation of `O` have equal values exactly when the
corresponding equation of `ModularObjectData.IsAnomalyFree` holds, so that anomaly-free modular
objects and models of `O` are the same thing.

* `BordismPresentation.forall_rel_iff`: all relations of `O` hold for `D` exactly when `D` is an
  anomaly-free modular object.
* `BordismPresentation.modelOfData`: the model of `O` of an anomaly-free modular object.
* `BordismPresentation.dataOfModel`, `BordismPresentation.isAnomalyFree_dataOfModel`: the data
  of a model form an anomaly-free modular object.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace BordismPresentation

open RibbonGen₁ RibbonGen₂ ParagraphCalculus

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The value of a generating 1-morphism for the data `D`. -/
def dataHom : {a b : FreeMonoidalCategory PUnit.{u + 1}} → RibbonGen₁.{u} a b →
    (N.evalWord (fun _ => D.obj) a ⟶ N.evalWord (fun _ => D.obj) b)
  | _, _, .pants => D.mul
  | _, _, .copants => D.comul
  | _, _, .cup => D.unit
  | _, _, .cap => D.counit

/-- The value of a generating 2-morphism for the data `D`. -/
def dataHom₂ : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence RibbonGen₁.{u} a b} → RibbonGen₂ f g →
      (N.evalSentence (fun _ => D.obj) (dataHom D) f ⟶
        N.evalSentence (fun _ => D.obj) (dataHom D) g)
  | _, _, _, _, .alpha => D.assoc.hom
  | _, _, _, _, .alphaInv => D.assoc.inv
  | _, _, _, _, .lam => D.leftUnit.hom
  | _, _, _, _, .lamInv => D.leftUnit.inv
  | _, _, _, _, .rho => D.rightUnit.hom
  | _, _, _, _, .rhoInv => D.rightUnit.inv
  | _, _, _, _, .beta => D.braid.hom
  | _, _, _, _, .betaInv => D.braid.inv
  | _, _, _, _, .theta => D.twist.hom
  | _, _, _, _, .thetaInv => D.twist.inv
  | _, _, _, _, .eta => D.eta
  | _, _, _, _, .epsilon => D.epsilon
  | _, _, _, _, .etaDagger => D.etaDagger
  | _, _, _, _, .epsilonDagger => D.epsilonDagger
  | _, _, _, _, .nu => D.nu
  | _, _, _, _, .mu => D.mu
  | _, _, _, _, .nuDagger => D.nuDagger
  | _, _, _, _, .muDagger => D.muDagger

/-- The value of a paragraph for the data `D`. -/
abbrev dataValue {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p : Paragraph RibbonGen₂.{u} f g) :
    N.evalSentence (fun _ => D.obj) (dataHom D) f ⟶
      N.evalSentence (fun _ => D.obj) (dataHom D) g :=
  N.evalParagraph (fun _ => D.obj) (dataHom D) (dataHom₂ D) p

/-- The values of the two pentagon paragraphs are equal exactly when the pentagon law holds. -/
theorem dataValue_pentagon_iff :
    dataValue D pentagonLeftPara.{u} = dataValue D pentagonRightPara.{u} ↔
      Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc := by
  unfold dataValue pentagonLeftPara pentagonRightPara tensorCompLeftInv tensorCompLeftHom
    tensorCompRightInv tensorCompRightHom ParagraphCalculus.tensorInterchange₂
      ParagraphCalculus.tensorInterchange
    Pseudomonoid.PentagonLaw TensorAssociator.tensorRightIso₂₃ TensorAssociator.tensorLeftIso₂₃
    TensorAssociator.tensorInterchange₂ TensorAssociator.tensorCompLeft
    TensorAssociator.tensorCompRight TensorAssociator.tensorInterchange
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, TensorAssociator.tensorHomIso]
  refine Eq.congr ?_ ?_ <;> bicategory

/-- The values of the two hexagon paragraphs are equal exactly when the hexagon law holds. -/
theorem dataValue_hexagon_iff :
    dataValue D hexagonLeftPara.{u} = dataValue D hexagonRightPara.{u} ↔
      BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid := by
  unfold dataValue hexagonLeftPara hexagonRightPara tensorCompLeftHom tensorCompRightHom
    BalancedPseudomonoid.HexagonLaw TensorAssociator.tensorCompLeft
    TensorAssociator.tensorCompRight
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    TensorAssociator.tensorHomIso]
  refine Eq.congr ?_ ?_ <;> bicategory

/-- The values of the two second hexagon paragraphs are equal exactly when the second hexagon
law holds. -/
theorem dataValue_hexagon'_iff :
    dataValue D secondHexagonLeftPara.{u} = dataValue D secondHexagonRightPara.{u} ↔
      BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid := by
  unfold dataValue secondHexagonLeftPara secondHexagonRightPara assocInvPara tensorCompLeftHom
    tensorCompRightHom BalancedPseudomonoid.HexagonLaw' Pseudomonoid.assocInv
    TensorAssociator.tensorCompLeft TensorAssociator.tensorCompRight
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolCounit]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, TensorAssociator.tensorHomIso]
  refine Eq.congr ?_ ?_ <;> bicategory

/-- The values of the two balance paragraphs are equal exactly when the balance law holds. -/
theorem dataValue_balance_iff :
    dataValue D balanceLeftPara.{u} = dataValue D balanceRightPara.{u} ↔
      BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist := by
  unfold dataValue balanceLeftPara balanceRightPara BalancedPseudomonoid.BalanceLaw
    BalancedPseudomonoid.doubleBraid
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, TensorAssociator.tensorHomIso]
  refine Eq.congr ?_ ?_ <;> bicategory

/-- A 2-cell conjugated by an isomorphism `R ≫ R' ≅ 𝟙`, and padded by a cancelling pair, is the
2-cell itself. -/
private theorem conj_cancel {B : Type u₁} [Bicategory.{w, v} B] {a b : B} {R : a ⟶ b}
    {R' : b ⟶ a} (C : 𝟙 a ≅ R ≫ R') (E : R' ≫ R ≅ 𝟙 b) {X : a ⟶ b} (μ : X ⟶ R) :
    (λ_ X).inv ≫ C.hom ▷ X ≫ (α_ R R' X).hom ≫ R ◁ ((R' ◁ μ ≫ E.hom) ≫ E.inv) ≫
      (α_ R R' R).inv ≫ C.inv ▷ R ≫ (λ_ R).hom = μ := by
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc _ = (λ_ X).inv ≫ C.hom ▷ X ≫ (R ≫ R') ◁ μ ≫ C.inv ▷ R ≫ (λ_ R).hom := by bicategory
    _ = (λ_ X).inv ≫ 𝟙 a ◁ μ ≫ (C.hom ▷ R ≫ C.inv ▷ R) ≫ (λ_ R).hom := by
      rw [← whisker_exchange_assoc]; simp only [Category.assoc]
    _ = μ := by rw [← comp_whiskerRight, Iso.hom_inv_id]; bicategory

/-- The value of the transported middle 2-unitor paragraph is the middle 2-unitor. -/
theorem dataValue_middleUnitor :
    dataValue D middleUnitorPara.{u} = (N.monoidal.twoUnitors.middleApp D.obj D.obj).hom := by
  unfold dataValue middleUnitorPara rightUnitCancelPara rightUnitCancelInvPara rightUnitInsertPara
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolUnit, SymMonBicat.evalSymbolCounit,
    SymMonBicat.middleUnitorIso]
  dsimp +instances only [SymMonBicat.evalWord]
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    whiskerLeftIso_hom, TensorAssociator.tensorHomIso]
  refine Eq.trans ?_ (conj_cancel
    ((N.monoidal.tensorIdIso _ D.obj).symm ≪≫
      N.monoidal.tensorHomIso (N.monoidal.tensorUnit.rightUnitor.unitAppIso D.obj)
        (λ_ (𝟙 D.obj)).symm ≪≫
      (tensorator N.monoidal.tensor (N.monoidal.tensorUnit.rApp D.obj) (N.rightUnitorInvApp D.obj)
        (𝟙 D.obj) (𝟙 D.obj)).symm)
    (tensorator N.monoidal.tensor (N.rightUnitorInvApp D.obj) (N.monoidal.tensorUnit.rApp D.obj)
        (𝟙 D.obj) (𝟙 D.obj) ≪≫
      N.monoidal.tensorHomIso (N.monoidal.tensorUnit.rightUnitor.counitAppIso D.obj)
        (λ_ (𝟙 D.obj)) ≪≫
      N.monoidal.tensorIdIso D.obj D.obj) _)
  dsimp only [Iso.trans, Iso.symm, TensorAssociator.tensorHomIso]
  simp only [Category.assoc]
  erw [Category.assoc]
  rfl

/-- The values of the two triangle paragraphs are equal exactly when the triangle law holds. -/
theorem dataValue_triangle_iff :
    dataValue D triangleLeftPara.{u} = dataValue D triangleRightPara.{u} ↔
      Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
        D.rightUnit := by
  unfold dataValue triangleLeftPara triangleRightPara tensorCompLeftInv tensorCompRightInv
    Pseudomonoid.TriangleLaw TensorAssociator.tensorCompLeft TensorAssociator.tensorCompRight
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    TensorAssociator.tensorHomIso]
  rw [show N.evalParagraphWith _ _ _ _ _ middleUnitorPara.{u} = _ from dataValue_middleUnitor D]
  refine Eq.congr ?_ ?_ <;> bicategory

/-- The paragraph of the unit relation of the twist has for value `u ◁ θ`. -/
theorem dataValue_twistUnit :
    dataValue D (Paragraph.whiskerRight (.ofGen RibbonGen₂.theta.{u}) RibbonGen₁.u) =
      D.unit ◁ D.twist.hom := by
  unfold dataValue
  refine (evalParagraph_whiskerRight _ _ _ _ _ _ _ _).trans ?_
  rfl

/-- The paragraphs of the left Frobeniusator and of its inverse have for values the left
Frobeniusator of the data and its inverse. -/
theorem dataValue_frobeniusatorLeft :
    dataValue D frobeniusatorLeftPara.{u} = D.frobeniusatorLeft ∧
      dataValue D frobeniusatorLeftInvPara.{u} = D.frobeniusatorLeftInv := by
  unfold dataValue frobeniusatorLeftPara frobeniusatorLeftInvPara tensorCompLeftInv
    tensorCompLeftHom ModularObjectData.frobeniusatorLeft ModularObjectData.frobeniusatorLeftInv
    TensorAssociator.leftTensorCounit TensorAssociator.leftTensorUnit
    TensorAssociator.tensorCompLeft
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolCounit]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv]
  exact ⟨by bicategory, by bicategory⟩

/-- The paragraphs of the right Frobeniusator and of its inverse have for values the right
Frobeniusator of the data and its inverse. -/
theorem dataValue_frobeniusatorRight :
    dataValue D frobeniusatorRightPara.{u} = D.frobeniusatorRight ∧
      dataValue D frobeniusatorRightInvPara.{u} = D.frobeniusatorRightInv := by
  unfold dataValue frobeniusatorRightPara frobeniusatorRightInvPara tensorCompRightInv
    tensorCompRightHom ModularObjectData.frobeniusatorRight ModularObjectData.frobeniusatorRightInv
    TensorAssociator.rightTensorCounit TensorAssociator.rightTensorUnit
    TensorAssociator.tensorCompRight
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv]
  exact ⟨by bicategory, by bicategory⟩

/-- The values of the two sides of the Ribbon relation are the two sides of the Ribbon law. -/
theorem dataValue_ribbon :
    dataValue D (Paragraph.whiskerLeft (RibbonGen₁.e.comp m)
        (Paragraph.tensor (.ofGen RibbonGen₂.theta.{u}) (.idCell (one A)))) =
      tensorMap₂ N.monoidal.tensor D.twist.hom (𝟙 (𝟙 D.obj)) ▷ (D.mul ≫ D.counit) ∧
    dataValue D (Paragraph.whiskerLeft (RibbonGen₁.e.comp m)
        (Paragraph.tensor (.idCell (one A)) (.ofGen RibbonGen₂.theta.{u}))) =
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.twist.hom ▷ (D.mul ≫ D.counit) := by
  unfold dataValue
  exact ⟨(evalParagraph_whiskerLeft _ _ _ _ _ _ _ _).trans rfl,
    (evalParagraph_whiskerLeft _ _ _ _ _ _ _ _).trans rfl⟩

/-- The value of the bubble paragraph is the bubble of the data. -/
theorem dataValue_bubble (x y : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    dataValue D (RibbonGen₂.bubble x y) = D.bubble (dataValue D x) (dataValue D y) := by
  unfold dataValue RibbonGen₂.bubble RibbonGen₂.tensorLoop ModularObjectData.bubble
  simp only [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With,
    SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
  bicategory

/-- The value of the anomaly paragraph is the anomaly of the data. -/
theorem dataValue_anomaly : dataValue D RibbonGen₂.anomaly.{u} = D.anomaly := by
  unfold dataValue RibbonGen₂.anomaly RibbonGen₂.handleTwist RibbonGen₂.tensorLoop
    ModularObjectData.anomaly ModularObjectData.bubble
  simp only [RibbonGen₂.inSphere, SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf,
    SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
  bicategory

/-- The two paragraphs of a parallel pair have equal values for the data `D`. -/
def HoldsFor (P : RibbonGen₂.ParallelPair.{u}) : Prop :=
  dataValue D P.2.2.2.2.1 = dataValue D P.2.2.2.2.2

/-- The two zig-zag relations of a unit and a counit hold for the data exactly when the zig-zag
equations of their values hold. -/
theorem forall_zigzags_iff {v w : FreeMonoidalCategory PUnit.{u + 1}}
    (f : BinarySentence RibbonGen₁.{u} v w) (g : BinarySentence RibbonGen₁.{u} w v)
    (x : RibbonGen₂ (one v) (g.comp f)) (y : RibbonGen₂ (f.comp g) (one w)) :
    (zigzags f g x y).Forall (HoldsFor D) ↔
      leftZigzag (dataHom₂ D x) (dataHom₂ D y) = (λ_ _).hom ≫ (ρ_ _).inv ∧
        rightZigzag (dataHom₂ D x) (dataHom₂ D y) = (ρ_ _).hom ≫ (λ_ _).inv := by
  simp only [zigzags, List.Forall, HoldsFor]
  refine and_congr (Eq.congr ?_ ?_) (Eq.congr ?_ ?_)
  · exact evalParagraph_leftZigzagPara _ _ _ _ _ _ _ _ _ _
  · exact (evalParagraph_unitSwapPara _ _ _ _ _ _ f g).1
  · exact evalParagraph_rightZigzagPara _ _ _ _ _ _ _ _ _ _
  · exact (evalParagraph_unitSwapPara _ _ _ _ _ _ f g).2

/-- Every relation of the ribbon presentation holds for the data exactly when the data satisfy
the equations of the ribbon presentation. -/
theorem forall_relations_iff : relations.{u}.Forall (HoldsFor D) ↔ D.IsRibbon := by
  rw [relations_eq]
  simp only [List.forall_append, forall_zigzags_iff]
  simp only [inversePair, List.Forall, HoldsFor]
  have hw := dataValue_twistUnit.{w, v, u₁, u} D
  have hfl := dataValue_frobeniusatorLeft.{w, v, u₁, u} D
  have hfr := dataValue_frobeniusatorRight.{w, v, u₁, u} D
  have hr := dataValue_ribbon.{w, v, u₁, u} D
  have hmu : dataValue D RibbonGen₂.muLoop.{u} = D.muDagger ≫ D.mu := rfl
  unfold ModularObjectData.IsRibbon ModularObjectData.RigidityLaw ModularObjectData.RibbonLaw
    ModularObjectData.BiadjointLaw ModularObjectData.PivotalityLaw
  simp only [dataValue_pentagon_iff, dataValue_triangle_iff, dataValue_hexagon_iff,
    dataValue_hexagon'_iff, dataValue_balance_iff, dataValue_bubble, hmu, evalParagraph_seq, hw,
    hfl.1, hfl.2, hfr.1, hfr.2, hr.1, hr.2, evalParagraph_idCell]
  have inv : ∀ {a b : N.carrier} {f g : a ⟶ b} (e : f ≅ g),
      e.hom ≫ e.inv = 𝟙 f ∧ e.inv ≫ e.hom = 𝟙 g := fun e => ⟨e.hom_inv_id, e.inv_hom_id⟩
  have := inv D.assoc
  have := inv D.leftUnit
  have := inv D.rightUnit
  have := inv D.braid
  have := inv D.twist
  tauto

/-- Every relation of the anomaly-free modular presentation holds for the data exactly when the
data form an anomaly-free modular object. -/
theorem forall_rel_iff :
    (∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
        (p q : Paragraph RibbonGen₂.{u} f g), anomalyFreeModularPresentation.{u}.rel p q →
          dataValue D p = dataValue D q) ↔ D.IsAnomalyFree := by
  simp only [anomalyFree_rel_iff]
  constructor
  · intro h
    refine ⟨⟨(forall_relations_iff D).1 (List.forall_iff_forall_mem.2 ?_), ?_, ?_⟩, ?_⟩
    · rintro ⟨a, b, f, g, p, q⟩ hx
      exact h p q (.inl (.inl hx))
    · exact (dataValue_bubble D _ _).symm.trans (h _ _ (.inl (.inr (.inl rfl))))
    · exact (dataValue_bubble D _ _).symm.trans (h _ _ (.inl (.inr (.inr rfl))))
    · exact (dataValue_anomaly D).symm.trans (h _ _ (.inr rfl))
  · rintro ⟨⟨hR, hM, hM'⟩, hA⟩ a b f g p q ((hx | hx | hx) | hx)
    · exact List.forall_iff_forall_mem.1 ((forall_relations_iff D).2 hR) _ hx
    · cases hx
      exact (dataValue_bubble D _ _).trans hM
    · cases hx
      exact (dataValue_bubble D _ _).trans hM'
    · cases hx
      exact (dataValue_anomaly D).trans hA

/-- An anomaly-free modular object is a model of the anomaly-free modular presentation: the
generators have for values the cells of the data. -/
def modelOfData (hD : D.IsAnomalyFree) : anomalyFreeModularPresentation.{u}.Model N where
  obj _ := D.obj
  hom := dataHom D
  hom₂ := dataHom₂ D
  rel_eq p q h := (forall_rel_iff D).2 hD p q h

omit D in
/-- Values of the generators which are those of the data give every paragraph the value of the
data. -/
theorem evalParagraph_heq_dataValue (D : ModularObjectData N)
    (hom : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}, RibbonGen₁.{u} a b →
      (N.evalWord (fun _ => D.obj) a ⟶ N.evalWord (fun _ => D.obj) b))
    (hom₂ : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
      {f g : BinarySentence RibbonGen₁.{u} a b}, RibbonGen₂ f g →
        (N.evalSentence (fun _ => D.obj) hom f ⟶ N.evalSentence (fun _ => D.obj) hom g))
    (e : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} (x : RibbonGen₁.{u} a b),
      hom x = dataHom D x)
    (e₂ : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
      (x : RibbonGen₂ f g), HEq (hom₂ x) (dataHom₂ D x))
    {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
    (p : Paragraph RibbonGen₂.{u} f g) :
    HEq (N.evalParagraph (fun _ => D.obj) hom hom₂ p) (dataValue D p) := by
  obtain rfl : @hom = @dataHom _ D := by
    funext a b x
    exact e x
  obtain rfl : @hom₂ = @dataHom₂ _ D := by
    funext a b f g x
    exact eq_of_heq (e₂ x)
  rfl

omit D in
/-- The values of the generators under a model of the anomaly-free modular presentation, as data
of a modular object. -/
def dataOfModel (φ : anomalyFreeModularPresentation.{u}.Model N) : ModularObjectData N :=
  SymmetricMonoidalPresentation.Model.modularObjectData
    (κ := { obj := φ.obj, hom := φ.hom, hom₂ := φ.hom₂,
            rel_eq := fun p q h => φ.rel_eq p q (anomalyFree_rel_of_modular h) })

omit D in
/-- The data of a model of the anomaly-free modular presentation form an anomaly-free modular
object. -/
theorem isAnomalyFree_dataOfModel (φ : anomalyFreeModularPresentation.{u}.Model N) :
    (dataOfModel φ).IsAnomalyFree := by
  refine (forall_rel_iff (dataOfModel φ)).1 fun {a b f g} p q h => ?_
  have hv : ∀ r : Paragraph RibbonGen₂.{u} f g,
      HEq (φ.paragraph r) (dataValue (dataOfModel φ) r) := fun r =>
    evalParagraph_heq_dataValue (dataOfModel φ) φ.hom φ.hom₂
      (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) r
  exact eq_of_heq ((hv p).symm.trans ((heq_of_eq (φ.rel_eq p q h)).trans (hv q)))

end BordismPresentation
