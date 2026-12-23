/-
Tests for the composites II and A of the modular presentation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularTwists
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation.Sanity
import Canon.Lemmas.Bicategory.FreeSymmetric.FreeModel
import Canon.Lemmas.Bicategory.CatBiproductData
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Position
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.TorusMate

namespace ModularTwistsSanity

open CategoryTheory Bicategory

universe w v u₁ u

section Circles

open CatCartesian.BiproductModel

/-- In the data of direct sums with `θ = 2` the four circles of `m ≫ Δ` are the two inputs and two
copies of their sum.  II multiplies the second summand of the first copy by `2` and leaves only
the second summand in the second copy: the twist sits on the circle between the copants and the
pants, neither on the first input, which it leaves alone, nor on the second output. -/
theorem onPair_dehnTwistII :
    onPair data.dehnTwistII (1, 0) = ((1, 0), (0, 0)) ∧
      onPair data.dehnTwistII (0, 1) = ((0, 2), (0, 1)) := by
  decide +kernel

/-- In the same data II⁻¹ divides the second summand of the first copy by `2`. -/
theorem onPair_dehnTwistIIInv :
    onPair data.dehnTwistIIInv (1, 0) = ((1, 0), (0, 0)) ∧
      onPair data.dehnTwistIIInv (0, 1) = ((0, 1 / 2), (0, 1)) := by
  decide +kernel

/-- In the same data A is the transvection `(a, b) ↦ (a, a / 2 + b)` of the two circles of the
twice-punctured torus: `ε†` opens below, the inverse twist halves the copy of the first circle
that reaches the second, and `ε` closes above.  With `ε†` above and `ε` below it would be
`(a, b) ↦ (a + b / 2, b)`, and with II in place of its inverse `(a, b) ↦ (a, 2a + b)`. -/
theorem onTorus_dehnTwistA :
    onTorus data.dehnTwistA (1, 0) = (1, 1 / 2) ∧ onTorus data.dehnTwistA (0, 1) = (0, 1) := by
  decide +kernel

/-- Without Rigidity II need not be invertible: in the data of direct sums II followed by II⁻¹
does not fix a vector of the second copy. -/
theorem not_isInverse_dehnTwistII :
    data.dehnTwistII ≫ data.dehnTwistIIInv ≠ 𝟙 _ := fun h =>
  absurd (congrArg (fun x => onPair x (1, 0)) h) (by decide +kernel)

end Circles

section Scalars

open IntegerModel ModularPresentationSanity

variable (D : ModularObjectData intSym.{0})

/-- In the integer model II carries the value of the twist when the Rigidity relations hold. -/
theorem val_dehnTwistII (h : D.RigidityLaw) : val D.dehnTwistII = val D.twist.hom := by
  have h' := congrArg val h.1.2
  simp [ModularObjectData.dehnTwistII, ModularObjectData.middleCircle,
    ModularObjectData.factorLoop, bicategoricalComp, val_comp, val_id, val_whiskerLeft,
    val_whiskerRight, val_leftUnitor, val_inv, val_tensorMap₂, val_tensorIdIso] at h' ⊢
  omega

/-- In the integer model A carries the values of `ε†` and `ε` less that of the twist when the
Rigidity relations hold. -/
theorem val_dehnTwistA (h : D.RigidityLaw) :
    val D.dehnTwistA = val D.epsilonDagger + val D.epsilon - val D.twist.hom := by
  have h' := congrArg val h.1.2
  simp [ModularObjectData.dehnTwistA, ModularObjectData.dehnTwistIIInv,
    ModularObjectData.middleCircle, ModularObjectData.factorLoop, bicategoricalComp, val_comp,
    val_id, val_whiskerLeft, val_whiskerRight, val_associator, val_leftUnitor, val_rightUnitor,
    val_inv, val_tensorMap₂, val_tensorIdIso] at h' ⊢
  omega

/-- In the integer model II⁻¹ carries the negative of the value of the twist when the Rigidity
relations hold. -/
theorem val_dehnTwistIIInv (h : D.RigidityLaw) :
    val D.dehnTwistIIInv = - val D.twist.hom := by
  have h' := congrArg val h.1.2
  simp [ModularObjectData.dehnTwistIIInv, ModularObjectData.middleCircle,
    ModularObjectData.factorLoop, bicategoricalComp, val_comp, val_id, val_whiskerLeft,
    val_whiskerRight, val_leftUnitor, val_inv, val_tensorMap₂, val_tensorIdIso] at h' ⊢
  omega

/-- Proposition 25 in both directions in the integer model: data satisfying the ribbon relations
have A inverse to its dagger exactly when they are modular. -/
theorem dehnTwistA_dagger_iff_isModular (h : D.IsRibbon) :
    (D.dehnTwistA ≫ (𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫
        D.comul ◁ D.dehnTwistII ▷ D.mul ⊗≫ (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _) = 𝟙 _ ∧
      (𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫
        D.comul ◁ D.dehnTwistII ▷ D.mul ⊗≫ (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _) ≫
          D.dehnTwistA = 𝟙 _) ↔ D.IsModular := by
  constructor
  · rintro ⟨e, -⟩
    have hR : D.RigidityLaw := BordismPresentation.rigidityLaw_of_isRibbon h
    have e' := congrArg val e
    have h' := congrArg val hR.1.2
    have hr := (isRibbon_iff D).1 h
    simp [ModularObjectData.dehnTwistA, ModularObjectData.dehnTwistII, ModularObjectData.dehnTwistIIInv,
      ModularObjectData.middleCircle, ModularObjectData.factorLoop, bicategoricalComp, val_comp,
      val_id, val_whiskerLeft, val_whiskerRight, val_associator, val_leftUnitor, val_rightUnitor,
      val_inv, val_tensorMap₂, val_tensorIdIso] at e' h'
    rw [isModular_iff]
    refine ⟨h, ?_, ?_⟩ <;> omega
  · intro hM
    exact ⟨(BordismPresentation.MappingClass.Position.loopTwist hM).hom_inv_id,
      (BordismPresentation.MappingClass.Position.loopTwist hM).inv_hom_id⟩

/-- Without Modularity the dagger of A need not be inverse to A, though all ribbon relations
hold. -/
theorem exists_isRibbon_dehnTwistA_dagger_ne :
    ∃ D : ModularObjectData intSym.{0}, D.IsRibbon ∧
      ¬ (D.dehnTwistA ≫ (𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫
          D.comul ◁ D.dehnTwistII ▷ D.mul ⊗≫ (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _) = 𝟙 _ ∧
        (𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫
          D.comul ◁ D.dehnTwistII ▷ D.mul ⊗≫ (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _) ≫
            D.dehnTwistA = 𝟙 _) :=
  ⟨_, intData_isRibbon_not_isModular.1, fun e => intData_isRibbon_not_isModular.2
    ((dehnTwistA_dagger_iff_isModular _ intData_isRibbon_not_isModular.1).1 e)⟩

end Scalars

section General

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- In a modular object II is invertible, with inverse the composite II⁻¹ used by A. -/
theorem isModular_dehnTwistII_isIso (h : D.IsModular) :
    ∃ e : D.mul ≫ D.comul ≅ D.mul ≫ D.comul,
      e.hom = D.dehnTwistII ∧ e.inv = D.dehnTwistIIInv :=
  have hR : D.RigidityLaw := by
    obtain ⟨hD, -⟩ := h
    unfold ModularObjectData.IsRibbon at hD
    tauto
  ⟨⟨_, _, ModularObjectData.dehnTwistII_hom_inv_id hR.1.1 hR.1.2,
      ModularObjectData.dehnTwistII_inv_hom_id hR.1.1 hR.1.2⟩, rfl, rfl⟩

/-- Conjugating II back by the left Frobeniusator gives the twist on the middle circle. -/
theorem frobeniusatorLeft_conj_dehnTwistII (h : D.RigidityLaw) :
    D.frobeniusatorLeft ≫ D.dehnTwistII ≫ D.frobeniusatorLeftInv =
      D.middleCircle D.twist.hom := by
  simp [ModularObjectData.dehnTwistII, reassoc_of% h.1.1, h.1.1]

/-- When the twist is trivial, II is the identity and A is `ε` on the upper torus after `ε†` on
the lower one. -/
theorem dehnTwistII_of_twist_eq_id (h : D.RigidityLaw) (ht : D.twist.hom = 𝟙 _) :
    D.dehnTwistII = 𝟙 _ := by
  simp [ModularObjectData.dehnTwistII, ht, ModularObjectData.middleCircle_id, h.1.2]

/-- Proposition 25, from (i) to (ii): in a modular object A is invertible, and its inverse is the
dagger `ε† ≫ II ≫ ε` of A. -/
theorem isModular_dehnTwistA_isIso (h : D.IsModular) :
    ∃ e : D.comul ≫ D.mul ≅ D.comul ≫ D.mul, e.hom = D.dehnTwistA ∧
      e.inv = 𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫
        D.comul ◁ D.dehnTwistII ▷ D.mul ⊗≫ (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _ :=
  ⟨BordismPresentation.MappingClass.Position.loopTwist h, rfl, rfl⟩

/-- A is self-dual, `A* = A`: the torus `Δ ≫ m` is adjoint to itself by `ε†` followed by `η`, and
`η†` followed by `ε`, and the mate of A for this adjunction is A. -/
theorem dehnTwistA_selfDual (h : D.IsRibbon) :
    𝟙 _ ⊗≫ (D.comul ≫ D.mul) ◁ (D.epsilonDagger ⊗≫ D.comul ◁ D.eta ▷ D.mul ⊗≫
          𝟙 ((D.comul ≫ D.mul) ≫ D.comul ≫ D.mul)) ⊗≫
        (D.comul ≫ D.mul) ◁ D.dehnTwistA ▷ (D.comul ≫ D.mul) ⊗≫
        (𝟙 ((D.comul ≫ D.mul) ≫ D.comul ≫ D.mul) ⊗≫ D.comul ◁ D.etaDagger ▷ D.mul ⊗≫
          D.epsilon) ▷ (D.comul ≫ D.mul) ⊗≫ 𝟙 _ =
      D.dehnTwistA := by
  obtain ⟨⟨-, h₁⟩, -, ⟨-, h₂⟩, -, -⟩ := BordismPresentation.biadjointLaw_of_isRibbon h
  conv_rhs => rw [BordismPresentation.MappingClass.Position.dehnTwistA_eq_torusBubbleBack h]
  rw [BordismPresentation.MappingClass.Position.dehnTwistA_eq_torusBubble]
  exact BordismPresentation.MappingClass.Position.mate_torusBubble _ _ _ _ h₁ h₂ _

/-- Lemma 22: `ε†` with the inverse Frobeniusator is the mate of `α⁻¹` on the copants, the inverse
twist then acts on the middle circle, and the Frobeniusator with `ε` above is `α` followed by `ε` on
the second factor. -/
theorem dehnTwistA_eq_moved (h : D.BiadjointLaw) :
    D.dehnTwistA =
      𝟙 _ ⊗≫ (D.epsilonDagger ▷ D.comul ⊗≫ D.comul ◁ D.frobeniusatorLeftInv) ▷ D.mul ⊗≫
        D.comul ◁ D.middleCircle D.twist.inv ▷ D.mul ⊗≫
        D.comul ◁ (𝟙 ((N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj ≫
            N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫ D.mul) ⊗≫
          (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj) ◁ D.assoc.hom ⊗≫
          N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
            (N.monoidal.assocCounitIso D.obj D.obj D.obj).hom ▷
              (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul) ⊗≫
          N.monoidal.leftTensorCounit D.obj D.epsilon ▷ D.mul ⊗≫ 𝟙 D.mul) := by
  obtain ⟨⟨hz, -⟩, -⟩ := h
  simp only [ModularObjectData.dehnTwistA, ModularObjectData.dehnTwistIIInv,
    ModularObjectData.frobeniusatorLeft]
  generalize D.frobeniusatorLeftInv = F
  generalize D.middleCircle D.twist.inv = M
  generalize D.assoc.hom = a
  generalize (N.monoidal.assocCounitIso D.obj D.obj D.obj).hom = k
  generalize N.monoidal.leftTensorCounit D.obj D.epsilon = c
  let X := N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
    N.monoidal.tensorHom D.mul (𝟙 D.obj)
  let G : X ≫ D.mul ⟶ D.mul := 𝟙 (X ≫ D.mul) ⊗≫
    (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
      N.monoidal.assocInvApp D.obj D.obj D.obj) ◁ a ⊗≫
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ k ▷
      (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul) ⊗≫ c ▷ D.mul ⊗≫ 𝟙 D.mul
  change _ = 𝟙 _ ⊗≫ (D.epsilonDagger ▷ D.comul ⊗≫ D.comul ◁ F) ▷ D.mul ⊗≫
    D.comul ◁ M ▷ D.mul ⊗≫ D.comul ◁ G
  have hG : G = 𝟙 _ ⊗≫ X ◁ leftZigzag D.eta D.epsilon ⊗≫ G := by rw [hz]; bicategory
  rw [hG]
  calc _ = 𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫ D.comul ◁ F ▷ D.mul ⊗≫
        D.comul ◁ M ▷ D.mul ⊗≫ D.comul ◁ X ◁ D.eta ▷ D.mul ⊗≫
        D.comul ◁ (G ▷ (D.comul ≫ D.mul) ≫ D.mul ◁ D.epsilon) ⊗≫ 𝟙 _ := by
          simp only [G, X]; bicategory
    _ = _ := by rw [← whisker_exchange]; simp only [leftZigzag]; bicategory

end General

section Presented

open RibbonGen₁ RibbonGen₂ ParagraphCalculus ModularModel

/-- A paragraph on the identity sentence of a tensor product which acts on both factors. -/
def loopPara {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (x : Paragraph RibbonGen₂.{u} (one a) (one a)) (y : Paragraph RibbonGen₂.{u} (one b) (one b)) :
    Paragraph RibbonGen₂.{u} (one (a.tensor b)) (one (a.tensor b)) :=
  seq (.ofSym (.tensorUnit a b)) (seq (x.tensor y) (.ofSymInv (.tensorUnit a b)))

/-- A paragraph which acts by `x` on the middle circle. -/
def middlePara (x : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    Paragraph RibbonGen₂.{u}
      (((RibbonGen₁.m.tensor (one A)).comp aInv).comp ((one A).tensor Δ))
      (((RibbonGen₁.m.tensor (one A)).comp aInv).comp ((one A).tensor Δ)) :=
  cohSeq (Paragraph.idCell _) <|
    cohSeq (Paragraph.whiskerRight
        (Paragraph.whiskerLeft (RibbonGen₁.m.tensor (one A))
          (loopPara (loopPara (Paragraph.idCell (one A)) x) (Paragraph.idCell (one A))))
        (aInv.comp ((one A).tensor Δ))) <|
    Paragraph.idCell _

/-- The paragraph of `φ_l⁻¹`, a paragraph on the middle circle and `φ_l`. -/
def sphereTwistPara (x : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    Paragraph RibbonGen₂.{u} (Δ.comp RibbonGen₁.m) (Δ.comp RibbonGen₁.m) :=
  seq frobeniusatorLeftInvPara (seq (middlePara x) frobeniusatorLeftPara)

/-- The paragraph of A. -/
def torusTwistPara :
    Paragraph RibbonGen₂.{u} (RibbonGen₁.m.comp Δ) (RibbonGen₁.m.comp Δ) :=
  cohSeq (Paragraph.idCell _) <|
    cohSeq (Paragraph.whiskerLeft (RibbonGen₁.m.comp Δ) (Paragraph.ofGen .epsilonDagger)) <|
    cohSeq (Paragraph.whiskerRight
        (Paragraph.whiskerLeft RibbonGen₁.m (sphereTwistPara (Paragraph.ofGen .thetaInv))) Δ) <|
    cohSeq (Paragraph.whiskerRight (Paragraph.ofGen .epsilon) (RibbonGen₁.m.comp Δ)) <|
    Paragraph.idCell _

variable {N : SymMonBicat.{w, v, u₁}}

/-- The paragraph of the middle circle has for value the action on the middle circle. -/
theorem paragraph_middlePara (φ : modularRelations.{u}.Model N)
    (x : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    φ.paragraph (middlePara x) = (relationsData φ).middleCircle (φ.paragraph x) := by
  unfold middlePara loopPara ModularObjectData.middleCircle ModularObjectData.factorLoop
  simp only [SymmetricMonoidalPresentation.Model.paragraph]
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofSym, evalParagraph_ofSymInv,
    Coh.refl_hom, Coh.whiskerLeft_hom, Coh.left_hom, Coh.left'_hom,
    Coh.assoc_hom, Coh.assoc'_hom]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith,
    SymMonBicat.evalSymbolHom, SymMonBicat.evalSymbolInv]
  dsimp +instances only [SymMonBicat.evalWord, relationsData]
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.refl_hom]
  bicategory

/-- The paragraphs of II and A have for values II and A of the data of the model. -/
theorem paragraph_twistParas (φ : modularRelations.{u}.Model N) :
    φ.paragraph (sphereTwistPara (Paragraph.ofGen .theta)) = (relationsData φ).dehnTwistII ∧
      φ.paragraph (sphereTwistPara (Paragraph.ofGen .thetaInv)) =
        (relationsData φ).dehnTwistIIInv ∧
      φ.paragraph torusTwistPara.{u} = (relationsData φ).dehnTwistA := by
  have hm := paragraph_middlePara φ
  have hf := ModularModel.paragraph_frobeniusatorPara φ
  simp only [SymmetricMonoidalPresentation.Model.paragraph] at hm hf ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp only [sphereTwistPara, evalParagraph_seq, hm, hf.1, hf.2, evalParagraph_ofGen]
    rfl
  · simp only [sphereTwistPara, evalParagraph_seq, hm, hf.1, hf.2, evalParagraph_ofGen]
    rfl
  · unfold torusTwistPara sphereTwistPara ModularObjectData.dehnTwistA
      ModularObjectData.dehnTwistIIInv
    simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
      evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv, hm,
      hf.1, hf.2,
      Coh.refl_hom, Coh.whiskerLeft_hom, Coh.whiskerRight_hom, Coh.left'_hom,
      Coh.right_hom, Coh.assoc_hom, Coh.assoc'_hom]
    simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith,
      SymMonBicat.evalSymbolHom]
    dsimp +instances only [SymMonBicat.evalWord, relationsData]
    simp only [Iso.symm_hom, Iso.refl_hom]
    dsimp
    bicategory

/-- II and A are classes of paragraphs: in every model of the modular presentation the value of
one and the same paragraph is II, respectively A. -/
theorem exists_paragraph_dehnTwist :
    (∃ p : Paragraph RibbonGen₂.{u} (Δ.comp RibbonGen₁.m) (Δ.comp RibbonGen₁.m),
      ∀ (N : SymMonBicat.{u, u, u}) (κ : modularPresentation.{u}.Model N),
        κ.paragraph p = κ.dehnTwistII.hom) ∧
    ∃ p : Paragraph RibbonGen₂.{u} (RibbonGen₁.m.comp Δ) (RibbonGen₁.m.comp Δ),
      ∀ (N : SymMonBicat.{u, u, u}) (κ : modularPresentation.{u}.Model N),
        κ.paragraph p = κ.dehnTwistA :=
  ⟨⟨_, fun _ κ => (paragraph_twistParas (relationsModel κ)).1⟩,
    ⟨_, fun _ κ => (paragraph_twistParas (relationsModel κ)).2.2⟩⟩

/-- The inverse of II is the class of `φ_l⁻¹`, `θ⁻¹`, `φ_l`. -/
theorem paragraph_dehnTwistII_inv (κ : modularPresentation.{u}.Model N) :
    (relationsModel κ).paragraph (sphereTwistPara (Paragraph.ofGen .thetaInv)) =
      κ.dehnTwistII.inv :=
  (paragraph_twistParas (relationsModel κ)).2.1

/-- In a model of the modular presentation, II carried back along the left Frobeniusator is the
twist on the middle circle, and carried back its inverse is the inverse twist there. -/
theorem frobeniusatorLeft_conj_model (κ : modularPresentation.{u}.Model N) :
    κ.modularObjectData.frobeniusatorLeft ≫ κ.dehnTwistII.hom ≫
          κ.modularObjectData.frobeniusatorLeftInv =
        κ.modularObjectData.middleCircle κ.modularObjectData.twist.hom ∧
      κ.modularObjectData.frobeniusatorLeft ≫ κ.dehnTwistII.inv ≫
          κ.modularObjectData.frobeniusatorLeftInv =
        κ.modularObjectData.middleCircle κ.modularObjectData.twist.inv := by
  simp [SymmetricMonoidalPresentation.Model.dehnTwistII, ModularObjectData.dehnTwistII,
    ModularObjectData.dehnTwistIIInv, reassoc_of% κ.isInverse_frobeniusatorLeft.1,
    κ.isInverse_frobeniusatorLeft.1]

/-- At a modular object of the double delooping of `ℤ/4` the 2-morphism A has the value `2` of
`ε†` and `ε`: it need not be the identity. -/
theorem exists_model_dehnTwistA_ne_id :
    ∃ κ : modularPresentation.{0}.Model (DeloopFour.symMonBicat 0 0 0), κ.dehnTwistA ≠ 𝟙 _ :=
  ⟨ModularPresentationSanity.modularModel
      (ModularPresentationSanity.fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2)
      ModularPresentationSanity.fourData_daggers_isModular,
    fun h => absurd (congrArg DeloopFour.val h) (by decide)⟩

/-- In a symmetric monoidal bicategory presented by the modular presentation, the 2-morphism A at
the model which exhibits it as presented is the class of a paragraph, and is not the identity. -/
theorem isFree_dehnTwistA_ne_id {F : SymMonBicat.{0, 0, 0}}
    (hF : modularPresentation.{0}.IsFree F) :
    ∃ κ : modularPresentation.{0}.Model F, Function.Bijective κ.word ∧
      (∃ p : Paragraph RibbonGen₂.{0} (RibbonGen₁.m.comp Δ) (RibbonGen₁.m.comp Δ),
        κ.paragraph p = κ.dehnTwistA) ∧ κ.dehnTwistA ≠ 𝟙 _ := by
  obtain ⟨κ, hκ, -, -, hiff⟩ := hF.exists_model
  obtain ⟨p, hp⟩ := exists_paragraph_dehnTwist.{0}.2
  obtain ⟨φ, hφ⟩ := exists_model_dehnTwistA_ne_id
  refine ⟨κ, hκ, ⟨p, hp F κ⟩, fun h => hφ ?_⟩
  have hid : κ.paragraph p = κ.paragraph (Paragraph.idCell (RibbonGen₁.m.comp Δ)) :=
    (hp F κ).trans h
  exact (hp _ φ).symm.trans ((hiff _ _).1 hid _ φ)

/-- In every model of the modular presentation which satisfies the second hexagon equation as well,
A is invertible, with inverse its dagger. -/
theorem model_dehnTwistA_isIso (κ : modularPresentation.{u}.Model N)
    (h : κ.paragraph RibbonGen₂.secondHexagonLeftPara =
      κ.paragraph RibbonGen₂.secondHexagonRightPara) :
    ∃ e : κ.modularObjectData.comul ≫ κ.modularObjectData.mul ≅
        κ.modularObjectData.comul ≫ κ.modularObjectData.mul,
      e.hom = κ.dehnTwistA ∧
      e.inv = 𝟙 _ ⊗≫ κ.modularObjectData.epsilonDagger ▷
          (κ.modularObjectData.comul ≫ κ.modularObjectData.mul) ⊗≫
        κ.modularObjectData.comul ◁ κ.dehnTwistII.hom ▷ κ.modularObjectData.mul ⊗≫
          (κ.modularObjectData.comul ≫ κ.modularObjectData.mul) ◁ κ.modularObjectData.epsilon ⊗≫
            𝟙 _ :=
  have h : κ.modularObjectData.IsModular :=
    (ModularPresentationSanity.isModular_modularData_iff κ).2 h
  ⟨BordismPresentation.MappingClass.Position.loopTwist h, rfl, rfl⟩

end Presented

end ModularTwistsSanity
