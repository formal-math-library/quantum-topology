/-
The values of the generators of the modular presentation under a model, and the invertibility of
the left Frobeniusator of these values.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.Bicategory.ParagraphCalculus
import Canon.Lemmas.Bicategory.RibbonParagraphs
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents

/-!
# The data of a model of the modular presentation

A model of the modular presentation in a symmetric monoidal bicategory `N` gives a value to each
generator.  An invertible generator and its formal inverse have inverse values, by the Inverses
relations, so these values form data `ModularObjectData N`.  By the Rigidity relations their left
Frobeniusator is invertible.

The modular presentation has one hexagon equation.  Its models which satisfy the second one as well
are the modular objects, with a braided circle.  They are the models of `braidedPresentation`.

## Main definitions

* `SymmetricMonoidalPresentation.Model.modularObjectData`: the data of a model.
* `braidedPresentation`: the modular presentation with both hexagon equations.

## Main statements

* `SymmetricMonoidalPresentation.Model.isInverse_frobeniusatorLeft`: the left Frobeniusator of
  these data is inverse to `ModularObjectData.frobeniusatorLeftInv`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace ModularModel

open RibbonGen₁ RibbonGen₂ ParagraphCalculus

/-- The pair at some place of the list of the ribbon presentation is related in the modular
presentation. -/
theorem rel_of_getElem {v w : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} v w} {p q : Paragraph RibbonGen₂.{u} f g}
    (k : ℕ) (hk : k < (relations.{u} false).length)
    (h : (relations.{u} false)[k] = ⟨v, w, f, g, p, q⟩) : modularPresentation.{u}.rel p q :=
  .inl (List.mem_of_getElem h)

variable {N : SymMonBicat.{w, v, u₁}}

/-- The modular presentation with its generators written out. -/
abbrev modularRelations : SymmetricMonoidalPresentation.{u} where
  gen₀ := PUnit
  gen₁ := RibbonGen₁
  gen₂ := RibbonGen₂
  rel := modularPresentation.{u}.rel

/-- A model of the modular presentation, over the generators written out. -/
abbrev relationsModel (κ : modularPresentation.{u}.Model N) : modularRelations.{u}.Model N where
  obj := κ.obj
  hom := κ.hom
  hom₂ := κ.hom₂
  rel_eq := κ.rel_eq

/-- The values of two generating 2-morphisms compose to an identity when the paragraph of the one
followed by the other is related to the identity paragraph. -/
theorem comp_eq_id (κ : modularRelations.{u}.Model N)
    {v w : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} v w}
    (x : RibbonGen₂ f g) (y : RibbonGen₂ g f)
    (h : modularPresentation.{u}.rel (.cons (.word (.gen y)) (.single (.word (.gen x))))
      (Paragraph.idCell f)) :
    κ.hom₂ x ≫ κ.hom₂ y = 𝟙 _ :=
  κ.rel_eq _ _ h

variable (φ : modularRelations.{u}.Model N)

/-- The values of the generators of the modular presentation under the model `φ`, as data of a
modular object: an invertible generator and its formal inverse give the two directions of an
isomorphism. -/
def relationsData : ModularObjectData N where
  obj := φ.obj PUnit.unit
  mul := φ.hom .pants
  comul := φ.hom .copants
  unit := φ.hom .cup
  counit := φ.hom .cap
  assoc := ⟨φ.hom₂ .alpha, φ.hom₂ .alphaInv,
    comp_eq_id φ _ _ (rel_of_getElem 0 (by decide) rfl),
    comp_eq_id φ _ _ (rel_of_getElem 1 (by decide) rfl)⟩
  leftUnit := ⟨φ.hom₂ .lam, φ.hom₂ .lamInv,
    comp_eq_id φ _ _ (rel_of_getElem 2 (by decide) rfl),
    comp_eq_id φ _ _ (rel_of_getElem 3 (by decide) rfl)⟩
  rightUnit := ⟨φ.hom₂ .rho, φ.hom₂ .rhoInv,
    comp_eq_id φ _ _ (rel_of_getElem 4 (by decide) rfl),
    comp_eq_id φ _ _ (rel_of_getElem 5 (by decide) rfl)⟩
  braid := ⟨φ.hom₂ .beta, φ.hom₂ .betaInv,
    comp_eq_id φ _ _ (rel_of_getElem 6 (by decide) rfl),
    comp_eq_id φ _ _ (rel_of_getElem 7 (by decide) rfl)⟩
  twist := ⟨φ.hom₂ .theta, φ.hom₂ .thetaInv,
    comp_eq_id φ _ _ (rel_of_getElem 8 (by decide) rfl),
    comp_eq_id φ _ _ (rel_of_getElem 9 (by decide) rfl)⟩
  eta := φ.hom₂ .eta
  epsilon := φ.hom₂ .epsilon
  etaDagger := φ.hom₂ .etaDagger
  epsilonDagger := φ.hom₂ .epsilonDagger
  nu := φ.hom₂ .nu
  mu := φ.hom₂ .mu
  nuDagger := φ.hom₂ .nuDagger
  muDagger := φ.hom₂ .muDagger

/-- The paragraphs of the left Frobeniusator and of its inverse have for values the
Frobeniusator of the data of the model and its inverse. -/
theorem paragraph_frobeniusatorPara :
    φ.paragraph frobeniusatorLeftPara.{u} = (relationsData φ).frobeniusatorLeft ∧
      φ.paragraph frobeniusatorLeftInvPara.{u} = (relationsData φ).frobeniusatorLeftInv := by
  unfold frobeniusatorLeftPara frobeniusatorLeftInvPara tensorCompLeftInv tensorCompLeftHom
    ModularObjectData.frobeniusatorLeft ModularObjectData.frobeniusatorLeftInv
    TensorAssociator.leftTensorCounit TensorAssociator.leftTensorUnit
    TensorAssociator.tensorCompLeft
  simp only [SymmetricMonoidalPresentation.Model.paragraph]
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With,
    SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolCounit]
  dsimp +instances only [SymMonBicat.evalWord, relationsData]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv]
  exact ⟨by bicategory, by bicategory⟩

/-- The left Frobeniusator of the data of a model followed by its named inverse is the
identity. -/
theorem frobeniusatorLeft_hom_inv_id :
    (relationsData φ).frobeniusatorLeft ≫ (relationsData φ).frobeniusatorLeftInv = 𝟙 _ := by
  have h := φ.rel_eq (seq frobeniusatorLeftPara.{u} frobeniusatorLeftInvPara) (Paragraph.idCell _)
    (rel_of_getElem 15 (by decide) rfl)
  have h' := paragraph_frobeniusatorPara φ
  simp only [SymmetricMonoidalPresentation.Model.paragraph] at h h'
  simp only [evalParagraph_seq, evalParagraph_idCell, h'.1, h'.2] at h
  exact h

/-- The named inverse of the left Frobeniusator of the data of a model followed by the
Frobeniusator is the identity. -/
theorem frobeniusatorLeft_inv_hom_id :
    (relationsData φ).frobeniusatorLeftInv ≫ (relationsData φ).frobeniusatorLeft = 𝟙 _ := by
  have h := φ.rel_eq (seq frobeniusatorLeftInvPara.{u} frobeniusatorLeftPara) (Paragraph.idCell _)
    (rel_of_getElem 16 (by decide) rfl)
  have h' := paragraph_frobeniusatorPara φ
  simp only [SymmetricMonoidalPresentation.Model.paragraph] at h h'
  simp only [evalParagraph_seq, evalParagraph_idCell, h'.1, h'.2] at h
  exact h

end ModularModel

namespace SymmetricMonoidalPresentation.Model

open ModularModel

variable {N : SymMonBicat.{w, v, u₁}} (κ : modularPresentation.{u}.Model N)

/-- The values of the generators of the modular presentation under the model `κ`, as data of a
modular object: an invertible generator and its formal inverse give the two directions of an
isomorphism. -/
def modularObjectData : ModularObjectData N :=
  relationsData (relationsModel κ)

/-- The left Frobeniusator of the data of a model and its named inverse compose to identities. -/
theorem isInverse_frobeniusatorLeft :
    κ.modularObjectData.frobeniusatorLeft ≫ κ.modularObjectData.frobeniusatorLeftInv = 𝟙 _ ∧
      κ.modularObjectData.frobeniusatorLeftInv ≫ κ.modularObjectData.frobeniusatorLeft = 𝟙 _ :=
  ⟨ModularModel.frobeniusatorLeft_hom_inv_id _, ModularModel.frobeniusatorLeft_inv_hom_id _⟩

end SymmetricMonoidalPresentation.Model

open RibbonGen₁ RibbonGen₂

/-- The modular presentation with both hexagon equations: in its models the circle is a braided
monoidal object. -/
def braidedPresentation : SymmetricMonoidalPresentation.{u} where
  toSymmetricMonoidalComputad := ribbonComputad
  rel {v w f g} p q := (⟨v, w, f, g, p, q⟩ : ParallelPair) ∈ relations ∨ Modularity p q

/-- The relations of the ribbon presentation and the second hexagon are those of the ribbon
presentation with both hexagons. -/
theorem mem_relations_iff (x : ParallelPair.{u}) :
    x ∈ relations.{u} ↔ x ∈ relations.{u} false ∨ x = balancedRelations.{u}[3] :=
  ((List.getElem_cons_eraseIdx_perm (l := relations.{u}) (n := 13) (by decide)).mem_iff
    (a := x)).symm.trans (List.mem_cons.trans or_comm)

/-- The relations of the modular presentation are relations of the anomaly-free one. -/
theorem anomalyFree_rel_of_modular {v w : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} v w} {p q : Paragraph RibbonGen₂.{u} f g}
    (h : modularPresentation.rel p q) : anomalyFreeModularPresentation.rel p q :=
  h.imp_right fun h => .inr (.inl h)

/-- The relations of the anomaly-free modular presentation are those of the modular presentation
with both hexagons and Anomaly-freeness. -/
theorem anomalyFree_rel_iff {v w : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} v w} (p q : Paragraph RibbonGen₂.{u} f g) :
    anomalyFreeModularPresentation.{u}.rel p q ↔
      braidedPresentation.{u}.rel p q ∨ AnomalyFreeness p q := by
  have h := mem_relations_iff (⟨v, w, f, g, p, q⟩ : ParallelPair.{u})
  change _ ∨ _ ∨ _ ∨ _ ↔ (_ ∨ _) ∨ _
  tauto

/-- The values of the generators under a model of the modular presentation with both hexagon
equations, as data of a modular object. -/
def SymmetricMonoidalPresentation.Model.braidedData {N : SymMonBicat.{w, v, u₁}}
    (κ : braidedPresentation.{u}.Model N) : ModularObjectData N :=
  modularObjectData
    { obj := κ.obj
      hom := κ.hom
      hom₂ := κ.hom₂
      rel_eq := fun p q h => κ.rel_eq p q (h.imp_left fun h => (mem_relations_iff _).2 (.inl h)) }

end CategoryTheory.Bicategory
