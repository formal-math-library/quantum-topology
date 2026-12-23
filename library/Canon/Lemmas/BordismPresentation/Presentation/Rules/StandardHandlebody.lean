/-
The cells of a standard handlebody and their paragraphs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Paragraphs
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardReverse

/-!
# The cells of a standard handlebody

For data of a modular object a birth followed by the cells which add handles at the start fills
the standard surface of genus `g`, and the reversed cells followed by a death drain it.  Both are
values of paragraphs which do not depend on the data.

## Main definitions

* `SignatureTheory.fillCell`, `SignatureTheory.drainCell`: the cells.
* `SignatureTheory.fillPara`, `SignatureTheory.drainPara`: the paragraphs.

## Main results

* `SignatureTheory.dataValue_fillPara_heq`, `SignatureTheory.dataValue_drainPara_heq`: the values
  of the paragraphs are the cells.
-/

universe w v u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.SignatureTheory

open Generation MappingClass ParagraphCalculus RibbonGen₁ RibbonGen₂

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A birth followed by the cells which add the handles at the start. -/
def fillCell : ∀ g, 𝟙 _ ⟶ surface D g
  | 0 => D.nu ≫ D.unit ◁ (λ_ D.counit).inv
  | g + 1 => fillCell g ≫ StandardHandle.genus D g

/-- The cells which remove the handles at the start followed by a death. -/
def drainCell : ∀ g, surface D g ⟶ 𝟙 _
  | 0 => D.unit ◁ (λ_ D.counit).hom ≫ D.nuDagger
  | g + 1 => StandardHandle.lower D g ≫ drainCell g

/-- A component filled, as a paragraph. -/
def fillPara : ∀ g, Paragraph RibbonGen₂.{0} (one .unit) (closedComponentSentence g)
  | 0 => seq (.ofGen .nu)
      (Paragraph.whiskerRight (.ofSymInv (.rightUnitComp RibbonGen₁.e)) RibbonGen₁.u)
  | g + 1 => seq (fillPara g)
      (Paragraph.whiskerRight (Paragraph.whiskerLeft RibbonGen₁.e
        (seq (.ofSymInv (.rightUnitComp (handles g)))
          (Paragraph.whiskerLeft (handles g) (.ofGen .epsilonDagger)))) RibbonGen₁.u)

/-- A component drained, as a paragraph. -/
def drainPara : ∀ g, Paragraph RibbonGen₂.{0} (closedComponentSentence g) (one .unit)
  | 0 => seq (Paragraph.whiskerRight (.ofSym (.rightUnitComp RibbonGen₁.e)) RibbonGen₁.u)
      (.ofGen .nuDagger)
  | g + 1 => seq
      (Paragraph.whiskerRight (Paragraph.whiskerLeft RibbonGen₁.e
        (seq (Paragraph.whiskerLeft (handles g) (.ofGen .epsilon))
          (.ofSym (.rightUnitComp (handles g))))) RibbonGen₁.u)
      (drainPara g)

/-- The value of the paragraph which adds a handle at the start. -/
theorem dataValue_addHandle_heq (g : ℕ) :
    HEq (dataValue D (Paragraph.whiskerRight (Paragraph.whiskerLeft RibbonGen₁.e
        (seq (.ofSymInv (.rightUnitComp (handles.{0} g)))
          (Paragraph.whiskerLeft (handles g) (.ofGen .epsilonDagger)))) RibbonGen₁.u))
      (StandardHandle.genus D g) := by
  have h : ∀ T : D.obj ⟶ D.obj, T = tower D g →
      HEq (D.unit ◁ ((λ_ T).inv ≫ D.epsilonDagger ▷ T) ▷ D.counit) (StandardHandle.genus D g) := by
    rintro T rfl
    rfl
  refine (heq_of_eq ?_).trans (h _ (sentence_handles.{w, v, u₁, 0} D g))
  rw [dataValue_whiskerRight, dataValue_whiskerLeft, dataValue_seq, dataValue_whiskerLeft]
  rfl

/-- The value of the paragraph which removes the first handle. -/
theorem dataValue_removeHandle_heq (g : ℕ) :
    HEq (dataValue D (Paragraph.whiskerRight (Paragraph.whiskerLeft RibbonGen₁.e
        (seq (Paragraph.whiskerLeft (handles.{0} g) (.ofGen .epsilon))
          (.ofSym (.rightUnitComp (handles g))))) RibbonGen₁.u))
      (StandardHandle.lower D g) := by
  have h : ∀ T : D.obj ⟶ D.obj, T = tower D g →
      HEq (D.unit ◁ (D.epsilon ▷ T ≫ (λ_ T).hom) ▷ D.counit) (StandardHandle.lower D g) := by
    rintro T rfl
    rfl
  refine (heq_of_eq ?_).trans (h _ (sentence_handles.{w, v, u₁, 0} D g))
  rw [dataValue_whiskerRight, dataValue_whiskerLeft, dataValue_seq, dataValue_whiskerLeft]
  rfl

/-- Composites of 2-cells equal along equalities of their ends. -/
theorem comp_heq {B : Type u₁} [Bicategory.{w, v} B] {a b : B} {f g g' h h' : a ⟶ b}
    (e : g = g') (e' : h = h') {η : f ⟶ g} {η' : f ⟶ g'} (hη : HEq η η') {ξ : g ⟶ h}
    {ξ' : g' ⟶ h'} (hξ : HEq ξ ξ') : HEq (η ≫ ξ) (η' ≫ ξ') := by
  subst e e'
  rw [eq_of_heq hη, eq_of_heq hξ]

/-- The paragraph filling a component has for value the filling cell. -/
theorem dataValue_fillPara_heq : ∀ g, HEq (dataValue D (fillPara g)) (fillCell D g)
  | 0 => heq_of_eq ((dataValue_seq D _ _).trans
      (congrArg (fun z => D.nu ≫ z) (dataValue_whiskerRight D _ _)))
  | g + 1 => (heq_of_eq (dataValue_seq D _ _)).trans
      (comp_heq (sentence_closedComponent.{w, v, u₁, 0} D g)
        (sentence_closedComponent.{w, v, u₁, 0} D (g + 1)) (dataValue_fillPara_heq g)
        (dataValue_addHandle_heq D g))

/-- The paragraph draining a component has for value the draining cell. -/
theorem dataValue_drainPara_heq : ∀ g, HEq (dataValue D (drainPara g)) (drainCell D g)
  | 0 => heq_of_eq ((dataValue_seq D _ _).trans
      (congrArg (fun z => z ≫ D.nuDagger) (dataValue_whiskerRight D _ _)))
  | g + 1 => by
    refine (heq_of_eq (dataValue_seq D _ _)).trans ?_
    have h : ∀ {f f' g₁ g₁' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit},
        f = f' → g₁ = g₁' → ∀ {η : f ⟶ g₁} {η' : f' ⟶ g₁'}, HEq η η' →
        ∀ {ξ : g₁ ⟶ 𝟙 _} {ξ' : g₁' ⟶ 𝟙 _}, HEq ξ ξ' → HEq (η ≫ ξ) (η' ≫ ξ') := by
      rintro f f' g₁ g₁' rfl rfl η η' hη ξ ξ' hξ
      rw [eq_of_heq hη, eq_of_heq hξ]
    exact h (sentence_closedComponent.{w, v, u₁, 0} D (g + 1))
      (sentence_closedComponent.{w, v, u₁, 0} D g) (dataValue_removeHandle_heq D g)
      (dataValue_drainPara_heq g)

end BordismPresentation.SignatureTheory
