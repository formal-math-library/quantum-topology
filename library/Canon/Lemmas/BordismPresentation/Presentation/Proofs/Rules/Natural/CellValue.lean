/-
The values of the standard cells are cells on the first components.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Motions
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Paragraphs

/-!
# Standard cells on the first components

In every model the value of a handle inserted or removed is one cell on the first component beside
the identity of the rest, and that of two components joined or of one split one cell on the first
two; so these values commute with every cell on the other components.

## Main results

* `BordismPresentation.StandardPiece.exists_genusPara_value`, `exists_joinPara_value`: the shape.
* `paragraph_genusPara_natural`, `paragraph_lowerPara_natural`: interchange in the first component.
* `paragraph_joinPara_natural`, `paragraph_splitPara_natural`: interchange on two components.
-/

open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation MappingClass

variable {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)

section Transport

variable {B : Type*} [Bicategory B] {o : B} {ι : Type*}

/-- A family of cells equal to one cell whiskered, read along equalities of 1-cells. -/
theorem exists_eq_whiskerRight {X X' Y Y' : o ⟶ o} {C C' : ι → (o ⟶ o)}
    (hX : X = X') (hY : Y = Y') (hC : ∀ i, C i = C' i) (P : ∀ i, X ≫ C i ⟶ Y ≫ C i)
    (e' : X' ⟶ Y') (h : ∀ i, HEq (P i) (e' ▷ C' i)) : ∃ e : X ⟶ Y, ∀ i, P i = e ▷ C i := by
  obtain rfl : C = C' := funext hC
  subst hX hY
  exact ⟨e', fun i => eq_of_heq (h i)⟩

/-- The same for a cell on two factors. -/
theorem exists_eq_assoc_whiskerRight {X₁ X₁' X₂ X₂' Y Y' : o ⟶ o} {C C' : ι → (o ⟶ o)}
    (h₁ : X₁ = X₁') (h₂ : X₂ = X₂') (hY : Y = Y') (hC : ∀ i, C i = C' i)
    (P : ∀ i, X₁ ≫ X₂ ≫ C i ⟶ Y ≫ C i) (Q : ∀ i, Y ≫ C i ⟶ X₁ ≫ X₂ ≫ C i)
    (e' : X₁' ≫ X₂' ⟶ Y') (f' : Y' ⟶ X₁' ≫ X₂')
    (hP : ∀ i, HEq (P i) ((α_ X₁' X₂' (C' i)).inv ≫ e' ▷ C' i))
    (hQ : ∀ i, HEq (Q i) (f' ▷ C' i ≫ (α_ X₁' X₂' (C' i)).hom)) :
    (∃ e : X₁ ≫ X₂ ⟶ Y, ∀ i, P i = (α_ X₁ X₂ (C i)).inv ≫ e ▷ C i) ∧
      ∃ f : Y ⟶ X₁ ≫ X₂, ∀ i, Q i = f ▷ C i ≫ (α_ X₁ X₂ (C i)).hom := by
  obtain rfl : C = C' := funext hC
  subst h₁ h₂ hY
  exact ⟨⟨e', fun i => eq_of_heq (hP i)⟩, ⟨f', fun i => eq_of_heq (hQ i)⟩⟩

end Transport

/-- A handle inserted or removed is one cell on the first component. -/
theorem exists_genusPara_value (a : ℕ) :
    (∃ E : φ.sentence (closedComponentSentence a) ⟶ φ.sentence (closedComponentSentence (a + 1)),
      ∀ hs, φ.paragraph (genusPara a hs) = E ▷ φ.sentence (closedStandard hs)) ∧
    ∃ E : φ.sentence (closedComponentSentence (a + 1)) ⟶ φ.sentence (closedComponentSentence a),
      ∀ hs, φ.paragraph (lowerPara a hs) = E ▷ φ.sentence (closedStandard hs) :=
  ⟨exists_eq_whiskerRight (sentence_closedComponent_model φ a).symm
      (sentence_closedComponent_model φ (a + 1)).symm (sentence_closedStandard_model φ)
      (fun hs => φ.paragraph (genusPara a hs)) (StandardHandle.genus (dataOfModel φ) a) fun hs =>
        (paragraph_heq_dataValue φ (genusPara a hs)).trans
          (dataValue_genusPara_heq (dataOfModel φ) a hs).1,
    exists_eq_whiskerRight (sentence_closedComponent_model φ (a + 1)).symm
      (sentence_closedComponent_model φ a).symm (sentence_closedStandard_model φ)
      (fun hs => φ.paragraph (lowerPara a hs)) (StandardHandle.lower (dataOfModel φ) a) fun hs =>
        (paragraph_heq_dataValue φ (lowerPara a hs)).trans
          (dataValue_genusPara_heq (dataOfModel φ) a hs).2⟩

/-- Two components joined or one split are one cell on the first two components. -/
theorem exists_joinPara_value (a b : ℕ) :
    (∃ E : φ.sentence (closedComponentSentence a) ≫ φ.sentence (closedComponentSentence b) ⟶
        φ.sentence (closedComponentSentence (b + a)),
      ∀ hs, φ.paragraph (joinPara a b hs) =
        (α_ _ _ _).inv ≫ E ▷ φ.sentence (closedStandard hs)) ∧
    ∃ E : φ.sentence (closedComponentSentence (b + a)) ⟶
        φ.sentence (closedComponentSentence a) ≫ φ.sentence (closedComponentSentence b),
      ∀ hs, φ.paragraph (splitPara a b hs) =
        E ▷ φ.sentence (closedStandard hs) ≫ (α_ _ _ _).hom :=
  exists_eq_assoc_whiskerRight (sentence_closedComponent_model φ a).symm
    (sentence_closedComponent_model φ b).symm (sentence_closedComponent_model φ (b + a)).symm
    (sentence_closedStandard_model φ) (fun hs => φ.paragraph (joinPara a b hs))
    (fun hs => φ.paragraph (splitPara a b hs)) (StandardHandle.join (dataOfModel φ) a b)
    (StandardHandle.split (dataOfModel φ) a b)
    (fun hs => (paragraph_heq_dataValue φ (joinPara a b hs)).trans
      (dataValue_joinPara_heq (dataOfModel φ) a b hs).1)
    fun hs => (paragraph_heq_dataValue φ (splitPara a b hs)).trans
      (dataValue_joinPara_heq (dataOfModel φ) a b hs).2

variable {hs hs' : List ℕ} (a : ℕ)

/-- **A handle inserted commutes with every cell on the other components.** -/
theorem paragraph_genusPara_natural
    (m : φ.sentence (closedStandard hs) ⟶ φ.sentence (closedStandard hs')) :
    φ.paragraph (genusPara a hs) ≫ φ.sentence (closedComponentSentence (a + 1)) ◁ m =
      φ.sentence (closedComponentSentence a) ◁ m ≫ φ.paragraph (genusPara a hs') := by
  obtain ⟨⟨E, hE⟩, -⟩ := exists_genusPara_value φ a
  rw [hE hs, hE hs']
  exact (whisker_exchange E m).symm

/-- **A handle removed commutes with every cell on the other components.** -/
theorem paragraph_lowerPara_natural
    (m : φ.sentence (closedStandard hs) ⟶ φ.sentence (closedStandard hs')) :
    φ.paragraph (lowerPara a hs) ≫ φ.sentence (closedComponentSentence a) ◁ m =
      φ.sentence (closedComponentSentence (a + 1)) ◁ m ≫ φ.paragraph (lowerPara a hs') := by
  obtain ⟨-, E, hE⟩ := exists_genusPara_value φ a
  rw [hE hs, hE hs']
  exact (whisker_exchange E m).symm

variable (b : ℕ)

/-- **Two components joined commute with every cell on the other components.** -/
theorem paragraph_joinPara_natural
    (m : φ.sentence (closedStandard hs) ⟶ φ.sentence (closedStandard hs')) :
    φ.paragraph (joinPara a b hs) ≫ φ.sentence (closedComponentSentence (b + a)) ◁ m =
      (φ.sentence (closedComponentSentence a) ◁
        (φ.sentence (closedComponentSentence b) ◁ m)) ≫ φ.paragraph (joinPara a b hs') := by
  obtain ⟨⟨E, hE⟩, -⟩ := exists_joinPara_value φ a b
  rw [hE hs, hE hs']
  erw [Category.assoc, ← whisker_exchange, ← associator_inv_naturality_right_assoc]
  rfl

/-- **A component split commutes with every cell on the other components.** -/
theorem paragraph_splitPara_natural
    (m : φ.sentence (closedStandard hs) ⟶ φ.sentence (closedStandard hs')) :
    φ.paragraph (splitPara a b hs) ≫ φ.sentence (closedComponentSentence a) ◁
        (φ.sentence (closedComponentSentence b) ◁ m) =
      φ.sentence (closedComponentSentence (b + a)) ◁ m ≫ φ.paragraph (splitPara a b hs') := by
  obtain ⟨-, E, hE⟩ := exists_joinPara_value φ a b
  rw [hE hs, hE hs']
  erw [Category.assoc, ← associator_naturality_right, ← whisker_exchange_assoc]
  rfl

end BordismPresentation.StandardPiece
