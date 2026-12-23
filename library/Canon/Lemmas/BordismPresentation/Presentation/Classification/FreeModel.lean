/-
The tautological model and coordinates of the syntactic free symmetric monoidal bicategory.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence
import Canon.Lemmas.BordismPresentation.Universal.Carries

/-!
# The coordinates of the syntactic free bicategory

In `P.freeQuotient`, whose objects, 1-morphisms and 2-morphisms are the words, the sentences and
the classes of paragraphs, every object and 1-morphism is its own lift. So the homomorphism given
by a model computes on the cells of the tautological model.

* `BordismPresentation.Classification.freeCoordinates`: these coordinates.
* `BordismPresentation.Classification.carriesTo_freeCoordinates`: the homomorphism given by a
  model `φ` carries the tautological model to `φ`, in every universe of the target of `φ`.
* `BordismPresentation.Classification.isBiequivalence_freeModel`, `bijective_word_freeModel`:
  the tautological model satisfies the biequivalence criterion and is bijective on objects.
-/

universe w v u₁ u

open CategoryTheory Bicategory SymmetricMonoidalComputad

noncomputable section

namespace BordismPresentation.Classification

variable (P : SymmetricMonoidalPresentation.{u})

/-- Every 2-morphism between values of sentences is that of a paragraph under the tautological
model, conjugated. -/
theorem exists_conj_paragraph {a b : FreeMonoidalCategory P.gen₀}
    (f g : BinarySentence P.gen₁ a b) :
    Function.Surjective fun p : Paragraph P.gen₂ f g =>
      (P.freeQuotient.idInvComparison P.freeModel.obj (tautIdInv P.isAdmissible_freeRel)
          (tautIdInvIso P.isAdmissible_freeRel) P.freeModel.hom f).hom ≫ P.freeModel.paragraph p ≫
        (P.freeQuotient.idInvComparison P.freeModel.obj (tautIdInv P.isAdmissible_freeRel)
          (tautIdInvIso P.isAdmissible_freeRel) P.freeModel.hom g).inv :=
  fun η => (evalParagraph_taut_surjective P.isAdmissible_freeRel f g η).imp fun p hp =>
    (P.freeQuotient.evalParagraphWith_eq_conj (tautObj _) (tautIdInv _) (tautIdInvIso _)
      (tautHom _) (tautHom₂ _) p).symm.trans hp

/-- The coordinates of the tautological model, in which every cell is its own lift. -/
def freeCoordinates : Universal.Coordinates P P.freeQuotient :=
  Universal.Coordinates.ofModel P.freeModel (tautIdInv P.isAdmissible_freeRel)
    (tautIdInvIso P.isAdmissible_freeRel) (evalWord_taut_bijective _)
    (evalSentence_taut_bijective _) (exists_conj_paragraph P)
    (fun p q h => (P.freeModel_paragraph_eq_iff p q).1 h)
    (fun x => ⟨x, evalWord_taut P.isAdmissible_freeRel x⟩) fun g => ⟨g, evalSentence_taut _ g⟩

/-- The homomorphism given by a model `φ` carries the tautological model to `φ`. -/
theorem carriesTo_freeCoordinates {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N) :
    CarriesComposites ((freeCoordinates P).homomorphism φ) P.freeModel φ :=
  Universal.Coordinates.carriesTo_ofModel _ _ _ _ _ (exists_conj_paragraph P)
    (fun p q h => (P.freeModel_paragraph_eq_iff p q).1 h) _ _ φ

/-- The words are the objects under the tautological model. -/
theorem bijective_word_freeModel : Function.Bijective P.freeModel.word :=
  evalWord_taut_bijective P.isAdmissible_freeRel

/-- The tautological model satisfies the biequivalence criterion. -/
theorem isBiequivalence_freeModel : P.freeModel.IsBiequivalence :=
  Universal.isBiequivalence_of_values P.freeModel (tautIdInv P.isAdmissible_freeRel)
    (tautIdInvIso P.isAdmissible_freeRel) (bijective_word_freeModel P)
    (evalSentence_taut_bijective _) (exists_conj_paragraph P) P.freeModel_paragraph_eq_iff

end BordismPresentation.Classification
