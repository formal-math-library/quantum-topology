/-
The bicategory of classes of paragraphs of a presentation is free on it.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free
import Canon.Lemmas.Bicategory.FreeSymmetric.KernelAdmissible
import Canon.Lemmas.Bicategory.FreeSymmetric.Syntactic
import Canon.Lemmas.Bicategory.FreeSymmetric.FreeModel

/-!
# Existence of the free symmetric monoidal bicategory on a presentation

For a presentation `P = (G, R)` the syntactic bicategory `P.freeQuotient` of binary words, binary
sentences and classes of paragraphs under the finest admissible congruence containing `R` is
free on `P` in the sense of `SymmetricMonoidalPresentation.IsFree`. Two paragraphs have the same
value under its tautological model `P.freeModel` exactly when they have the same class, and exactly
when they have the same value under every model of `P`.
-/

universe u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace SymmetricMonoidalPresentation

open SymmetricMonoidalComputad

variable (P : SymmetricMonoidalPresentation.{u})

/-- The tautological model of a presentation in its syntactic bicategory `F(G)/R`. -/
def freeModel : P.Model P.freeQuotient :=
  P.tautModel P.isAdmissible_freeRel fun _ _ _ _ _ _ => P.freeRel_of_rel

/-- Two paragraphs have the same class in `F(G)/R` exactly when they have the same value under
every model of the presentation. -/
theorem freeModel_paragraph_eq_iff {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (p q : Paragraph P.gen₂ f g) :
    P.freeModel.paragraph p = P.freeModel.paragraph q ↔
      ∀ (N : SymMonBicat.{u, u, u}) (φ : P.Model N), φ.paragraph p = φ.paragraph q :=
  ⟨fun e _ φ => φ.eq_of_freeRel ((P.tautModel_paragraph_eq_iff _ _ p q).1 e),
    fun e => e P.freeQuotient P.freeModel⟩

/-- The syntactic bicategory `F(G)/R` of a presentation is free on it. -/
theorem isFree_freeQuotient : P.IsFree P.freeQuotient :=
  P.isFree_quotient P.isAdmissible_freeRel (fun _ _ _ _ _ _ => P.freeRel_of_rel)
    fun _ _ h _ φ => φ.eq_of_freeRel h

/-- Every presentation has a free symmetric monoidal bicategory. -/
theorem exists_isFree : ∃ F : SymMonBicat.{u, u, u}, P.IsFree F :=
  ⟨P.freeQuotient, P.isFree_freeQuotient⟩

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
