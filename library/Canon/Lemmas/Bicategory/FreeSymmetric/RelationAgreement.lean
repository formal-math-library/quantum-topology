/-
The relation of a presentation, given by its interpretations, is the finest admissible congruence
that contains the generating relations.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.ChosenInverses
import Canon.Lemmas.Bicategory.FreeSymmetric.ComputadQuotient

/-!
# Two descriptions of the relation on paragraphs

The 2-morphisms of the symmetric monoidal bicategory of a presentation `P = (G, R)` are classes of
paragraphs. Two paragraphs are identified by `P.Rel` when every interpretation that satisfies `R`
gives them the same value, and by `P.freeRel` when every admissible congruence that contains `R`
does. The two relations are one.

* `AdditionalLemmas.rel_iff_freeRel`: the relation of a presentation.
* `AdditionalLemmas.computad_freeRel_iff`: the relation of a 2-computad, without generating relations.
-/

universe u

open CategoryTheory Bicategory CategoryTheory.Bicategory

namespace AdditionalLemmas

variable {P : SymmetricMonoidalPresentation.{u}}

set_option smartUnfolding false in
/-- The model of a presentation that an interpretation satisfying its relations gives. -/
noncomputable def modelOfInterpretation {N : SymmetricMonoidalBicat.{u, u, u}}
    (κ : N.Interpretation P.gen₂)
    (h : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (r s : Paragraph P.gen₂ f g), P.rel r s → κ.evalParagraph r = κ.evalParagraph s) :
    P.Model (toSymMonBicat N) where
  obj := κ.obj
  hom := κ.hom
  hom₂ := canonicalHom₂ κ
  rel_eq r s hr := (evalParagraph_eq_iff κ r s).1 (h r s hr)

set_option smartUnfolding false in
/-- The interpretation that a model of a presentation gives, with the adjoint inverses of the
symmetric monoidal bicategory. -/
noncomputable def interpretationOfModel {M : SymMonBicat.{u, u, u}} (φ : P.Model M) :
    M.toSymmetricMonoidalBicat.Interpretation P.gen₂ :=
  withInverses M.toSymmetricMonoidalBicat φ.obj (.canonical _ _) φ.hom φ.hom₂

set_option smartUnfolding false in
/-- Two paragraphs have the same value under the interpretation of a model exactly when they have
the same value under the model. -/
theorem interpretationOfModel_eq_iff {M : SymMonBicat.{u, u, u}} (φ : P.Model M)
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p q : Paragraph P.gen₂ f g) :
    (interpretationOfModel φ).evalParagraph p = (interpretationOfModel φ).evalParagraph q ↔
      φ.paragraph p = φ.paragraph q :=
  withInverses_eq_iff M.toSymmetricMonoidalBicat φ.obj (.canonical _ _) φ.hom φ.hom₂ p q

/-- Two paragraphs have the same value under every interpretation that satisfies the generating
relations exactly when the finest admissible congruence containing these relations identifies
them. -/
theorem rel_iff_freeRel {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p q : Paragraph P.gen₂ f g) : P.Rel p q ↔ P.freeRel p q := by
  refine ⟨fun h => ?_, fun h N κ hκ => ?_⟩
  · exact (P.tautModel_paragraph_eq_iff _ _ p q).1 <|
      (interpretationOfModel_eq_iff P.freeModel p q).1 <| h _ _ fun r s hr =>
        (interpretationOfModel_eq_iff P.freeModel r s).2 (P.freeModel.rel_eq r s hr)
  · exact (evalParagraph_eq_iff κ p q).2 ((modelOfInterpretation κ hκ).eq_of_freeRel h)

/-- Two paragraphs have the same value under every interpretation of a 2-computad exactly when the
finest admissible congruence identifies them. -/
theorem computad_freeRel_iff (G : SymmetricMonoidalComputad.{u}) {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} (p q : Paragraph G.gen₂ f g) :
    G.FreeRel p q ↔ G.freeRel p q := by
  let P : SymmetricMonoidalPresentation.{u} := ⟨G, fun _ _ => False⟩
  exact Iff.trans ⟨fun h N κ _ => h N κ, fun h N κ => h N κ fun _ _ hr => hr.elim⟩
    ((rel_iff_freeRel (P := P) p q).trans ((P.freeRel_iff p q).trans
      ⟨fun h r hr => h r hr fun _ _ _ _ _ _ hst => hst.elim, fun h r hr _ => h r hr⟩))

end AdditionalLemmas
