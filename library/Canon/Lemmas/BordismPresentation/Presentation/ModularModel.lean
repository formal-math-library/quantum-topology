/-
Models of the braided presentation and of presentations with further relations.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# Models of presentations which refine the braided presentation

The braided and the anomaly-free modular presentation have the same generators.  A presentation
with these generators whose relations contain those of the braided presentation has the models of
the braided presentation as far as data and laws of a modular object are concerned.

* `BordismPresentation.refinedPresentation R`: the generators with the relations `R`.
* `BordismPresentation.toModular`, `BordismPresentation.refinedData`: the underlying model of
  the braided presentation and its data.
* `BordismPresentation.isModular_braidedData`, `BordismPresentation.modularModelOfData`:
  models of the braided presentation are modular objects.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace BordismPresentation

/-- Relations on the paragraphs in the generators of the braided presentation. -/
abbrev ParagraphRelation : Type u :=
  ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
    Paragraph RibbonGen₂.{u} f g → Paragraph RibbonGen₂.{u} f g → Prop

/-- The generators of the braided presentation with the relations `R`. -/
abbrev refinedPresentation (R : ParagraphRelation.{u}) : SymmetricMonoidalPresentation.{u} where
  toSymmetricMonoidalComputad := ribbonComputad.{u}
  rel p q := R p q

/-- The relations `R` contain those of the braided presentation. -/
abbrev RefinesModular (R : ParagraphRelation.{u}) : Prop :=
  ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
    (p q : Paragraph RibbonGen₂.{u} f g), braidedPresentation.{u}.rel p q → R p q

variable {N : SymMonBicat.{w, v, u₁}}

/-- The model of the braided presentation under a model with more relations. -/
def toModular {R : ParagraphRelation.{u}} (hR : RefinesModular R)
    (φ : (refinedPresentation R).Model N) : braidedPresentation.{u}.Model N where
  obj := φ.obj
  hom := φ.hom
  hom₂ := φ.hom₂
  rel_eq p q h := φ.rel_eq p q (hR p q h)

/-- The data of a model with more relations than those of the braided presentation. -/
abbrev refinedData {R : ParagraphRelation.{u}} (hR : RefinesModular R)
    (φ : (refinedPresentation R).Model N) : ModularObjectData N :=
  (toModular hR φ).braidedData

/-- The anomaly-free modular presentation refines the braided presentation. -/
theorem refinesModular_anomalyFree :
    RefinesModular anomalyFreeModularPresentation.{u}.rel :=
  fun p q h => (anomalyFree_rel_iff p q).2 (.inl h)

variable (D : ModularObjectData N)

/-- Every relation of the braided presentation holds for the data exactly when the data form a
modular object. -/
theorem forall_modular_rel_iff :
    (∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
        (p q : Paragraph RibbonGen₂.{u} f g), braidedPresentation.{u}.rel p q →
          dataValue D p = dataValue D q) ↔ D.IsModular := by
  constructor
  · intro h
    refine ⟨(forall_relations_iff D).1 (List.forall_iff_forall_mem.2 ?_), ?_, ?_⟩
    · rintro ⟨a, b, f, g, p, q⟩ hx
      exact h p q (.inl hx)
    · exact (dataValue_bubble D _ _).symm.trans (h _ _ (.inr (.inl rfl)))
    · exact (dataValue_bubble D _ _).symm.trans (h _ _ (.inr (.inr rfl)))
  · rintro ⟨hR, hM, hM'⟩ a b f g p q (hx | hx | hx)
    · exact List.forall_iff_forall_mem.1 ((forall_relations_iff D).2 hR) _ hx
    · cases hx
      exact (dataValue_bubble D _ _).trans hM
    · cases hx
      exact (dataValue_bubble D _ _).trans hM'

/-- A modular object is a model of the braided presentation. -/
def modularModelOfData (hD : D.IsModular) : braidedPresentation.{u}.Model N where
  obj _ := D.obj
  hom := dataHom D
  hom₂ := dataHom₂ D
  rel_eq p q h := (forall_modular_rel_iff D).2 hD p q h

omit D

/-- The data of a model of the braided presentation form a modular object. -/
theorem isModular_braidedData (κ : braidedPresentation.{u}.Model N) :
    κ.braidedData.IsModular := by
  refine (forall_modular_rel_iff κ.braidedData).1 fun {a b f g} p q h => ?_
  have hv : ∀ r : Paragraph RibbonGen₂.{u} f g,
      HEq (κ.paragraph r) (dataValue κ.braidedData r) := fun r =>
    evalParagraph_heq_dataValue κ.braidedData κ.hom κ.hom₂
      (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) r
  exact eq_of_heq ((hv p).symm.trans ((heq_of_eq (κ.rel_eq p q h)).trans (hv q)))

end BordismPresentation
