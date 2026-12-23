/-
Transport of a model along equivalences of the generating objects.
-/
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.EvalComponents
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.TransportModel
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Inverts

/-!
# Models with new values at the generating objects and 1-morphisms

Given a model, equivalences from its values at the generating objects and squares on these to new
values at the generating 1-morphisms, the new values extend to a model whose evaluation is
equivalent to the given one and for which the squares commute with the generating 2-morphisms.

* `Classification.exists_changeValues`: this model.
* `Classification.valuesComponents_comp` and its companions: the squares at composites, tensor
  products, identities and at the structure 1-morphisms of a generating object.
-/

universe w v u u'

open CategoryTheory Bicategory CategoryTheory.Prod

namespace BordismPresentation

namespace Classification

open Canon Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation.Free
  Canon.SymmetricMonoidalBicategoryData

variable {P : Canon.SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [Canon.SymmetricMonoidalBicategory C] (I : P.Model C) {o : P.Obj → C}
  (φ : ∀ x, I.obj x ⟶ o x)

/-- The tensor products of the given 1-morphisms along a word, for values at the generating objects
alone. -/
@[reducible]
def wordMap : ∀ w : Word P.Obj, w.eval I.obj ⟶ w.eval o
  | .unit => 𝟙 _
  | .of x => φ x
  | .tensor a b => tensorHom (wordMap a) (wordMap b)

/-- The tensor products of equivalences along a word are equivalences. -/
theorem nonempty_weakInverse_wordMap
    (hφ : ∀ x, Nonempty (Σ g : o x ⟶ I.obj x, WeakInverse (φ x) g)) :
    ∀ w : Word P.Obj, Nonempty (Σ g : w.eval o ⟶ w.eval I.obj, WeakInverse (wordMap I φ w) g)
  | .unit => ⟨⟨𝟙 _, WeakInverse.id _⟩⟩
  | .of x => hφ x
  | .tensor a b => by
    obtain ⟨⟨g, i⟩⟩ := nonempty_weakInverse_wordMap hφ a
    obtain ⟨⟨g', i'⟩⟩ := nonempty_weakInverse_wordMap hφ b
    exact ⟨⟨tensorHom g g', i.tensor i'⟩⟩

variable (h : ∀ {x y : Word P.Obj}, P.Hom x y → (x.eval o ⟶ y.eval o))
  (σ : ∀ {x y : Word P.Obj} (f : P.Hom x y),
    BicatSquare (I.hom f) (h f) (wordMap I φ x) (wordMap I φ y))

/-- The new values, as a model without 2-morphisms. -/
abbrev valuesBase : (coherencePresentation P).Model C where
  obj := o
  hom f := h (x := _) (y := _) f
  hom₂ η := η.2.elim
  rel h := h.elim

/-- The tensor products of the given 1-morphisms as components. -/
abbrev valuesComponents :
    Components (includeHomomorphism (evalHomomorphism I)).toSymmetricMonoidalHomomorphismData
      (evalHomomorphism (valuesBase (P := P) @h)).toSymmetricMonoidalHomomorphismData where
  app a := wordMap I φ a.word
  tensorCell a b := BicatSquare.id (tensorHom (wordMap I φ a.word) (wordMap I φ b.word))
  unitCell := λ_ _

/-- The square at a composite sentence is the pasting. -/
theorem valuesComponents_comp {x y z : Word P.Obj} (g : Sentence P.Hom x y)
    (g' : Sentence P.Hom y z) :
    (valuesComponents I φ @h).sentenceSquare @σ (g.comp g') =
      BicatSquare.paste ((valuesComponents I φ @h).sentenceSquare @σ g)
        ((valuesComponents I φ @h).sentenceSquare @σ g') := by
  refine Iso.ext ?_
  simp [Components.sentenceSquare]
  erw [id_whiskerRight, Category.comp_id]
  erw [Category.id_comp]

/-- The square at a tensor product of sentences is the tensor product of the squares. -/
theorem valuesComponents_tensor {x y x' y' : Word P.Obj} (g : Sentence P.Hom x y)
    (g' : Sentence P.Hom x' y') :
    (valuesComponents I φ @h).sentenceSquare @σ (g.tensor g') =
      BicatSquare.tensor ((valuesComponents I φ @h).sentenceSquare @σ g)
        ((valuesComponents I φ @h).sentenceSquare @σ g') :=
  BicatSquare.solveLeft_id _

/-- The square at an identity sentence is the identity square. -/
theorem valuesComponents_id (x : Word P.Obj) :
    (valuesComponents I φ @h).sentenceSquare @σ (Sentence.id x : Sentence P.Hom x x) =
      BicatSquare.id (wordMap I φ x) := by
  refine Iso.ext ?_
  simp [Components.sentenceSquare]
  erw [id_whiskerRight, Category.comp_id]
  erw [Category.id_comp]

/-- The square at the associator of generating objects is that of the structure. -/
theorem valuesComponents_assoc (x y z : P.Obj) :
    (valuesComponents I φ @h).sentenceSquare @σ
        (Sentence.assoc (.of x) (.of y) (.of z) : Sentence P.Hom _ _) =
      associatorNat (φ x) (φ y) (φ z) :=
  Components.evalComponents_associatorSquare (I := coherenceModel I)
    (J := valuesBase (P := P) @h) φ _ _ _

/-- The square at the left unit constraint of a generating object is that of the structure. -/
theorem valuesComponents_leftUnitor (x : P.Obj) :
    (valuesComponents I φ @h).sentenceSquare @σ
        (Sentence.leftUnitor (.of x) : Sentence P.Hom _ _) =
      leftUnitorNat (φ x) :=
  Components.evalComponents_leftUnitorSquare (I := coherenceModel I)
    (J := valuesBase (P := P) @h) φ _

/-- The square at the braiding of generating objects is that of the structure. -/
theorem valuesComponents_braiding (x y : P.Obj) :
    (valuesComponents I φ @h).sentenceSquare @σ
        (Sentence.braiding (.of x) (.of y) : Sentence P.Hom _ _) =
      braidingNat (φ x) (φ y) :=
  Components.evalComponents_braidingSquare (I := coherenceModel I)
    (J := valuesBase (P := P) @h) φ _ _

include σ in
/-- The new values extend to a model with an equivalent evaluation, for which the squares commute
with the generating 2-morphisms. -/
theorem exists_changeValues (hφ : ∀ x, Nonempty (Σ g : o x ⟶ I.obj x, WeakInverse (φ x) g)) :
    ∃ k : ∀ {x y : Word P.Obj} {f g : Sentence P.Hom x y}, P.Hom₂ f g →
        (f.eval o @h ⟶ g.eval o @h),
      ∃ hk : ∀ {x y : Word P.Obj} {f g : Sentence P.Hom x y}
          {η θ : P.toSymmetricMonoidalComputad.Paragraph f g}, P.Rel η θ →
          (Interpretation.mk (G := P.toSymmetricMonoidalComputad) o @h @k).eval₂ η =
            (Interpretation.mk (G := P.toSymmetricMonoidalComputad) o @h @k).eval₂ θ,
        AreEquivalentObjects (evalHomomorphism I)
            (evalHomomorphism (P := P) ⟨⟨o, @h, @k⟩, @hk⟩) ∧
          ∀ {x y : Word P.Obj} {f g : Sentence P.Hom x y} (η : P.Hom₂ f g),
            wordMap I φ x ◁ k η ≫
                ((valuesComponents I φ @h).sentenceSquare @σ g).hom =
              ((valuesComponents I φ @h).sentenceSquare @σ f).hom ≫
                I.hom₂ η ▷ wordMap I φ y := by
  let winv := fun w => (nonempty_weakInverse_wordMap I φ hφ w).some
  let D := valuesComponents I φ @h
  refine ⟨(transportModel D @σ winv).hom₂, (transportModel D @σ winv).rel,
    areEquivalentObjects_transportModel D @σ winv, fun η => ?_⟩
  exact (exists_transportHom₂ D @σ winv η).choose_spec

end Classification

end BordismPresentation
