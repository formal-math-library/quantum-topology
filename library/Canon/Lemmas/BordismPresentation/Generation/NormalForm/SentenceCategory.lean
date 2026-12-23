/-
The symmetric monoidal category of sentences up to isomorphisms by values of paragraphs.
-/
import Canon.Lemmas.BordismPresentation.Generation.ParagraphIso
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Sentences up to paragraphs

For values of the generators of a symmetric monoidal computad in a symmetric monoidal bicategory,
the binary words and the classes of binary sentences up to `ParagraphIsomorphic` form a symmetric
monoidal category: every equation of a symmetric monoidal category is a structure symbol.

## Main definitions

* `BordismPresentation.Generation.SentenceCat`: the binary words, as objects of this category.
* `BordismPresentation.Generation.SentenceCat.cls`: the class of a sentence.
-/

universe w v u₁ u

open CategoryTheory Bicategory MonoidalCategory

namespace BordismPresentation.Generation

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- The binary words, as objects of the category of sentences up to paragraph-isomorphism. -/
structure SentenceCat (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)
    {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
    (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
    {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
      BinarySentence G₁ a b → Type u}
    (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
      (N.evalSentence o m f ⟶ N.evalSentence o m g)) : Type u where
  /-- The binary word. -/
  word : FreeMonoidalCategory G₀

namespace SentenceCat

variable {N o m t}

/-- Paragraph-isomorphism of sentences between two words, as a setoid. -/
def setoid (a b : FreeMonoidalCategory G₀) : Setoid (BinarySentence G₁ a b) :=
  ⟨ParagraphIsomorphic N o m t, ⟨.refl, .symm, .trans⟩⟩

instance category : Category (SentenceCat N o m t) where
  Hom X Y := _root_.Quotient (setoid (N := N) (o := o) (m := m) (t := t) X.word Y.word)
  id X := _root_.Quotient.mk _ (.id X.word)
  comp {X Y Z} f g := _root_.Quotient.map₂
    (fun (f : BinarySentence G₁ X.word Y.word) (g : BinarySentence G₁ Y.word Z.word) => g.comp f)
    (fun _ _ hf _ _ hg => ParagraphIsomorphic.comp hg hf) f g
  id_comp f := _root_.Quotient.inductionOn f fun f =>
    _root_.Quotient.sound (ParagraphIsomorphic.comp_id f)
  comp_id f := _root_.Quotient.inductionOn f fun f =>
    _root_.Quotient.sound (ParagraphIsomorphic.id_comp f)
  assoc f g h := _root_.Quotient.inductionOn₃ f g h fun f g h =>
    _root_.Quotient.sound (ParagraphIsomorphic.assoc f g h).symm

/-- The class of a sentence. -/
def cls {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) :
    (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩ :=
  _root_.Quotient.mk _ f

/-- Paragraph-isomorphic sentences have the same class. -/
theorem cls_congr {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (h : ParagraphIsomorphic N o m t f g) :
    (cls f : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩) = cls g :=
  _root_.Quotient.sound h

/-- Sentences with the same class are paragraph-isomorphic. -/
theorem paragraphIsomorphic_of_cls_eq {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (h : (cls f : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩) = cls g) :
    ParagraphIsomorphic N o m t f g :=
  _root_.Quotient.exact h

/-- Every morphism is the class of a sentence. -/
theorem exists_cls_eq {X Y : SentenceCat N o m t} (f : X ⟶ Y) :
    ∃ f₀ : BinarySentence G₁ X.word Y.word, cls f₀ = f :=
  _root_.Quotient.exists_rep f

/-- A structure symbol and its formal inverse give an isomorphism. -/
def symbolIso {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    (⟨a⟩ : SentenceCat N o m t) ≅ ⟨b⟩ where
  hom := cls (.word (.sym x))
  inv := cls (.word (.symInv x))
  hom_inv_id := cls_congr (ParagraphIsomorphic.ofSymbol (.unit x)).symm
  inv_hom_id := cls_congr (.ofSymbol (.counit x))

/-- The tensor product of two classes. -/
def tensor {X₁ Y₁ X₂ Y₂ : SentenceCat N o m t} :
    (X₁ ⟶ Y₁) → (X₂ ⟶ Y₂) →
      ((⟨X₁.word.tensor X₂.word⟩ : SentenceCat N o m t) ⟶ ⟨Y₁.word.tensor Y₂.word⟩) :=
  _root_.Quotient.map₂
    (fun (f : BinarySentence G₁ X₁.word Y₁.word) (g : BinarySentence G₁ X₂.word Y₂.word) =>
      f.tensor g)
    fun _ _ hf _ _ hg => ParagraphIsomorphic.tensor hf hg

instance monoidalCategory : MonoidalCategory (SentenceCat N o m t) :=
  letI : MonoidalCategoryStruct (SentenceCat N o m t) :=
    { tensorObj := fun X Y => ⟨X.word.tensor Y.word⟩
      tensorHom := fun f g => tensor f g
      whiskerLeft := fun X _ _ f => tensor (𝟙 X) f
      whiskerRight := fun f Y => tensor f (𝟙 Y)
      tensorUnit := ⟨.unit⟩
      associator := fun X Y Z => symbolIso (.assoc X.word Y.word Z.word)
      leftUnitor := fun X => symbolIso (.leftUnitor X.word)
      rightUnitor := fun X => (symbolIso (.rightUnitor X.word)).symm }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => cls_congr (ParagraphIsomorphic.tensor_id X.word Y.word))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
      obtain ⟨f₁, rfl⟩ := exists_cls_eq f₁
      obtain ⟨f₂, rfl⟩ := exists_cls_eq f₂
      obtain ⟨g₁, rfl⟩ := exists_cls_eq g₁
      obtain ⟨g₂, rfl⟩ := exists_cls_eq g₂
      exact cls_congr (ParagraphIsomorphic.tensor_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f₁ f₂ f₃ => by
      obtain ⟨f₁, rfl⟩ := exists_cls_eq f₁
      obtain ⟨f₂, rfl⟩ := exists_cls_eq f₂
      obtain ⟨f₃, rfl⟩ := exists_cls_eq f₃
      exact cls_congr (ParagraphIsomorphic.ofSymbol (.assocNat f₁ f₂ f₃)).symm)
    (leftUnitor_naturality := fun f => by
      obtain ⟨f, rfl⟩ := exists_cls_eq f
      exact cls_congr (ParagraphIsomorphic.ofSymbol (.leftUnitNat f)).symm)
    (rightUnitor_naturality := fun {X Y} f => by
      obtain ⟨f, rfl⟩ := exists_cls_eq f
      have h : (symbolIso (.rightUnitor X.word)).hom ≫
            tensor (cls f) (𝟙 (⟨.unit⟩ : SentenceCat N o m t)) =
          cls f ≫ (symbolIso (N := N) (o := o) (m := m) (t := t)
            (.rightUnitor Y.word)).hom :=
        cls_congr (ParagraphIsomorphic.ofSymbol (.rightUnitNat f))
      exact ((Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 h.symm).trans
        (Category.assoc _ _ _))).symm)
    (pentagon := fun W X Y Z => cls_congr
      (.ofSymbol (.pentagonator W.word X.word Y.word Z.word)))
    (triangle := fun X Y => by
      have h : tensor (symbolIso (.rightUnitor X.word)).hom (𝟙 Y) ≫
          (symbolIso (.assoc X.word .unit Y.word)).hom ≫
            tensor (𝟙 X) (symbolIso (.leftUnitor Y.word)).hom =
          𝟙 (⟨X.word.tensor Y.word⟩ : SentenceCat N o m t) :=
        cls_congr (.ofSymbol (.middleUnitor X.word Y.word))
      have h' : tensor (symbolIso (.rightUnitor X.word)).inv (𝟙 Y) ≫
          tensor (symbolIso (.rightUnitor X.word)).hom (𝟙 Y) =
            𝟙 (⟨(X.word.tensor .unit).tensor Y.word⟩ : SentenceCat N o m t) :=
        cls_congr ((ParagraphIsomorphic.tensor_comp _ _ _ _).symm.trans
          ((ParagraphIsomorphic.tensor (.ofSymbol (.counit (.rightUnitor X.word)))
            (ParagraphIsomorphic.id_comp _)).trans (ParagraphIsomorphic.tensor_id _ _)))
      exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) h'.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.comp_id _)))))

instance symmetricCategory : SymmetricCategory (SentenceCat N o m t) where
  braiding X Y :=
    { hom := cls (.word (.sym (.braid X.word Y.word)))
      inv := cls (.word (.sym (.braid Y.word X.word)))
      hom_inv_id := cls_congr (ParagraphIsomorphic.ofSymbol (.syllepsis X.word Y.word)).symm
      inv_hom_id := cls_congr (ParagraphIsomorphic.ofSymbol (.syllepsis Y.word X.word)).symm }
  braiding_naturality_right X _ _ f := by
    obtain ⟨f, rfl⟩ := exists_cls_eq f
    exact cls_congr (ParagraphIsomorphic.ofSymbol (.braidNat (.id X.word) f)).symm
  braiding_naturality_left f Z := by
    obtain ⟨f, rfl⟩ := exists_cls_eq f
    exact cls_congr (ParagraphIsomorphic.ofSymbol (.braidNat f (.id Z.word))).symm
  hexagon_forward X Y Z := cls_congr
    ((ParagraphIsomorphic.ofSymbol (.hexR X.word Y.word Z.word)))
  hexagon_reverse X Y Z := cls_congr
    ((ParagraphIsomorphic.ofSymbol (.hexS X.word Y.word Z.word)))
  symmetry X Y := cls_congr (ParagraphIsomorphic.ofSymbol (.syllepsis X.word Y.word)).symm

end SentenceCat

end BordismPresentation.Generation
