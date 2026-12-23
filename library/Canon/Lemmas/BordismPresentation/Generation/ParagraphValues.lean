/-
The 2-cells which are values of paragraphs, and their closure properties.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.CategoryTheory.Bicategory.Monoidal.Paragraph

/-!
# Values of paragraphs

Given values of the generators of a symmetric monoidal computad in a symmetric monoidal
bicategory `N`, a 2-cell between the values of two binary sentences may or may not be the value
of a paragraph between them.  The 2-cells which are values contain the identities and the values
of the structure symbols, and are closed under composition, whiskering by values of sentences and
tensor product.

## Main definitions

* `BordismPresentation.Generation.IsParagraphValue`: the 2-cell is the value of some paragraph.

## Main results

* `IsParagraphValue.id`, `comp`, `sym`, `symInv`, `gen`: the basic cells.
* `IsParagraphValue.whiskerLeft`, `whiskerRight`, `tensor`, `tensor_left`, `tensor_right`: the
  operations of `N`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation.Generation

variable {N : SymMonBicat.{w, v, u₁}} {G₀ : Type u} {o : G₀ → N.carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}

variable (N o m t) in
/-- The 2-cell `η` between the values of the sentences `f` and `g` is the value of some paragraph
from `f` to `g`. -/
def IsParagraphValue {a b : FreeMonoidalCategory G₀} (f g : BinarySentence G₁ a b)
    (η : N.evalSentence o m f ⟶ N.evalSentence o m g) : Prop :=
  ∃ p : Paragraph G₂ f g, N.evalParagraph o m t p = η

namespace IsParagraphValue

variable {a b c a' b' : FreeMonoidalCategory G₀}

/-- The value of a generating 2-morphism is the value of a paragraph. -/
theorem gen {f g : BinarySentence G₁ a b} (e : G₂ f g) : IsParagraphValue N o m t f g (t e) :=
  ⟨.ofGen e, by simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf]⟩

/-- The value of a structure symbol is the value of a paragraph. -/
theorem sym {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) :
    IsParagraphValue N o m t f g (N.evalSymbol₂ o m x).hom :=
  ⟨.ofSym x, by simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf]⟩

/-- The inverse of the value of a structure symbol is the value of a paragraph. -/
theorem symInv {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) :
    IsParagraphValue N o m t g f (N.evalSymbol₂ o m x).inv :=
  ⟨.ofSymInv x, by simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf]⟩

/-- An identity 2-cell is the value of a paragraph. -/
theorem id (f : BinarySentence G₁ a b) : IsParagraphValue N o m t f f (𝟙 _) :=
  ⟨.idCell f, by simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf,
    SymMonBicat.evalSymbol₂With]⟩

/-- The composite of two values of paragraphs is the value of a paragraph. -/
theorem comp {f g h : BinarySentence G₁ a b} {η : N.evalSentence o m f ⟶ N.evalSentence o m g}
    {θ : N.evalSentence o m g ⟶ N.evalSentence o m h} (hη : IsParagraphValue N o m t f g η)
    (hθ : IsParagraphValue N o m t g h θ) : IsParagraphValue N o m t f h (η ≫ θ) := by
  obtain ⟨p, rfl⟩ := hη
  obtain ⟨q, rfl⟩ := hθ
  exact ⟨q.append p, N.evalParagraph_append o m t q p⟩

/-- Whiskering a value of a paragraph by the value of a sentence applied first gives the value of
a paragraph. -/
theorem whiskerLeft (h : BinarySentence G₁ a b) {f g : BinarySentence G₁ b c}
    {η : N.evalSentence o m f ⟶ N.evalSentence o m g} (hη : IsParagraphValue N o m t f g η) :
    IsParagraphValue N o m t (f.comp h) (g.comp h) (N.evalSentence o m h ◁ η) := by
  obtain ⟨p, rfl⟩ := hη
  exact ⟨p.whiskerRight h, by
    simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With]
    exact Category.id_comp _⟩

/-- Whiskering a value of a paragraph by the value of a sentence applied afterwards gives the
value of a paragraph. -/
theorem whiskerRight {f g : BinarySentence G₁ a b}
    {η : N.evalSentence o m f ⟶ N.evalSentence o m g} (hη : IsParagraphValue N o m t f g η)
    (l : BinarySentence G₁ b c) :
    IsParagraphValue N o m t (l.comp f) (l.comp g) (η ▷ N.evalSentence o m l) := by
  obtain ⟨p, rfl⟩ := hη
  exact ⟨p.whiskerLeft l, by
    simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With]
    exact Category.comp_id _⟩

/-- The tensor product of two values of paragraphs is the value of a paragraph. -/
theorem tensor {f g : BinarySentence G₁ a b} {f' g' : BinarySentence G₁ a' b'}
    {η : N.evalSentence o m f ⟶ N.evalSentence o m g}
    {η' : N.evalSentence o m f' ⟶ N.evalSentence o m g'}
    (hη : IsParagraphValue N o m t f g η) (hη' : IsParagraphValue N o m t f' g' η') :
    IsParagraphValue N o m t (f.tensor f') (g.tensor g')
      (tensorMap₂ N.monoidal.tensor η η') := by
  obtain ⟨p, rfl⟩ := hη
  obtain ⟨q, rfl⟩ := hη'
  exact ⟨p.tensor q, by simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf]; rfl⟩

/-- The tensor product of an identity with a value of a paragraph is the value of a paragraph. -/
theorem tensor_left (h : BinarySentence G₁ a b) {f g : BinarySentence G₁ a' b'}
    {η : N.evalSentence o m f ⟶ N.evalSentence o m g} (hη : IsParagraphValue N o m t f g η) :
    IsParagraphValue N o m t (h.tensor f) (h.tensor g)
      (tensorMap₂ N.monoidal.tensor (𝟙 (N.evalSentence o m h)) η) :=
  (IsParagraphValue.id h).tensor hη

/-- The tensor product of a value of a paragraph with an identity is the value of a paragraph. -/
theorem tensor_right {f g : BinarySentence G₁ a b}
    {η : N.evalSentence o m f ⟶ N.evalSentence o m g} (hη : IsParagraphValue N o m t f g η)
    (h : BinarySentence G₁ a' b') :
    IsParagraphValue N o m t (f.tensor h) (g.tensor h)
      (tensorMap₂ N.monoidal.tensor η (𝟙 (N.evalSentence o m h))) :=
  hη.tensor (IsParagraphValue.id h)

end IsParagraphValue

end BordismPresentation.Generation
