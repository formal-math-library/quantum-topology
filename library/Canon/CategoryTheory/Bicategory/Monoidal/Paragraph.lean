/-
One-atom paragraphs, whiskerings and coherence paragraphs of a symmetric monoidal computad.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation

/-!
# One-atom paragraphs and coherence paragraphs

The relations of a presentation of a symmetric monoidal bicategory are pairs of paragraphs in
its generating 2-morphisms.  This file names the paragraphs with a single atom, from which
relations are written down, and singles out the paragraphs in which no generating 2-morphism
occurs.

## Main definitions

* `BinarySentence.id a`: the identity sentence of a binary word.
* `Paragraph.ofGen e`, `Paragraph.ofSym x`, `Paragraph.ofSymInv x`, `Paragraph.idCell f`: the
  paragraph of a generating 2-morphism, of a structure symbol, of the formal inverse of a
  structure symbol, and the identity paragraph of a sentence.
* `Paragraph.hcomp p p'`, `Paragraph.tensor p p'`: the horizontal composite and the tensor
  product of two paragraphs, as paragraphs; `Paragraph.whiskerLeft`, `Paragraph.whiskerRight`:
  the horizontal composites with an identity paragraph.
* `Paragraph.IsCoherence p`: no generating 2-morphism occurs in `p`.

## Implementation notes

Sentences compose as functions do: in `f.comp g` the sentence `g` is applied first.  Paragraphs
concatenate in the same order: `p.append q` is `q` followed by `p`.
-/

universe u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}

/-- The identity sentence of the binary word `a`: the one-word sentence of the symbol `I_a`. -/
abbrev BinarySentence.id (a : FreeMonoidalCategory G₀) : BinarySentence G₁ a a :=
  .word (.sym (.id a))

namespace Paragraph

/-- The paragraph whose only atom is the generating 2-morphism `e`. -/
abbrev ofGen {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g) :
    Paragraph G₂ f g :=
  .single (.word (.gen e))

/-- The paragraph whose only atom is the structure symbol `x`. -/
abbrev ofSym {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) : Paragraph G₂ f g :=
  .single (.word (.sym x))

/-- The paragraph whose only atom is the formal inverse `x⁻¹` of the structure symbol `x`. -/
abbrev ofSymInv {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) : Paragraph G₂ g f :=
  .single (.word (.symInv x))

/-- The identity paragraph of the sentence `f`: its only atom is the symbol `id_f`. -/
abbrev idCell {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) : Paragraph G₂ f f :=
  ofSym (.id f)

/-- The horizontal composite `p ∗ p'` of two paragraphs, as a paragraph with one atom; `p'` is
the paragraph between the sentences which are applied first. -/
abbrev hcomp {a b c : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ b c}
    {f' g' : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g') :
    Paragraph G₂ (f.comp f') (g.comp g') :=
  .single (.hcomp p p')

/-- The tensor product `p ⊗ p'` of two paragraphs, as a paragraph with one atom. -/
abbrev tensor {a b a' b' : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {f' g' : BinarySentence G₁ a' b'} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g') :
    Paragraph G₂ (f.tensor f') (g.tensor g') :=
  .single (.tensor p p')

/-- The paragraph `id_f ∗ p` from `f ∘ g` to `f ∘ g'`, for a paragraph `p` from `g` to `g'`. -/
abbrev whiskerLeft {a b c : FreeMonoidalCategory G₀} (f : BinarySentence G₁ b c)
    {g g' : BinarySentence G₁ a b} (p : Paragraph G₂ g g') :
    Paragraph G₂ (f.comp g) (f.comp g') :=
  hcomp (idCell f) p

/-- The paragraph `p ∗ id_g` from `f ∘ g` to `f' ∘ g`, for a paragraph `p` from `f` to `f'`. -/
abbrev whiskerRight {a b c : FreeMonoidalCategory G₀} {f f' : BinarySentence G₁ b c}
    (p : Paragraph G₂ f f') (g : BinarySentence G₁ a b) :
    Paragraph G₂ (f.comp g) (f'.comp g) :=
  hcomp p (idCell g)

end Paragraph

/-- No generating 2-morphism occurs in the paragraph: each of its atoms is a structure symbol,
the formal inverse of one, or a horizontal composite or a tensor product of two paragraphs in
which no generating 2-morphism occurs.  In the free symmetric monoidal bicategory such a
paragraph stands for a coherence isomorphism. -/
def Paragraph.IsCoherence {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) : Prop :=
  Paragraph.rec (motive_1 := fun _ _ _ => Prop) (motive_2 := fun _ _ _ => Prop)
    (fun e => BinaryWord₂.rec (fun _ => False) (fun _ => True) (fun _ => True) e)
    (fun _ _ hp hp' => hp ∧ hp') (fun _ _ hp hp' => hp ∧ hp') (fun _ hx => hx)
    (fun _ _ hx hp => hx ∧ hp) p

end CategoryTheory.Bicategory
