/-
Homomorphisms with given values on all composites of generators.
-/
import Canon.BordismPresentation.Carries

/-!
# Agreement on composites

* `BordismPresentation.CarriesComposites Z κ φ`: `Z` is strict and takes every word, sentence and
  paragraph in the generators, as `κ` evaluates it, to its value under `φ`.  The homomorphism out
  of a free bicategory given by a model has this property, and with it that model is carried to
  the given one (`CarriesComposites.toCarriesTo`).
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ u

open CategoryTheory Bicategory

namespace BordismPresentation

variable {P : SymmetricMonoidalPresentation.{u}} {M : SymMonBicat.{w₁, v₁, u₁}}
  {N : SymMonBicat.{w₂, v₂, u₂}}

/-- The homomorphism `Z` is strict and takes the values under `κ` of all words, sentences and
paragraphs to their values under `φ`. -/
structure CarriesComposites (Z : SymmetricMonoidalHomomorphism M N) (κ : P.Model M)
    (φ : P.Model N) : Prop where
  /-- The homomorphism is strict. -/
  strict : Z.IsStrict
  /-- The values of the binary words agree. -/
  word (a : FreeMonoidalCategory P.gen₀) : Z.obj (κ.word a) = φ.word a
  /-- The values of the binary sentences agree. -/
  sentence {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b) :
    Z.map (κ.sentence f) ≍ φ.sentence f
  /-- The values of the paragraphs agree. -/
  paragraph {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ f g) : Z.map₂ (κ.paragraph p) ≍ φ.paragraph p

/-- A homomorphism which agrees on all composites carries the one model to the other. -/
theorem CarriesComposites.toCarriesTo {Z : SymmetricMonoidalHomomorphism M N} {κ : P.Model M}
    {φ : P.Model N} (h : CarriesComposites Z κ φ) : CarriesTo Z κ φ where
  strict := h.strict
  obj x := h.word (.of x)
  hom x := h.sentence (.word (.gen x))
  source {_ _ f _} _ := h.sentence f
  target {_ _ _ g} _ := h.sentence g
  hom₂ x := h.paragraph (.single (.word (.gen x)))

end BordismPresentation
