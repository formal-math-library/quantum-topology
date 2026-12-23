/-
The criterion for the comparison homomorphism of a presentation to be a biequivalence.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval

/-!
# The biequivalence criterion for the comparison homomorphism of a presentation

A model `φ` of a presentation `(G, R)` in a symmetric monoidal bicategory `M` gives every binary
word an object of `M`, every binary sentence a 1-morphism and every paragraph a 2-morphism:
these are the values of the strict homomorphism `F(G, R) → M` that `φ` determines.

* `SymmetricMonoidalPresentation.Model.IsBiequivalence φ`: the three conditions under which this
  homomorphism is an equivalence of symmetric monoidal bicategories.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace SymmetricMonoidalPresentation

/-- The *biequivalence criterion* for the comparison homomorphism `φ : F(G, R) → M` of a
presentation `(G, R)`, given by a model `φ` of `(G, R)` in the symmetric monoidal bicategory `M`:

1. essential surjectivity on objects: every object of `M` is equivalent to the value of a binary
   word in the generating objects;
2. essential fullness on 1-morphisms: every 1-morphism of `M` between the values of two binary
   words is isomorphic, by an invertible 2-morphism, to the value of a binary sentence in the
   generating 1-morphisms between these words;
3. local bijectivity on 2-morphisms: every 2-morphism of `M` between the values of two parallel
   binary sentences is the value of a paragraph in the generating 2-morphisms between these
   sentences, and two such paragraphs have the same value exactly when they have the same class
   in `F(G, R)`, that is, when the closure of `R` relates them.

See more: pstragowski-dualizable-objects-bicategories p.50
See more: pstragowski-dualizable-objects-bicategories p.50
Convention: a strict homomorphism out of F(G, R) is given by its values on the generators, a model; paragraphs are related by the closure of R when they have the same value in every model of (G, R) in a symmetric monoidal bicategory with cells in the universe of G. -/
def Model.IsBiequivalence {P : SymmetricMonoidalPresentation.{u}} {M : SymMonBicat.{w, v, u₁}}
    (φ : P.Model M) : Prop :=
  (∀ c : M.carrier, ∃ a : FreeMonoidalCategory P.gen₀,
    Nonempty (Bicategory.Equivalence (φ.word a) c)) ∧
  (∀ (a b : FreeMonoidalCategory P.gen₀) (h : φ.word a ⟶ φ.word b),
    ∃ f : BinarySentence P.gen₁ a b, Nonempty (φ.sentence f ≅ h)) ∧
  (∀ {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b),
    Function.Surjective fun p : Paragraph P.gen₂ f g => φ.paragraph p) ∧
  ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p q : Paragraph P.gen₂ f g),
    φ.paragraph p = φ.paragraph q ↔
      ∀ (N : SymMonBicat.{u, u, u}) (ψ : P.Model N), ψ.paragraph p = ψ.paragraph q

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
