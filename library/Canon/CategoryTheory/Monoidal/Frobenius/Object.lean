import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.CategoryTheory.Monoidal.Graphical.Soundness

namespace CategoryTheory

open MonoidalCategory MonoidalSignature MonObj ComonObj

open scoped CategoryTheory.Obj

universe v u

/-- Müger's four symbols for the structure maps of a Frobenius algebra `(Q, v, v′, w, w′)`: the
multiplication-shaped trivalent vertex `w′` (`mul`), the unit `v` (`one`), the
comultiplication-shaped trivalent vertex `w` (`comul`) and the counit `v′` (`counit`).
See more: Müger, From subfactors to categories and topology I, Remark 3.2, item 1.
Catalogue: qt-not-diagrammatic-symbols-for-the-frobenius-algebra-structure-map. -/
inductive FrobeniusSymbol : Type
  | mul | one | comul | counit
  deriving DecidableEq

/-- The monoidal signature of Müger's Frobenius symbols: one object variable (the strand `Q`),
the four symbols as morphism variables, `w′ : Q ⊗ Q → Q`, `v : I → Q`, `w : Q → Q ⊗ Q` and
`v′ : Q → I`. Its layered diagrams are the string diagrams drawn with these symbols.
See more: Müger, From subfactors to categories and topology I, Remark 3.2, item 1.
Catalogue: qt-not-diagrammatic-symbols-for-the-frobenius-algebra-structure-map. -/
def frobeniusSignature : MonoidalSignature.{0} where
  Obj := Unit
  Hom := FrobeniusSymbol
  dom
    | .mul => (FreeMonoidalCategory.of ()).tensor (.of ())
    | .one => FreeMonoidalCategory.unit
    | .comul => .of ()
    | .counit => .of ()
  cod
    | .mul => .of ()
    | .one => .of ()
    | .comul => (FreeMonoidalCategory.of ()).tensor (.of ())
    | .counit => FreeMonoidalCategory.unit

namespace FrobeniusSymbol

/-- The strand `Q`, the one object variable of `frobeniusSignature`.
See more: Müger, From subfactors to categories and topology I, Remark 3.2, item 1.
Catalogue: qt-not-diagrammatic-symbols-for-the-frobenius-algebra-structure-map. -/
abbrev strand : FreeMonoidalCategory frobeniusSignature.Obj := .of ()

/-- A symbol as a one-box morphism term over `frobeniusSignature`.
See more: Müger, From subfactors to categories and topology I, Remark 3.2, item 1.
Catalogue: qt-not-diagrammatic-symbols-for-the-frobenius-algebra-structure-map. -/
abbrev box (g : FrobeniusSymbol) :
    frobeniusSignature.Term (frobeniusSignature.dom g) (frobeniusSignature.cod g) :=
  Term.gen (S := frobeniusSignature) g

/-- The drawn symbol: the one-layer diagram of the box.
See more: Müger, From subfactors to categories and topology I, Remark 3.2, item 1.
Catalogue: qt-not-diagrammatic-symbols-for-the-frobenius-algebra-structure-map. -/
def diagram (g : FrobeniusSymbol) :
    frobeniusSignature.Diagram (frobeniusSignature.dom g) (frobeniusSignature.cod g) :=
  (box g).draw

end FrobeniusSymbol

/-- The interpretation of Müger's symbols by a Frobenius object `X`: the strand is `X` and
`w′, v, w, v′` are `μ, η, Δ, ε`.
See more: Müger, From subfactors to categories and topology I, Remark 3.2, item 1.
Catalogue: qt-not-diagrammatic-symbols-for-the-frobenius-algebra-structure-map. -/
def FrobeniusObj.interpretation {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C)
    [FrobeniusObj X] : frobeniusSignature.Interpretation C where
  obj _ := X
  hom
    | .mul => μ[X]
    | .one => η[X]
    | .comul => Δ[X]
    | .counit => ε[X]

/-- Labels of Müger's axioms (3.1)–(3.5): associativity, the two unit laws, coassociativity,
the two counit laws and the two Frobenius conditions.
See more: Müger, From subfactors to categories and topology I, Remark 3.2, item 1.
Catalogue: qt-not-diagrammatic-symbols-for-the-frobenius-algebra-structure-map. -/
inductive FrobeniusAxiom : Type
  | mulAssoc | oneMul | mulOne | comulAssoc | counitComul | comulCounit | mulComul | mulComul'
  deriving DecidableEq

open FrobeniusSymbol in
/-- Müger's axioms (3.1)–(3.5) as well-formed equations between terms over the symbols, the
diagrammatic identities of his Figures 1 and 2 (the associator and unitors are bare wires when
drawn). The Frobenius conditions are `w′ ≫ w = (w ⊗ Q) ≫ α ≫ (Q ⊗ w′)` and
`w′ ≫ w = (Q ⊗ w) ≫ α⁻¹ ≫ (w′ ⊗ Q)`; no bialgebra condition occurs.
See more: Müger, From subfactors to categories and topology I, Remark 3.2, item 1.
Catalogue: qt-not-diagrammatic-symbols-for-the-frobenius-algebra-structure-map. -/
def frobeniusEquation : FrobeniusAxiom → frobeniusSignature.Equation
  | .mulAssoc => ⟨((box mul).tensor (.id strand)).comp (box mul),
      ((Term.α_hom strand strand strand).comp ((Term.id strand).tensor (box mul))).comp (box mul)⟩
  | .oneMul => ⟨((box one).tensor (.id strand)).comp (box mul), Term.l_hom strand⟩
  | .mulOne => ⟨((Term.id strand).tensor (box one)).comp (box mul), Term.ρ_hom strand⟩
  | .comulAssoc => ⟨(box comul).comp ((Term.id strand).tensor (box comul)),
      ((box comul).comp ((box comul).tensor (.id strand))).comp (Term.α_hom strand strand strand)⟩
  | .counitComul => ⟨(box comul).comp ((box counit).tensor (.id strand)), Term.l_inv strand⟩
  | .comulCounit => ⟨(box comul).comp ((Term.id strand).tensor (box counit)), Term.ρ_inv strand⟩
  | .mulComul => ⟨(box mul).comp (box comul),
      (((box comul).tensor (.id strand)).comp (Term.α_hom strand strand strand)).comp
        ((Term.id strand).tensor (box mul))⟩
  | .mulComul' => ⟨(box mul).comp (box comul),
      (((Term.id strand).tensor (box comul)).comp (Term.α_inv strand strand strand)).comp
        ((box mul).tensor (.id strand))⟩

/-- An isomorphism of Frobenius algebras `M → N`: an isomorphism `s` in `C` that preserves all
four structure maps, `η ≫ s = η`, `s ≫ ε = ε`, `s ≫ Δ = Δ ≫ (s ⊗ s)` and `μ ≫ s = (s ⊗ s) ≫ μ`
(Müger's `s ∘ v = ṽ`, `v′ = ṽ′ ∘ s`, `(s ⊗ s) ∘ w = w̃ ∘ s`, `s ∘ w′ = w̃′ ∘ (s ⊗ s)`), i.e. whose
forward map is a Frobenius homomorphism. It is stated in a general monoidal category `C`,
whereas the source works in strict tensor categories.
The source (Definition 3.3, p. 14) defines a relation, namely that two Frobenius algebras are
isomorphic when such an isomorphism `s` satisfying the four equations above exists. This
declaration is instead the structure of one such isomorphism; the relation ⸤are isomorphic⸥ is
`Nonempty (FrobeniusIso M N)`, which has no declaration of its own.
See more: Müger, From subfactors to categories and topology I, Definition 3.3.
Catalogue: qt-def-isomorphism-of-frobenius-algebras-in-a-tensor-category. -/
structure FrobeniusIso {C : Type u} [Category.{v} C] [MonoidalCategory C] (M N : C)
    [FrobeniusObj M] [FrobeniusObj N] extends M ≅ N where
  /-- The forward map preserves `η`, `μ`, `Δ` and `ε`. -/
  [isFrobeniusHom : IsFrobeniusHom hom]

attribute [instance] FrobeniusIso.isFrobeniusHom

end CategoryTheory
