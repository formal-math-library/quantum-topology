/-
Presentations of a given symmetric monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Biequivalence

/-!
# Presentations of a symmetric monoidal bicategory

* `SymMonBicat.Presentation M`: a presentation of the symmetric monoidal bicategory `M`, that
  is, a generating datum `(G, R)` with a strict homomorphism `F(G, R) → M` that is an
  equivalence of symmetric monoidal bicategories.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace SymMonBicat

/-- A *presentation* of a symmetric monoidal bicategory `M`: a generating datum `(G, R)`, made
of a symmetric monoidal 2-computad `G` (generating objects, generating 1-morphisms between
binary words and generating 2-morphisms between binary sentences) and of generating relations
`R` between parallel 2-morphisms of `F(G)`, together with a strict homomorphism
`φ : F(G, R) → M` out of the free symmetric monoidal bicategory on `(G, R)`, such that `φ` is an
equivalence of symmetric monoidal bicategories.

See more: pstragowski-dualizable-objects-bicategories p.50
See more: pstragowski-dualizable-objects-bicategories p.50
Convention: a strict homomorphism out of F(G, R) is given by its values on the generators, a model of (G, R) in M; being strict, it sends the formal inverse of each identity to the identity, as the evaluation of models does. It is an equivalence when essentially surjective on objects, essentially full on 1-cells and bijective on 2-cells. -/
structure Presentation (M : SymMonBicat.{w, v, u₁}) where
  /-- The generating datum `(G, R)`. -/
  datum : SymmetricMonoidalPresentation.{u}
  /-- The strict homomorphism `φ : F(G, R) → M`, given by its values on the generators. -/
  comparison : datum.Model M
  /-- The homomorphism `φ` is an equivalence of symmetric monoidal bicategories. -/
  isBiequivalence : comparison.IsBiequivalence

end SymMonBicat

end CategoryTheory.Bicategory
