/-
Topological field theories with values in a symmetric tensor category.
-/
import Canon.Bordism.Monoidal

/-!
# Topological field theories with values in a symmetric tensor category

Atiyah's axioms for a topological quantum field theory ask for a vector space for every closed
manifold, a linear map for every bordism, and an identification of the space of a disjoint union
with the tensor product of the spaces of its pieces.  Nothing in them is special to vector
spaces: the target may be any symmetric tensor category, that is any symmetric monoidal
category.  The tensor product is needed to state the axiom on disjoint unions, and the symmetry
to compare the two orders in which a disjoint union can be written.

In the form of a functor, such a theory is a symmetric monoidal functor from the oriented
bordism category to the target.

## Main definitions

* `TQFTIn n D`: the topological field theories on closed oriented manifolds of dimension `n`
  with values in the symmetric monoidal category `D`.
-/

open CategoryTheory MonoidalCategory

universe v u

/-- A *topological field theory with values in a symmetric tensor category* `D`, that is in a
symmetric monoidal category `D`: a symmetric monoidal functor to `D` from the oriented bordism
category, whose objects are the closed oriented manifolds of dimension `n` and whose morphisms
are the classes of oriented bordisms between them, composed by gluing, with the disjoint union
as tensor product.  The functor assigns an object `H_Y` of `D` to a closed manifold `Y` and a
morphism `H_Y ⟶ H_{Y'}` to the class of a bordism from `Y` to `Y'`; a gluing of two bordisms
goes to the composite and a cylinder to an identity.  Its symmetric monoidal structure consists
of isomorphisms `𝟙 ≅ H_∅` and `H_{Y₁} ⊗ H_{Y₂} ≅ H_{Y₁ ⊔ Y₂}`, natural in the bordisms and
compatible with the associativity, unit and symmetry isomorphisms of the disjoint union and of
`D`.

See more: moore-segal-dbranes-ktheory-2d-tft p.15
See more: moore-segal-dbranes-ktheory-2d-tft p.15
Convention: `n` is the dimension of the closed manifolds, so bordisms have dimension `n + 1`; manifolds are smooth and oriented, and bordisms are taken up to diffeomorphism relative to the ends; the isomorphisms `𝟙 ≅ H_∅` and `H_{Y₁} ⊗ H_{Y₂} ≅ H_{Y₁ ⊔ Y₂}` are data of the theory. -/
structure TQFTIn (n : ℕ) (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] where
  /-- The functor `Y ↦ H_Y` from the oriented bordism category to the target. -/
  toFunctor : BordismB.ClosedOrientedManifold n ⥤ D
  /-- The symmetric monoidal structure of the functor: the isomorphisms `𝟙 ≅ H_∅` and
  `H_{Y₁} ⊗ H_{Y₂} ≅ H_{Y₁ ⊔ Y₂}`, with their coherence laws. -/
  [braided : toFunctor.Braided]

namespace TQFTIn

variable {n : ℕ} {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The functor of a theory is symmetric monoidal, through the structure the theory carries. -/
instance toFunctorBraided (Z : TQFTIn n D) : Z.toFunctor.Braided :=
  Z.braided

end TQFTIn
