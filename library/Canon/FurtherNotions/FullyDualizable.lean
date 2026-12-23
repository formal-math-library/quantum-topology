import Canon.HigherCat.ModelObject

/-!
# The universal part with duals of a symmetric monoidal (∞,n)-category

Let `D` be a symmetric monoidal (∞,n)-category that is formed in a model of (∞,n)-categories. One of
the symmetric monoidal functors to `D` from categories with duals is universal among them. The
objects of `D` in its essential image are called fully dualizable.

## Main definitions

* `ComparisonTheorems.FullyDualizable.UniversalPart L hL D`: a universal part with duals of `D`.
* `ComparisonTheorems.FullyDualizable.IsFullyDualizable L hL D v`: the object `v` of `D` lies in the
  essential image of the functor to `D` from a universal part with duals.
-/

universe u

open CategoryTheory Simplicial
open HigherCat HigherCat.InftyNCat HigherCat.SymmMonoidalObject

namespace ComparisonTheorems.FullyDualizable

variable {n : ℕ} {C : SSet.{u + 1}}

/-- A *universal part with duals* of a symmetric monoidal (∞,n)-category `D`: a symmetric monoidal
(∞,n)-category `part` with duals and a symmetric monoidal functor `i` from it to `D` such that every
symmetric monoidal functor `F` to `D` from a symmetric monoidal (∞,n)-category `A` with duals is
isomorphic to `i ∘ f` for a symmetric monoidal functor `f` from `A` to `part`, and `f` is unique up
to isomorphism.

The category `D` is a special `Γ`-object in a model `C` of (∞,n)-categories, and a functor to it
from `A` is a morphism from the image of `A` to `D` in the ∞-category of diagrams in `C` indexed by
the nerve of `Γ`. A 2-simplex of that ∞-category with edges `f`, `i` and `F` says that `F` is
isomorphic to `i ∘ f`.

See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: D is formed in a model C that is, up to equivalence, the localisation of complete n-fold Segal spaces at levelwise weak equivalences; the categories with duals are symmetric monoidal complete n-fold Segal spaces of one universe. -/
structure UniversalPart (L : nerve (InftyNCat.{u} n) ⟶ C) (hL : IsModel L)
    (D : SymmMonoidalObject C) where
  /-- The symmetric monoidal (∞,n)-category with duals. -/
  part : SegalGamma ⥤ InftyNCat.{u} n
  isSymmetricMonoidal : IsSymmetricMonoidalComplete (part ⋙ ObjectProperty.ι _)
  hasDuals : HasDuals (part ⋙ ObjectProperty.ι _)
  /-- The symmetric monoidal functor `i` to `D`. -/
  functor : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
    (SSet.diagramVertex (imageDiagram L part)) (SSet.diagramVertex D.diagram)
  /-- Functors to `D` from categories with duals factor through `i`. -/
  exists_factor : ∀ A : SegalGamma ⥤ InftyNCat.{u} n,
    IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _) → HasDuals (A ⋙ ObjectProperty.ι _) →
      ∀ F : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
        (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex D.diagram),
        ∃ f, Nonempty (SSet.Edge.CompStruct f functor F)
  /-- The factorisation is unique up to isomorphism. -/
  factor_unique : ∀ A : SegalGamma ⥤ InftyNCat.{u} n,
    IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _) → HasDuals (A ⋙ ObjectProperty.ι _) →
      ∀ (F : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
        (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex D.diagram)) (f f'),
        Nonempty (SSet.Edge.CompStruct f functor F) →
          Nonempty (SSet.Edge.CompStruct f' functor F) →
            Nonempty (SSet.Edge.CompStruct f (SSet.Edge.id _) f')

/-- An object `v` of a symmetric monoidal (∞,n)-category `D` is *fully dualizable* when it lies in
the essential image of the functor `i` to `D` from a universal part `P` of `D` with duals: it is
isomorphic to `i(x)` for some object `x` of `P`.

An object of `D` is an arrow from the image of the point to `D⟨1⟩`. So the condition is that some
2-simplex exhibits `v` as the composite of the image of the arrow that picks `x` with the component
of `i` at `⟨1⟩`.

See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: the source determines the part with duals up to equivalence; v is asked to lie in the essential image of some such part, and then it lies in that of every one. -/
def IsFullyDualizable (L : nerve (InftyNCat.{u} n) ⟶ C) (hL : IsModel L) (D : SymmMonoidalObject C)
    (v : (objectSpace L D) _⦋0⦌) : Prop :=
  ∃ (P : UniversalPart L hL D) (x : (P.part.obj (1 : ℕ)).obj.Obj) (σ : C _⦋2⦌),
    C.δ 2 σ = ((nerve.edgeMk (pick x)).map L).edge ∧
      C.δ 0 σ = (P.functor.map (SSet.evalAt C (SegalGamma.vertex (1 : ℕ)))).edge ∧
      C.δ 1 σ = (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge

end ComparisonTheorems.FullyDualizable
