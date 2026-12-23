import Canon.CategoryTheory.Monoidal.Module.Twisted
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Tensoring with a bimodule

Let `R` and `S` be algebras in a monoidal category `A` and `N` an `S`-`R`-bimodule. A functor
`G` from left `R`-modules to left `S`-modules that commutes with the right action of `A`, up to
invertible lineators, is the functor `X ↦ N ⊗_R X` when it comes with projections `N ⊗ X ⟶ G X` that are coequalizers of
the two actions of `R` and are compatible with the actions of `S`, with the module maps and
with the lineator of `G`.

## Main definitions

* `Bimod.TensorFunctorData N G`: projections exhibiting `G` as `N ⊗_R -`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
open scoped MonObj

namespace Bimod

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {R S : Mon A}

/-- The functor of tensor products over `R` with an `S`-`R`-bimodule `N`, given by its universal
property: data exhibiting a module functor `G` from left `R`-modules to left `S`-modules, linear up to
invertible lineators for the right actions of `A` by tensoring, as `X ↦ N ⊗_R X`. For each left module `X` there is a map
`π X : N ⊗ X ⟶ G X` that is a coequalizer of the action of `R` on `N` and its action on `X`, so
`G X` is the tensor product over `R`; `S` acts on it through `N`, it is natural in `X`, and the
lineator of `G` is the associator of `A`. Where tensoring preserves coequalizers, as in a
multifusion category, any two functors with such data are isomorphic by a unique isomorphism under
the projections.

See more: egno-tensor-categories p.162
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: EGNO Definition 7.8.21 at every left module, made the module functor of (7.33), mirrored (left modules, `A` acting from the right); given by universal property, as a tensor product is fixed only up to unique isomorphism; Proposition 7.11.1 itself is no part of the notion. -/
structure TensorFunctorData (N : Bimod S R) (G : Mod A R.X ⥤ Mod A S.X)
    [G.RightLinear A] where
  /-- The projection onto the tensor product over `R`. -/
  π (X : Mod A R.X) : N.X ⊗ X.X ⟶ (G.obj X).X
  /-- The projection identifies the two actions of `R`. -/
  balanced (X : Mod A R.X) :
    N.actRight ▷ X.X ≫ π X =
      ((α_ N.X R.X X.X).hom ≫ N.X ◁ (ModObj.smul (M := R.X) (X := X.X))) ≫ π X
  /-- The projection is a coequalizer of the two actions of `R`. -/
  isColimit (X : Mod A R.X) : IsColimit (Cofork.ofπ (π X) (balanced X))
  /-- The action of `S` on the tensor product is the one on `N`. -/
  π_smul (X : Mod A R.X) :
    S.X ◁ π X ≫ ModObj.smul (M := S.X) (X := (G.obj X).X) =
      (α_ S.X N.X X.X).inv ≫ N.actLeft ▷ X.X ≫ π X
  /-- A module map acts on the second factor. -/
  naturality {X Y : Mod A R.X} (f : X ⟶ Y) : N.X ◁ f.hom ≫ π Y = π X ≫ (G.map f).hom
  /-- The lineator is the associator of `A`. -/
  π_μᵣ (X : Mod A R.X) (a : A) :
    (α_ N.X X.X a).inv ≫ π X ▷ a ≫ (μᵣ G X a).hom = π (X ⊙ᵣ a)

end Bimod
