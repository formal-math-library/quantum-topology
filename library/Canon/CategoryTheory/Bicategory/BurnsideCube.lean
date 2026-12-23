import Canon.Burnside.Bicategory
import Canon.Burnside.Cube
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Strictly unitary lax functors from the cube to the Burnside 2-category

The diagrams behind the Khovanov homotopy type: the cube category, with identity 2-morphisms
only, mapped laxly and strictly unitarily to finite sets, finite correspondences and bijections.

## Main definitions

* `BurnsideCube.CubeFunctor n`: such a functor on the cube of dimension `n`.
* `BurnsideCube.CubeFunctor.atVertex`, `BurnsideCube.CubeFunctor.corr`: its finite set at a vertex
  and its correspondence over a morphism of the cube category.
-/

open CategoryTheory

universe u

namespace BurnsideCube

/-- A cube functor of dimension `n`: a strictly unitary lax functor to the Burnside 2-category
from the cube category, the latter regarded as a bicategory without non-identity 2-morphisms.

See more: standard textbooks
See more: lawson-lipshitz-sarkar-burnside p.27
Convention: `n = 0` is allowed; the structure 2-morphisms go from `F f ≫ F g` to `F (f ≫ g)` in diagrammatic order, which is the source's `F g ∘ F f` to `F (g ∘ f)`. -/
abbrev CubeFunctor (n : ℕ) : Type (u + 1) :=
  StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}

namespace CubeFunctor

variable {n : ℕ}

/-- The finite set of a cube functor at a vertex. -/
def atVertex (F : CubeFunctor.{u} n) (v : Burnside.Cube n) : Burnside.FiniteSet.{u} :=
  F.obj ⟨v⟩

/-- The correspondence of a cube functor over a morphism of the cube category. -/
def corr (F : CubeFunctor.{u} n) {v w : Burnside.Cube n} (h : v ⟶ w) :
    F.atVertex v ⟶ F.atVertex w :=
  F.map h.toLoc

end CubeFunctor

end BurnsideCube
