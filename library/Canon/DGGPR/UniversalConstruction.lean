import Canon.DGGPR.DecoratedCobordism
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Functors on cobordisms given by the universal construction

The universal construction makes the space of a decorated surface from the admissible fillings,
two combinations of which are equal when every admissible cofilling takes the same value on them.

## Main definitions

* `DGGPR.IsUniversalConstruction`: fillings span and cofillings separate.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k]

/-- The data `obj`, `map`, `ε` are those of a universal construction: for every decorated surface
`Σ` the images of `1` under the admissible cobordisms from the empty surface to `Σ` span the space
of `Σ`, and a vector of this space that every admissible cobordism from `Σ` to the empty surface
sends to `0` is `0`. For a functor this is to say that the space of `Σ` is the quotient of the
free space on those fillings by the right radical of the pairing with the cofillings.

See more: rggpr-3-dimensional-tqfts p.28
Convention: stated for any such data, without functoriality; `ε` identifies the space of the empty surface with the scalars, so the value of a filling glued to a cofilling is read through it. -/
def IsUniversalConstruction (obj : DecoratedSurface C → FGModuleCat.{w} k)
    (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
      M.IsAdmissible → (obj S ⟶ obj T))
    (ε : 𝟙_ (FGModuleCat.{w} k) ≅ obj DecoratedSurface.empty) : Prop :=
  ∀ S : DecoratedSurface C,
    Submodule.span k {x : obj S | ∃ (M : DecoratedCobordism DecoratedSurface.empty S)
      (h : M.IsAdmissible), x = (ε.hom ≫ map M h) (1 : k)} = ⊤ ∧
    ∀ x : obj S, (∀ (M : DecoratedCobordism S DecoratedSurface.empty) (h : M.IsAdmissible),
      map M h x = 0) → x = 0

end DGGPR
