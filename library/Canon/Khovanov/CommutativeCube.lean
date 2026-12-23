/-
Commutative cubes over a category.
-/
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Data.Finset.Insert

/-!
# Commutative cubes

Khovanov builds the chain complex of a link diagram from a cube: an object at every subset of the
set of crossings, a morphism along every edge, and commuting square faces.

## Main definitions

* `KhovanovB.CommutativeCube I B`: a commutative `I`-cube over the category `B`.
-/

namespace KhovanovB

universe u v w

open CategoryTheory

/-- A commutative `I`-cube `V` over the category `B`.  It has an object `V(L)` of `B` for every
subset `L` of `I`, and a structure map `ξ_a(L) : V(L) ⟶ V(La)` for every subset `L` and every
element `a` of `I` outside `L`, where `La` is `L` with `a` added.  For every subset `L` and every
two distinct elements `a`, `b` outside `L`, the two composites from `V(L)` to `V(Lab)`, through
`V(La)` and through `V(Lb)`, are equal: every square face of the cube commutes.

See more: khovanov-functor-valued-tangles p.31
See more: schwede-global-homotopy-theory p.751
See more: khovanov-functor-valued-tangles p.31
Convention: the subsets are the finite subsets of the type `I`, which are all its subsets when `I` is finite; `La` is `insert a L`; the composite through `V(Lb)` ends in `V` of `insert a (insert b L)`, and is compared with the other through the equality of that set with `insert b (insert a L)`. -/
structure CommutativeCube (I : Type u) [DecidableEq I] (B : Type v) [Category.{w} B] where
  /-- The object `V(L)` at the subset `L`. -/
  obj : Finset I → B
  /-- The structure map `ξ_a(L) : V(L) ⟶ V(La)` for an element `a` outside `L`. -/
  map : ∀ (L : Finset I) (a : I), a ∉ L → (obj L ⟶ obj (insert a L))
  /-- Every square face commutes. -/
  comm : ∀ (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L) (hab : b ∉ insert a L)
    (hba : a ∉ insert b L), map L a ha ≫ map (insert a L) b hab =
      map L b hb ≫ map (insert b L) a hba ≫ eqToHom (congrArg obj (Finset.insert_comm a b L))

end KhovanovB
