/-
Skew-commutative cubes over a preadditive category.
-/
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.Finset.Insert

/-!
# Skew-commutative cubes

The chain complex of a cube is the sum of its objects with the sum of its structure maps as
differential; this squares to zero when the square faces of the cube anticommute.

## Main definitions

* `KhovanovB.SkewCube I B`: a skew-commutative `I`-cube over the preadditive category `B`.
-/

namespace KhovanovB

universe u v w

open CategoryTheory

/-- A skew-commutative `I`-cube `V` over the preadditive category `B`, also called a skew
`I`-cube or a skew cube.  It has an object `V(L)` of `B` for every subset `L` of `I`, and a
structure map `ξ_a(L) : V(L) ⟶ V(La)` for every subset `L` and every element `a` of `I` outside
`L`, where `La` is `L` with `a` added.  For every subset `L` and every two distinct elements `a`,
`b` outside `L`, the two composites from `V(L)` to `V(Lab)`, through `V(La)` and through `V(Lb)`,
add up to zero: every square face of the cube anticommutes.

See more: khovanov-functor-valued-tangles p.31
See more: khovanov-functor-valued-tangles p.32
See more: khovanov-functor-valued-tangles p.31
Convention: the category is only asked to be preadditive, which is what the sum of two composites needs of an additive category; the subsets are the finite subsets of the type `I`, which are all its subsets when `I` is finite; `La` is `insert a L`; the composite through `V(Lb)` ends in `V` of `insert a (insert b L)`, and is carried to `V` of `insert b (insert a L)` through the equality of the two sets. -/
structure SkewCube (I : Type u) [DecidableEq I] (B : Type v) [Category.{w} B]
    [Preadditive B] where
  /-- The object `V(L)` at the subset `L`. -/
  obj : Finset I → B
  /-- The structure map `ξ_a(L) : V(L) ⟶ V(La)` for an element `a` outside `L`. -/
  map : ∀ (L : Finset I) (a : I), a ∉ L → (obj L ⟶ obj (insert a L))
  /-- Every square face anticommutes. -/
  anticomm : ∀ (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L) (hab : b ∉ insert a L)
    (hba : a ∉ insert b L), map L a ha ≫ map (insert a L) b hab +
      map L b hb ≫ map (insert b L) a hba ≫ eqToHom (congrArg obj (Finset.insert_comm a b L)) = 0

end KhovanovB
