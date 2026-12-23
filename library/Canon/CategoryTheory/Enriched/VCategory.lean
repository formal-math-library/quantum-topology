import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Categories enriched in a monoidal category

For a monoidal category `V`, a `V`-category has a collection of objects, an object of `V` for
every pair of objects in place of a set of morphisms, and composition and identities that are
morphisms of `V`, subject to associativity and the two unit laws.

## Main definition

* `CategoryTheory.VCategory V C`: the structures of a `V`-category on the type `C` of objects.
  This is `CategoryTheory.EnrichedCategory V C` of Mathlib under the name that the literature on
  bicategories uses.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- A *`V`-category*, or category enriched in the monoidal category `V`, with `C` as its type of
objects: an object `Hom x y` of `V` for all `x y : C`, a composition
`Hom x y ⊗ Hom y z ⟶ Hom x z` for all `x y z : C` and an identity `𝟙_ V ⟶ Hom x x` for every
`x : C`, all morphisms of `V`, such that composition is associative up to the associator of `V`
and the identities are left and right units up to the unitors of `V`.

Convention: composition takes the factor `Hom x y` first, and the laws are stated with the inverse associator and the inverse unitors moved to the other side, as in `EnrichedCategory`.

See more: lauda-categorification-quantum-sl2 p.24
See more: lauda-categorification-quantum-sl2 p.25
See more: schommer-pries-dualizability-low-dimensional p.5 -/
abbrev VCategory (V : Type v) [Category.{w} V] [MonoidalCategory V] (C : Type u) :
    Type (max u v w) :=
  EnrichedCategory V C

end CategoryTheory
