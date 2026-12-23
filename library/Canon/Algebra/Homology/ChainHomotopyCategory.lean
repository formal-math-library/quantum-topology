import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# The homotopy category of chain complexes

For a preadditive category `A`, the homotopy category of chain complexes in `A` has the chain
complexes in `A`, indexed by the integers, as objects and the chain homotopy classes of chain
maps as morphisms.  This is Mathlib's `HomotopyCategory A (ComplexShape.down ℤ)`; this file
records the name.

## Main definition

* `ChainHomotopyCategory A`: the homotopy category of `ℤ`-indexed chain complexes in `A`.
-/

universe v u

open CategoryTheory

/-- The homotopy category `K(C(A))` of chain complexes in a preadditive category `A`.

Its objects are the chain complexes in `A` indexed by the integers: families of objects `X i`
with differentials from `X i` to `X (i - 1)` whose successive composites vanish.  Its morphisms
from `X` to `Y` are the chain maps from `X` to `Y` modulo chain homotopy, where chain maps `f`
and `g` are chain homotopic when there are morphisms `s i` from `X i` to `Y (i + 1)` such that
`f i - g i` is the sum of `s i` followed by the differential of `Y` and the differential of `X`
followed by `s (i - 1)`.  Identities and composition are those of chain maps.

It is Mathlib's `HomotopyCategory A (ComplexShape.down ℤ)` under another name; the functor
`HomotopyCategory.quotient A (ComplexShape.down ℤ)` sends a chain complex to itself and a chain
map to its class.  Only the addition of morphisms of `A` is used, so `A` may be any preadditive
category; additive categories are the special case with finite biproducts.

See more: schwede-symmetric-spectra p.412
See more: bbd-faisceaux-pervers p.20 -/
abbrev ChainHomotopyCategory (A : Type u) [Category.{v} A] [Preadditive A] : Type max u v :=
  HomotopyCategory A (ComplexShape.down ℤ)
