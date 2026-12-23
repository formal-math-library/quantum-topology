import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric monoidal categories

A symmetric monoidal category is a braided monoidal category whose braiding is its own inverse:
`c_{V,W} ∘ c_{W,V} = id`.

## Main definition

* `CategoryTheory.SymmetricMonoidalCategory C`: the symmetric braidings of the monoidal
  category `C`.
-/

namespace CategoryTheory

universe v u

/-- A symmetric monoidal category: a monoidal category `C` together with a braiding, that is,
isomorphisms `c_{V,W} : V ⊗ W ≅ W ⊗ V` natural in `V` and `W` and subject to the two hexagon
identities, such that `c_{V,W} ∘ c_{W,V}` is the identity of `W ⊗ V` for all objects `V`, `W`.
The monoidal category is given by Mathlib's classes, and the symmetric braiding is a term of
Mathlib's class `SymmetricCategory C`, of which this is another name.

See more: andruskiewitsch-schneider-pointed-hopf p.5 -/
abbrev SymmetricMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Type (max u v) :=
  SymmetricCategory C

end CategoryTheory
