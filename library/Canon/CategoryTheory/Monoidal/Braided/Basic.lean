/-
Braided monoidal categories.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided monoidal categories

A braided monoidal category is a monoidal category with a braiding: isomorphisms
`c_{V,W} : V ⊗ W ≅ W ⊗ V`, natural in `V` and `W`, that satisfy the two hexagon identities.

## Main definition

* `CategoryTheory.BraidedMonoidalCategory C`: the braidings of the monoidal category `C`.
-/

namespace CategoryTheory

universe v u

/-- A braided monoidal category (braided tensor category): a monoidal category `C` together with
a braiding, that is, isomorphisms `c_{V,W} : V ⊗ W ≅ W ⊗ V` for all objects `V`, `W`, natural in
both, and subject to the two hexagon identities that express `c_{U,V ⊗ W}` and `c_{U ⊗ V,W}`
through `c_{U,V}`, `c_{U,W}`, `c_{V,W}` and the associativity constraint.  The monoidal category
is given by Mathlib's classes, and the braiding is a term of Mathlib's class `BraidedCategory C`,
of which this is another name.

See more: andruskiewitsch-schneider-pointed-hopf p.5
See more: lurie-ha p.770 -/
abbrev BraidedMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Type (max u v) :=
  BraidedCategory C

end CategoryTheory
