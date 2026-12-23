/-
Equivalence of 2-morphisms inside a sub-4-category of the Morita theory of braided tensor
categories.
-/
import Canon.PrTensor.SubBrTens
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Equivalence of 2-morphisms of a sub-4-category

* `BraidedDualizability.IsEquivalentTwo S Z Z'`: the 2-morphisms `Z` and `Z'` of the
  sub-4-category `S` are equivalent in `S`, that is, they have the same class in its
  homotopy 2-categories.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k]

/-- The parallel 2-morphisms `Z` and `Z'` of the sub-4-category `S` are equivalent in `S`:
there are 3-morphisms of `S` from `Z` to `Z'` and back whose two composites are isomorphic
to identities by bimodule transformations, all of which are 4-morphisms of `S`. -/
def IsEquivalentTwo (S : SubBrTens k) {X Y : S.Obj} {C D : S.One X Y} (Z Z' : S.Two C D) :
    Prop :=
  ∃ e : Bicategory.Equivalence Z.1 Z'.1, S.three e.hom ∧ S.three e.inv

end BraidedDualizability
