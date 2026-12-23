import Canon.HigherCat.DwyerKan

/-!
# Univalent completion

A flagged `(∞, n)`-category has a univalent completion: the value on it of the left adjoint of
the inclusion of the `(∞, n)`-categories, the univalent ones, among the flagged ones. It comes
with the unit of the adjunction, a map from the flagged `(∞, n)`-category to its completion.

In the model of n-fold Segal spaces a flagged `(∞, n)`-category is an n-fold Segal space, a
univalent one is a complete n-fold Segal space, and the unit of the adjunction is a completion
map: a Dwyer–Kan equivalence into a complete n-fold Segal space.

## Main definitions

* `HigherCat.IsUnivalentCompletion η`: the map `η : C ⟶ Ĉ` exhibits `Ĉ` as the univalent
  completion of `C`.
-/

universe u

open CategoryTheory

namespace HigherCat

/-- The map `η : C ⟶ Ĉ` of n-uple simplicial spaces exhibits `Ĉ` as the univalent completion
of the flagged `(∞, n)`-category `C`: the space `C` is an n-fold Segal space, `Ĉ` is a complete
n-fold Segal space, which is an `(∞, n)`-category, and `η` is a Dwyer–Kan equivalence. So `η`
is a completion map. The univalent completion of `C` is the value at `C` of the left adjoint of
the inclusion of the `(∞, n)`-categories among the flagged `(∞, n)`-categories, and `η` is the
unit of the adjunction at `C`: among the maps from `C` to complete n-fold Segal spaces the unit
is the one that is a Dwyer–Kan equivalence. An `(∞, n)`-category is its own univalent
completion, and the univalent completion of the nerve of a category is its classification
diagram.

See more: ayala-francis-cobordism-hypothesis p.23
See more: ayala-francis-cobordism-hypothesis p.23
Convention: flagged (∞,n)-categories are taken as n-fold Segal spaces and the univalent ones as the complete ones, in place of Segal sheaves on Θ_n; the value Ĉ of the left adjoint at C is given with the unit C → Ĉ, in its standard form as a completion map, a Dwyer–Kan equivalence into a complete n-fold Segal space; the notion is a property of the map, and that every C has a completion is not part of it. -/
def IsUnivalentCompletion {n : ℕ} {C Ĉ : NUpleSimplicialSpace.{u} n} (η : C ⟶ Ĉ) : Prop :=
  IsCompletion η

end HigherCat
