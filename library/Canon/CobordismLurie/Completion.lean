import Canon.HigherCat.DwyerKan
import Canon.HigherCat.Gamma

/-!
# Completion of a `Γ`-object value by value

The bordism categories are obtained from the bordism `Γ`-objects in two steps: the levels are
replaced up to weak homotopy equivalence, which makes each value an n-fold Segal space, and each
value is then completed. This file records when a given map out of a `Γ`-object is the result of
these two steps.

## Main definitions

* `CobordismLurie.IsCompletionOfGamma k`: the map `k` is a levelwise weak equivalence followed by
  a completion of each value.
-/

open CategoryTheory HigherCat

universe u

namespace CobordismLurie

/-- The map `k : A ⟶ B` of `Γ`-objects exhibits `B` as a completion of `A`: it factors as a map
`j : A ⟶ P` that is a weak homotopy equivalence at every level of every value, followed by a map
`i : P ⟶ B` that exhibits each `B⟨m⟩` as a completion of `P⟨m⟩`. For the uncompleted bordisms
this says that `B`, with the map `k`, is the bordism `(∞, n)`-category.

See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: a completion is fixed only up to equivalence, and only n-fold Segal spaces, whose levels are Kan for n ≥ 1, are completed; so the levelwise weakly equivalent replacement P and the completion maps are any such, and A is any Γ-object. -/
def IsCompletionOfGamma {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (k : A ⟶ B) :
    Prop :=
  ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (j : A ⟶ P) (i : P ⟶ B),
    j ≫ i = k ∧ (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m)

end CobordismLurie
