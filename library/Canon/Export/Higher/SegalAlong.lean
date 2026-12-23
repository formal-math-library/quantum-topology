import Canon.Export.Higher.ReedyFibrant
import Canon.HigherCat.NUple
import Canon.HigherCat.SegalSpace

/-!
# The Segal condition along a set of directions

## Main definition

* `Export.IsSegalAlong s X`: the n-uple simplicial space `X` satisfies the Segal condition, in
  Rezk's sense, in each direction of the set `s`.
-/

universe u

open CategoryTheory

namespace Export

/-- An n-uple simplicial space *satisfies the Segal condition along a set `s` of directions* if,
for each `i` in `s` and all values of the other indices, the simplicial space in the `i`-th index
is Reedy fibrant and is a Segal space.  For all `n` directions together it is an n-uple Segal
space with Reedy fibrant slices; a singleton gives the condition in one direction.

See more: standard textbooks
See more: calaque-scheimbauer-infinity-n-cobordisms p.12
See more: rezk-model-homotopy-theory p.11
Convention: a Segal space is taken in Rezk's sense, with Reedy fibrancy of each slice as part of the condition, so that strict and homotopy fibre products agree; the directions asked for are a set, all of them in the source and possibly fewer here, and for the empty set nothing is asked. -/
def IsSegalAlong {n : ℕ} (s : Set (Fin n)) (X : HigherCat.NUpleSimplicialSpace.{u} n) : Prop :=
  ∀ i ∈ s, ∀ k : Fin n → SimplexCategory,
    IsReedyFibrant (X.slice i k) ∧ HigherCat.IsSegalSpace (X.slice i k)

end Export
