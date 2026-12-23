import Canon.Bordism.Higher.Stable
import Canon.HigherCat.DwyerKan

/-!
# The `(∞, n)`-category of bordisms

The `n`-fold simplicial space `PBord n n` of `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^n`
presents an `(∞, n)`-category, but it need not be complete. The `(∞, n)`-category of bordisms of
Calaque and Scheimbauer is its `n`-fold completion, a complete `n`-fold Segal space.

Only an `n`-fold Segal space is completed, and its levels are Kan complexes. The levels of the
space of bordisms are simplicial sets of smooth families, and with two intervals in some
direction they are not Kan complexes. So the space of bordisms is replaced first, by a space
that receives it by a weak homotopy equivalence at every level, and that space is completed.

A completion is fixed only up to equivalence, and so is the replacement, so the bordism category
is a structure here: a complete `n`-fold Segal space given with a map from the space of
bordisms that is such a replacement followed by a completion map.

## Main definitions

* `HigherBord.Bord n`: the `(∞, n)`-category of bordisms, as a completion of the `n`-fold
  simplicial space of `n`-dimensional bordisms with its levels replaced up to weak homotopy
  equivalence.
-/

open CategoryTheory HigherCat

namespace HigherBord

/-- The `(∞, n)`-category of bordisms `Bord_n`: the `n`-fold completion of the `n`-fold
simplicial space `PBord_n` of `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^n`. It consists of an
`n`-uple simplicial space `obj` and of a map `incl` to it from the space of bordisms. The map
`incl` is the composite of two maps, through some `n`-uple simplicial space `P`. The first, from
the space of bordisms to `P`, is a weak homotopy equivalence at every level. The second, from
`P` to `obj`, exhibits `obj` as a completion of `P`: the space `P` is an `n`-fold Segal space,
`obj` is a complete `n`-fold Segal space, and the map between them is a Dwyer–Kan equivalence.
So `obj` is an `(∞, n)`-category, in the sense of a complete `n`-fold Segal space, with the same
objects and morphisms up to equivalence as the space of bordisms.

See more: calaque-scheimbauer-infinity-n-cobordisms p.45
See more: calaque-scheimbauer-infinity-n-cobordisms p.45
Convention: the source's completion is fixed only up to equivalence and the levels of the space of bordisms are not Kan complexes, so a term is any completion of any levelwise weakly equivalent replacement of the space of bordisms, given with the composite map; one exists by the source's theorems. -/
structure Bord (n : ℕ) where
  /-- The complete `n`-fold Segal space, the bordism category itself. -/
  obj : NUpleSimplicialSpace.{0} n
  /-- The map from the space of bordisms. -/
  incl : PBord n n ⟶ obj
  /-- The map is a weak homotopy equivalence at every level followed by a completion map. -/
  isCompletion : ∃ (P : NUpleSimplicialSpace.{0} n) (j : PBord n n ⟶ P) (c : P ⟶ obj),
    j ≫ c = incl ∧ (∀ K, IsWeakEquivalence (j.app K)) ∧ IsCompletion c

end HigherBord
