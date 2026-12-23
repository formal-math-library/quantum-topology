import Canon.Bordism.Higher.Gamma
import Canon.HigherCat.DwyerKan

/-!
# The bordism `(∞, d)`-categories

The spaces of embedded bordisms form a `d`-uple simplicial space that need not be complete; the
bordism `(∞, d)`-category of `n`-dimensional bordisms is its completion. Its symmetric monoidal
structure, given by disjoint union, is carried by a `Γ`-object: the spaces of tuples of disjoint
bordisms form a `Γ`-object, which is completed value by value.

Only a fold Segal space is completed, and the levels of a fold Segal space are Kan complexes.
The levels of the spaces of bordisms are simplicial sets of smooth families, and with two
intervals in some direction they are not Kan complexes. So they are replaced first: the
`Γ`-object of bordisms maps to another `Γ`-object by a weak homotopy equivalence at every level,
and it is this second `Γ`-object that is completed value by value.

A completion is fixed only up to equivalence, and so is the replacement, so the bordism category
is not one object here but a structure: a `Γ`-object under the `Γ`-object of bordisms whose
structure map is such a replacement followed by completion maps. That this `Γ`-object is
symmetric monoidal is not part of the structure; it is a theorem about each of its terms.

## Main definitions

* `HigherBord.BordGamma n d`: the bordism `(∞, d)`-category of `n`-dimensional bordisms with
  the `Γ`-object that carries its symmetric monoidal structure, as a value-by-value completion
  of the `Γ`-object of bordisms with its levels replaced up to weak homotopy equivalence.
-/

open CategoryTheory HigherCat

namespace HigherBord

/-- The bordism `(∞, d)`-category of `n`-dimensional bordisms with the `Γ`-object that carries
its symmetric monoidal structure; for `d = n`, the `(∞, n)`-category of bordisms. It consists of
a `Γ`-object `obj` in `d`-uple simplicial spaces and of a map `incl` to it from the `Γ`-object
of tuples of disjoint `n`-dimensional bordisms cut along `d` directions. The map `incl` is the
composite of two maps of `Γ`-objects, through some `Γ`-object `P`. The first, from the bordisms
to `P`, is a weak homotopy equivalence at every level of every `⟨m⟩`. The second, from `P` to
`obj`, exhibits at every `⟨m⟩` the value of `obj` as a completion of the value of `P`: the
value of `P` is a `d`-fold Segal space, the value of `obj` is a complete `d`-fold Segal space,
and the map between them is a Dwyer–Kan equivalence. The value at `⟨1⟩` is the bordism category
itself. That `obj` is symmetric monoidal, its Segal maps being equivalences, is not a field: it
is the source's Proposition 7.2, a theorem about every term. A term is a choice of such a
replacement and of such completions. For `d = 0` one exists by replacing the levels by Kan
complexes; for `1 ≤ d ≤ n` that one exists is a theorem, not part of the definition: it needs
that the spaces of tuples of bordisms, with their levels replaced, are `d`-fold Segal spaces
(Propositions 5.19, 6.2 and 7.2 of the source) and that every `d`-fold Segal space has a functorial
completion.

See more: calaque-scheimbauer-infinity-n-cobordisms p.45
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
See more: calaque-scheimbauer-infinity-n-cobordisms p.51
Convention: d is arbitrary (the source has d ≤ n); the completion is fixed only up to equivalence and the spaces of bordisms are not levelwise Kan, so a term is any value-by-value completion of any levelwise weakly equivalent replacement of the Γ-object of bordisms, given with the composite map. -/
structure BordGamma (n d : ℕ) where
  /-- The `Γ`-object, whose value at `⟨1⟩` is the bordism category. -/
  obj : SegalGamma ⥤ NUpleSimplicialSpace.{0} d
  /-- The map from the `Γ`-object of bordisms. -/
  incl : PBordGamma n d ⟶ obj
  /-- The map is a weak homotopy equivalence at every level followed by a completion at every
  `⟨m⟩`. -/
  isCompletion : ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordGamma n d ⟶ P)
    (c : P ⟶ obj), j ≫ c = incl ∧ (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
      ∀ m, IsCompletion (c.app m)

end HigherBord
