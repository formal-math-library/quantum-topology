import Canon.HigherCat.NUple
import Canon.HigherCat.CompleteSegalSpace

/-!
# n-uple and n-fold Segal spaces

An n-uple simplicial space is an n-uple Segal space when it satisfies the Segal condition in each
of its `n` directions, and an n-fold Segal space when moreover it is essentially constant in the
directions after a `0`: this is the globularity condition that makes it a model of an n-category
rather than of an n-uple category.

## Main definitions

* `HigherCat.IsNUpleSegal X`
* `HigherCat.IsEssentiallyConstant X`
* `HigherCat.IsNFoldSegal X`
* `HigherCat.IsCompleteNFoldSegal X`: completeness in every direction, the model of an
  `(∞, n)`-category.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- The Segal condition in each of the `n` directions: whenever all indices other than the
`i`-th are fixed, at any values `k`, the resulting simplicial space in the `i`-th index is a
Segal space.

See more: calaque-scheimbauer-infinity-n-cobordisms p.12
Convention: with at least one direction all levels are Kan complexes, by the Segal condition of the slices; with no direction the condition is empty. -/
def IsNUpleSegal (X : NUpleSimplicialSpace.{u} n) : Prop :=
  ∀ (i : Fin n) (k : Fin n → SimplexCategory), IsSegalSpace (X.slice i k)

/-- Essential constancy of an n-uple simplicial space: each degeneracy map from the level
`(0, …, 0)` to a level `k` is a weak homotopy equivalence. Equivalently, the constant diagram
on the level `(0, …, 0)` maps to `X` by a levelwise weak equivalence.

See more: calaque-scheimbauer-infinity-n-cobordisms p.12
Convention: stated for levels that are arbitrary simplicial sets; the source's spaces are Kan complexes. -/
def IsEssentiallyConstant (X : NUpleSimplicialSpace.{u} n) : Prop :=
  ∀ k : Fin n → SimplexCategory, IsWeakEquivalence (X.map (toZero k).op)

/-- The n-fold Segal condition: `X` satisfies the Segal condition in every direction and is
globular, meaning that once the `i`-th index is `0` the space no longer depends, up to weak
equivalence, on the later indices: for all values `k_1, …, k_{i-1}` of the earlier indices,
`X_{k_1, …, k_{i-1}, 0, •, …, •}` is essentially constant. This diagram in the later indices is
written here as an n-uple simplicial space that does not depend on its first `i` indices.

See more: calaque-scheimbauer-infinity-n-cobordisms p.12
Convention: with at least one direction all levels are Kan complexes, by the Segal condition of the slices; with no direction the condition is empty. -/
def IsNFoldSegal (X : NUpleSimplicialSpace.{u} n) : Prop :=
  IsNUpleSegal X ∧
    ∀ (i : Fin n) (k : Fin n → SimplexCategory),
      IsEssentiallyConstant ((freezeFunctor i k).op ⋙ X)

/-- The completeness condition in direction `i` for an n-uple simplicial space: for all values
of the indices before the `i`-th, and with every index after the `i`-th equal to `0`, the
simplicial space in the `i`-th index is a complete Segal space. -/
def SatisfiesCSS (X : NUpleSimplicialSpace.{u} n) (i : Fin n) : Prop :=
  ∀ k : Fin n → SimplexCategory, IsCompleteSegalSpace (X.slice i (zeroAfter i k))

/-- A complete n-fold Segal space, the model of an `(∞, n)`-category: an n-fold Segal space all
of whose levels are Kan complexes and that satisfies the completeness condition in each of its
`n` directions. Without any direction this is a single Kan complex.

See more: calaque-scheimbauer-infinity-n-cobordisms p.14
Convention: all levels are required to be Kan complexes, the source's standing meaning of a space; with at least one direction this already follows from the completeness conditions. -/
def IsCompleteNFoldSegal (X : NUpleSimplicialSpace.{u} n) : Prop :=
  IsNFoldSegal X ∧ (∀ k : Fin n → SimplexCategory, SSet.KanComplex (X.obj (op k))) ∧
    ∀ i : Fin n, SatisfiesCSS X i

end HigherCat
