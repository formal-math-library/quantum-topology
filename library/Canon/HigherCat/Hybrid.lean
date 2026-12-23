import Canon.HigherCat.NFold

/-!
# Hybrid n-fold Segal spaces

Besides completeness there is a second way to make the invertible morphisms of an n-fold Segal
space visible: ask that the space of objects be a set. A hybrid n-fold Segal space mixes the
two, with sets of cells in the first directions and completeness in the remaining ones.

## Main definitions

* `HigherCat.SatisfiesSC X j`: the diagram of `X` behind a `0` at place `j` is, up to weak
  equivalence, a constant diagram at a discrete space.
* `HigherCat.IsHybrid m X`: `X` is an m-hybrid n-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- The discreteness condition at the place `j` of an n-uple simplicial space `X`: for every
choice `k` of the indices before `j`, the diagram `X_{k_0, …, k_{j-1}, 0, •, …, •}` in the
remaining indices is weakly equivalent, as an n-uple simplicial space, to a discrete space
viewed as a constant diagram. In detail, there are a type `S` and a natural map from this
diagram to the constant n-uple simplicial space at the constant simplicial set on `S` whose
component at every level is a weak homotopy equivalence; here the diagram is written as an
n-uple simplicial space that ignores its indices up to `j`. A natural isomorphism with such a
constant diagram is a special case.

See more: calaque-scheimbauer-infinity-n-cobordisms p.14
Convention: places are numbered from `0`, so `SatisfiesSC X j` is the source's condition number `j + 1`; spaces are taken up to weak homotopy equivalence, as in the source's essential constancy: discrete means weakly equivalent to a set, constant means levelwise weakly equivalent to a constant diagram. -/
def SatisfiesSC (X : NUpleSimplicialSpace.{u} n) (j : Fin n) : Prop :=
  ∀ k : Fin n → SimplexCategory, ∃ (S : Type u)
    (α : (freezeFunctor j k).op ⋙ X ⟶
      NUpleSimplicialSpace.const n ((SimplicialObject.const (Type u)).obj S)),
    ∀ x : (Fin n → SimplexCategory)ᵒᵖ, IsWeakEquivalence (α.app x)

/-- An m-hybrid n-fold Segal space: an n-fold Segal space with Kan levels that satisfies the
discreteness condition `SatisfiesSC` at the first `m` places and the completeness condition
`SatisfiesCSS` at all later places. For `m = 0` these are the complete n-fold Segal spaces, and
for `m ≥ n` every place is discrete, which is a Segal n-category.

See more: calaque-scheimbauer-infinity-n-cobordisms p.14
Convention: places are numbered from `0`, so the discrete places are those `< m` and the complete ones those `≥ m`; every level is required to be a Kan complex, the source's standing meaning of a space. -/
def IsHybrid (m : ℕ) (X : NUpleSimplicialSpace.{u} n) : Prop :=
  IsNFoldSegal X ∧ (∀ k : Fin n → SimplexCategory, SSet.KanComplex (X.obj (op k))) ∧
    (∀ i : Fin n, m ≤ (i : ℕ) → SatisfiesCSS X i) ∧
    ∀ j : Fin n, (j : ℕ) < m → SatisfiesSC X j

end HigherCat
