import Canon.HigherCat.ArrowSpace
import Canon.HigherCat.NFold
import Canon.HigherCat.Truncation

/-!
# Univalent ∞-categories

A higher category with morphisms in every dimension is determined by its truncations: a
compatible family of flagged `n`-categories, one for every `n`. The truncations are modelled
here by n-fold Segal spaces, without any completeness, so that the invertible cells may be more
than the identities. Univalence says that they are not, dimension by dimension.

## Main definitions

* `HigherCat.InftyCatTower`: an ∞-category, as a tower of n-fold Segal spaces in which each
  stage is the underlying n-category of the next one.
* `HigherCat.HasUnivalentCells X`: the invertible cells of every dimension of an n-uple
  simplicial space are, up to weak equivalence, the identities.
* `HigherCat.InftyCatTower.IsNUnivalent C n`, `HigherCat.InftyCatTower.IsUnivalent C`:
  univalence up to dimension `n`, and in every dimension.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- An ∞-category that need not be univalent: an object of the limit of the n-categories along
the functors that take underlying n-categories. Its stage `n` is an n-fold Segal space, which
models a flagged n-category, and the map `step n` identifies stage `n`, up to levelwise weak
equivalence, with the truncation of stage `n + 1`, the levels whose last index is `0`. No
stage is required to be complete.

See more: gepner-heine-street-roberts p.14
Convention: a flagged n-category, that is, an iterated enriched category without completeness, is modelled by an n-fold Segal space with Kan levels, and taking the underlying n-category by setting the last index to `0`, with no completion; an object of the limit is a family of stages with comparison maps that are levelwise weak equivalences. -/
structure InftyCatTower : Type (u + 1) where
  /-- The underlying n-category. -/
  stage (n : ℕ) : NUpleSimplicialSpace.{u} n
  /-- Each stage is an n-fold Segal space. -/
  isNFoldSegal (n : ℕ) : IsNFoldSegal (stage n)
  /-- The space of objects is a Kan complex. -/
  kanComplex_stage_zero : SSet.KanComplex ((stage 0).obj (op (zeroIndex 0)))
  /-- The comparison of a stage with the truncation of the next stage. -/
  step (n : ℕ) : stage n ⟶ (NUpleSimplicialSpace.truncation n 1).obj (stage (n + 1))
  /-- The comparison is an equivalence at every level. -/
  isWeakEquivalence_step (n : ℕ) (k : Fin n → SimplexCategory) :
    IsWeakEquivalence ((step n).app (op k))

/-- The n-uple simplicial space `X` is univalent in the dimensions `1, …, n`, by recursion on
`n`. With no direction this is no condition. With `n + 1` directions the simplicial space
`m ↦ X_{m, 0, …, 0}` is a complete Segal space, and for any two objects `x` and `y` the n-uple
simplicial space of arrows from `x` to `y` is univalent in the dimensions `1, …, n`. -/
def HasUnivalentCells : {n : ℕ} → NUpleSimplicialSpace.{u} n → Prop
  | 0, _ => True
  | n + 1, X =>
      IsCompleteSegalSpace (X.slice 0 (zeroIndex (n + 1))) ∧
        ∀ x y : X.Obj, HasUnivalentCells (X.homSpace x y)

namespace InftyCatTower

/-- The ∞-category `C` is n-univalent: for `n = 1` its space of objects maps by the identities
onto the space of invertible arrows by a weak equivalence, and for `n + 1` this holds and every
∞-category of morphisms `Mor_C(x, y)` is n-univalent. The condition only involves the cells up
to dimension `n`, so it is read off from stage `n`.

See more: gepner-heine-street-roberts p.15
Convention: locality for the map from the free invertible arrow to the point is stated, as for Segal spaces, as completeness of the underlying simplicial space `m ↦ stage n_{m, 0, …, 0}`; for `n = 0`, outside the source's range, there is no condition. -/
def IsNUnivalent (C : InftyCatTower.{u}) (n : ℕ) : Prop :=
  HasUnivalentCells (C.stage n)

/-- The ∞-category `C` is univalent, or complete in the sense of Rezk, when it is n-univalent
for every `n ≥ 1`: in every dimension the space of equivalences is, through the identities,
the space of cells of one dimension less.

See more: gepner-heine-street-roberts p.15
See more: gepner-heine-street-roberts p.3
See more: gepner-heine-street-roberts p.14
See more: gepner-heine-street-roberts p.15
Convention: univalence is a property of an ∞-category; the univalent ∞-categories are the objects of the full subcategory that it spans. -/
def IsUnivalent (C : InftyCatTower.{u}) : Prop :=
  ∀ n, 1 ≤ n → C.IsNUnivalent n

end InftyCatTower

end HigherCat
