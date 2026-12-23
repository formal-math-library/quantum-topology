import Canon.HigherCat.HomSpace
import Canon.HigherCat.InftyCategory
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Postnikov towers of (∞,n)-categories

For `j ≥ 0` an `(n + j, n)`-category is an `(∞, n)`-category with no nontrivial morphisms above
dimension `n + j`: its spaces of n-morphisms between two parallel (n-1)-morphisms are
j-truncated. A truncation of an `(∞, n)`-category `C` is a functor to an `(n + j, n)`-category
through which the functors from `C` to all `(n + j, n)`-categories factor in an essentially
unique way, and the truncations for all `j`, with the functors between consecutive ones, form
the Postnikov tower of `C`.

## Main definitions

* `HigherCat.IsTruncatedSpace j K`: the space `K` has no homotopy groups above degree `j`.
* `HigherCat.IsTruncatedInftyNCategory j X`: `X` is an `(n + j, n)`-category.
* `HigherCat.IsTruncationMap j f`: `f` exhibits its target as the truncation of its source.
* `HigherCat.PostnikovTower C`: a Postnikov tower of `C`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- A space is **j-truncated** when it has no homotopy groups above degree `j`, at any base
point: it is a Kan complex in which every boundary of a simplex of dimension at least `j + 2`
can be filled.

See more: standard textbooks
Convention: a space is a Kan complex; the degrees are j ≥ 0, so that a 0-truncated space is a set up to homotopy. -/
def IsTruncatedSpace (j : ℕ) (K : SSet.{u}) : Prop :=
  SSet.KanComplex K ∧
    ∀ k : ℕ, j + 2 ≤ k → ∀ f : (∂Δ[k] : SSet.{u}) ⟶ K, ∃ g : Δ[k] ⟶ K, (∂Δ[k]).ι ≫ g = f

/-- The spaces of n-morphisms between parallel (n-1)-morphisms of an n-uple simplicial space are
j-truncated; with no direction, the single space is. -/
def HasTruncatedCells (j : ℕ) : {n : ℕ} → NUpleSimplicialSpace.{u} n → Prop
  | 0, X => IsTruncatedSpace j X.core
  | _ + 1, X => ∀ x y : X.Obj, HasTruncatedCells j (X.homSpace x y)

/-- An n-uple simplicial space is an **`(n + j, n)`-category** when it is an `(∞, n)`-category
all of whose spaces of n-morphisms between two parallel (n-1)-morphisms are j-truncated: all
its morphisms above dimension `n` are invertible and there is none, up to homotopy, above
dimension `n + j`.

See more: lurie-classification-tft-cobordism-hypothesis p.82
See more: lurie-classification-tft-cobordism-hypothesis p.16
Convention: the source's (m,n)-category for m ≥ n, written with j = m − n; an (∞,n)-category is a complete n-fold Segal space. -/
def IsTruncatedInftyNCategory (j : ℕ) (X : NUpleSimplicialSpace.{u} n) : Prop :=
  IsInftyNCategory X ∧ HasTruncatedCells j X

/-- The functor `(∞, n)`-category `Fun(C, E)` as an n-uple simplicial space: its level at `k` is
the space of homotopy coherent maps from the product of `C` with the walking cell of multi-index
`k` to `E`. -/
def functorCells (C E : NUpleSimplicialSpace.{u} n) : NUpleSimplicialSpace.{u} n :=
  coherentHom (𝟭 (Fin n → SimplexCategory)ᵒᵖ) C E

/-- Restriction of functors into `E` along `f : C ⟶ D`, at the multi-index `k`. -/
def functorCells.restrictAlong {C D : NUpleSimplicialSpace.{u} n} (f : C ⟶ D)
    (E : NUpleSimplicialSpace.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (functorCells D E).obj k ⟶ (functorCells C E).obj k :=
  coherentNat.precomp (f ▷ _) E

/-- A functor `f : C ⟶ D` exhibits `D` as the **`(n + j)`-truncation** of the `(∞, n)`-category
`C` when `D` is an `(n + j, n)`-category and, for every `(n + j, n)`-category `E`, composition
with `f` is an equivalence from `Fun(D, E)` to `Fun(C, E)`: a weak homotopy equivalence at
every multi-index.

See more: lurie-classification-tft-cobordism-hypothesis p.82
Convention: an (∞,n)-category is a complete n-fold Segal space and f a map of them; Fun is modelled by homotopy coherent maps out of the products with the walking cells; j = m − n. -/
def IsTruncationMap (j : ℕ) {C D : NUpleSimplicialSpace.{u} n} (f : C ⟶ D) : Prop :=
  IsInftyNCategory C ∧ IsTruncatedInftyNCategory j D ∧
    ∀ E : NUpleSimplicialSpace.{u} n, IsTruncatedInftyNCategory j E →
      ∀ k, IsWeakEquivalence (functorCells.restrictAlong f E k)

/-- A **Postnikov tower** of an `(∞, n)`-category `C`: for every `j ≥ 0` an
`(n + j, n)`-category `stage j` with a functor from `C` exhibiting it as the
`(n + j)`-truncation of `C`, and functors `stage (j + 1) ⟶ stage j` compatible with the
functors out of `C`. Its bottom stage receives from `C` the universal functor to an n-category.

See more: lurie-classification-tft-cobordism-hypothesis p.82
See more: lurie-classification-tft-cobordism-hypothesis p.82
Convention: the stage j is the source's τ≤(n+j); the functors are strict maps and compatible on the nose, as they can be made by replacing stages by equivalent ones. -/
structure PostnikovTower (C : NUpleSimplicialSpace.{u} n) where
  /-- The truncations of `C`, `stage j` being the `(n + j)`-truncation. -/
  stage : ℕ → NUpleSimplicialSpace.{u} n
  /-- The functors from `C` to its truncations. -/
  toStage : ∀ j, C ⟶ stage j
  /-- Each of them is a truncation. -/
  isTruncation : ∀ j, IsTruncationMap j (toStage j)
  /-- The functors between consecutive truncations. -/
  map : ∀ j, stage (j + 1) ⟶ stage j
  /-- They are compatible with the functors out of `C`. -/
  comp_map : ∀ j, toStage (j + 1) ≫ map j = toStage j

end HigherCat
