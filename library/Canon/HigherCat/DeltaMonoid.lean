/-
Monoids indexed by the m-fold product of the simplex category, in n-fold Segal spaces.
-/
import Canon.HigherCat.NFold
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# `Δᵐ`-monoids in n-fold Segal spaces

An `(∞, n)`-category with `m` compatible tensor products is a monoid indexed by the `m`-fold
product `Δᵐ` of the simplex category: a functor from the opposite of `Δᵐ` to n-fold Segal
spaces whose value at `([i₁], …, [iₘ])` is, through the Segal maps, the product of
`i₁ ⋯ iₘ` copies of its value at the corolla `([1], …, [1])`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

variable {m n : ℕ}

/-- The morphism of the `m`-fold product of the simplex category from the corolla
`([1], …, [1])` to `J` that picks out a cell of `J`: in the coordinate `k` the inclusion of the
elementary interval `{c k, c k + 1}` of `J k`. -/
def cellMorphism (J : Fin m → SimplexCategory) (c : ∀ k, Fin (J k).len) :
    (fun _ : Fin m => ⦋1⦌) ⟶ J :=
  fun k => SimplexCategory.mkOfSucc (c k)

/-- A functor `B` from the opposite of the `m`-fold product `Δᵐ` of the simplex category to
n-uple simplicial spaces is a *`Δᵐ`-monoid in n-fold Segal spaces* when every value is an
n-fold Segal space and, for every `J = ([j₁], …, [jₘ])`, the map from `B J` to the product of
copies of the value `B ([1], …, [1])` at the corolla, one for each cell of `J`, induced by the
inclusions of the cells, is a levelwise weak homotopy equivalence.  When some `jₖ` is `0`
there is no cell and `B J` is levelwise weakly contractible.  The n-fold Segal space underlying
`B` is its value at the corolla; `B` equips it with `m` compatible tensor products.

Convention: the monoid is taken in n-uple simplicial spaces with products and equivalences formed level by level, the values being n-fold Segal spaces; the source states the notion in any infinity-category with finite products.

See more: haugseng-higher-morita p.24 ; haugseng-higher-morita p.28 -/
def IsDeltaMonoid (B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  (∀ J : (Fin m → SimplexCategory)ᵒᵖ, IsNFoldSegal (B.obj J)) ∧
    ∀ (J : Fin m → SimplexCategory) (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsWeakEquivalence
        (Pi.lift fun c : (∀ i, Fin (J i).len) => (B.map (cellMorphism J c).op).app k)

end HigherCat
