import Mathlib.CategoryTheory.Category.Pointed

/-!
# The category `Fin∗` of pointed finite sets

The category `Fin∗` has one object `⟨n⟩ = {∗, 1, …, n}` for each natural number `n`, the set
`{1, …, n}` with a base point `∗` adjoined, and its morphisms are the maps of sets that preserve
the base point. It is the category over whose nerve symmetric monoidal ∞-categories and
∞-operads are defined. Among its morphisms are the maps `ρ^i` from `⟨n⟩` to `⟨1⟩`, one for each
`1 ≤ i ≤ n`, which single out the element `i`.

## Main definitions

* `InfinityCat.FinStar`: the category `Fin∗`.
* `InfinityCat.FinStar.rho n i`: the morphism `ρ^i : ⟨n⟩ ⟶ ⟨1⟩`.
-/

open CategoryTheory

namespace InfinityCat

/-- The category `Fin∗` of pointed finite sets. Its objects are the pointed sets
`⟨n⟩ = {∗, 1, …, n}`, one for each natural number `n`: the set `{1, …, n}` with a new element
`∗` adjoined, which is the base point. A morphism from `⟨m⟩` to `⟨n⟩` is a map of sets from
`⟨m⟩` to `⟨n⟩` that sends `∗` to `∗`; composition is composition of maps and the identities are
the identity maps.

See more: lurie-ha p.165
See more: lurie-ha p.166
See more: lurie-ec1 p.13
See more: lurie-ha p.165
Convention: the object `⟨n⟩` is the natural number `n`; its set is `Option (Fin n)`, with `none` for the base point `∗` and `some i` for the element `i + 1`; the category is the full subcategory of pointed sets on these. -/
@[implicit_reducible]
def FinStar : Type :=
  InducedCategory Pointed.{0} fun n : ℕ => (⟨Option (Fin n), none⟩ : Pointed)
deriving Category

/-- The morphism `ρ^i : ⟨n⟩ ⟶ ⟨1⟩` of `Fin∗`, for `1 ≤ i ≤ n`: it sends the element `i` to `1`
and every other element of `⟨n⟩`, the base point among them, to the base point. The index
`i : Fin n` stands for the element `i + 1` of `⟨n⟩`. -/
def FinStar.rho (n : ℕ) (i : Fin n) : @Quiver.Hom FinStar _ n (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun x => x.bind fun j => if j.val = i.val then some 0 else none
      map_point := rfl }

end InfinityCat
