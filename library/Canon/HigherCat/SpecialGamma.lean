import Canon.HigherCat.Gamma
import Canon.HigherCat.WeakEquivalence

/-!
# Segal's special Γ-condition

A `Γ`-space is a functor from the category of the finite pointed sets `⟨n⟩` to simplicial sets.
It is special when the value at `⟨k + l⟩` is, by the two maps collapsing `⟨k + l⟩` onto its
first `k` and onto its last `l` elements, weakly equivalent to the product of the values at
`⟨k⟩` and `⟨l⟩`, and the value at `⟨0⟩` is weakly contractible. The source states the condition
as locality for a collection of maps of presheaves on `Γ`, and in this form.

## Main definitions

* `HigherCat.SegalGamma.collapseLeft k l`, `HigherCat.SegalGamma.collapseRight k l`: the maps
  from `⟨k + l⟩` onto its first `k` and its last `l` elements.
* `HigherCat.IsSpecialGamma X`: the `Γ`-space `X` is special.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The map `⟨k + l⟩ ⟶ ⟨k⟩` of finite pointed sets that keeps the first `k` elements: it sends
`j` to `j` for `j ≤ k` and every later element to the base point `0`. -/
def SegalGamma.collapseLeft (k l : ℕ) : @Quiver.Hom SegalGamma _ (k + l : ℕ) k :=
  InducedCategory.homMk
    { toFun := fun j => if h : j.val ≤ k then ⟨j.val, Nat.lt_succ_of_le h⟩ else 0
      map_point := dif_pos (Nat.zero_le k) }

/-- The map `⟨k + l⟩ ⟶ ⟨l⟩` of finite pointed sets that keeps the last `l` elements: it sends
`j` to `j - k` for `j > k` and every earlier element to the base point `0`. -/
def SegalGamma.collapseRight (k l : ℕ) : @Quiver.Hom SegalGamma _ (k + l : ℕ) l :=
  InducedCategory.homMk
    { toFun := fun j => if k < j.val then ⟨j.val - k, by omega⟩ else 0
      map_point := if_neg (Nat.not_lt_zero k) }

/-- A `Γ`-space `X`, a functor from the category of the finite pointed sets `⟨n⟩` to simplicial
sets, is special when, for all `k` and `l`, the map from `X⟨k + l⟩` to the product of `X⟨k⟩`
and `X⟨l⟩` induced by the maps collapsing `⟨k + l⟩` onto its first `k` and onto its last `l`
elements is a weak homotopy equivalence, and the map from `X⟨0⟩` to the point is a weak
homotopy equivalence.

See more: grady-pavlov-extended-field-theories-local p.9
See more: grady-pavlov-extended-field-theories-local p.9
Convention: the category of the pointed sets `⟨n⟩` is `SegalGamma`, the opposite of the category that the source calls `Γ`, so that a presheaf on the source's `Γ` is a functor out of it; spaces are simplicial sets; the predicate is the condition on `X`, the one that the presheaves local for the maps `t_{κ,ℓ}` and `τ` satisfy. -/
def IsSpecialGamma (X : SegalGamma ⥤ SSet.{u}) : Prop :=
  (∀ k l : ℕ, IsWeakEquivalence
      (lift (X.map (SegalGamma.collapseLeft k l)) (X.map (SegalGamma.collapseRight k l)))) ∧
    IsWeakEquivalence (toUnit (X.obj (0 : ℕ)))

end HigherCat
