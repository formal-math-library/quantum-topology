import Canon.InfinityFoundations.AccessibleCategory

/-!
# Infinity-categories accessible relative to a cardinal

An infinity-category is `κ`-accessible if it is equivalent to the `κ`-filtered cocompletion of a
small infinity-category; it is accessible if it is `κ`-accessible for some regular `κ`.

## Main definitions

* `InfinityCat.IsCardinalAccessible κ hκ C`: the infinity-category `C` is `κ`-accessible.
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityCat

/-- For a regular cardinal `κ` of the universe `w`, an infinity-category `C` is `κ`-accessible
if there are a `w`-small infinity-category `D` and an equivalence of `C` with `Ind_κ(D)`.

See more: lurie-htt p.441
Convention: small means w-small; a small D is one of SSet.{w + 1} with w-small sets of simplices, and C may be of any universe. -/
def IsCardinalAccessible (κ : Cardinal.{w}) (hκ : κ.IsRegular) (C : SSet.{u}) : Prop :=
  ∃ D : SSet.{w + 1}, D.Quasicategory ∧ (∀ n, Small.{w} (D.obj n)) ∧
    IsEquivalentTo C (SSet.indCategory D κ hκ : SSet.{w + 1})

end InfinityCat
