import Canon.InfinityCat.SymmetricMonoidal

/-!
# The type of symmetric monoidal infinity-categories

A symmetric monoidal infinity-category is a simplicial set together with a map to the nerve of
the category of pointed finite sets that is a coCartesian fibration and satisfies the Segal
condition.  The condition on a given map is `InfinityCat.IsSymmetricMonoidal`; here the
simplicial set and the map are bundled with it into one object, so that symmetric monoidal
infinity-categories form a type.

## Main definitions

* `InfinityCat.SymmetricMonoidalInfinityCategory`: a symmetric monoidal infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A *symmetric monoidal infinity-category*: a simplicial set `total`, written `C^⊗` in the
sources, and a map `proj` from it to the nerve of the category of pointed finite sets
`{*, 1, …, n}`, such that `proj` is a coCartesian fibration and, for every natural number `n`,
the functors from the fibre over `{*, 1, …, n}` to the fibre over `{*, 1}` associated to the
`n` maps `ρ^i`, which send `i` to `1` and all other points to the base point, form an
equivalence from the fibre over `{*, 1, …, n}` to the `n`-fold product of the fibre over
`{*, 1}`.  For `n = 0` the product is a point, so the fibre over `{*}` is equivalent to a
point.  The two conditions on `proj` are those of `IsSymmetricMonoidal`.

See more: nikolaus-scholze-tc p.132
See more: lurie-ha p.169
See more: lurie-ha p.169
Convention: the points of `{*, 1, …, n}` other than the base point are numbered from 0 in the code, so that `ρ^i` is indexed by `i : Fin n`; the fibres are the strict fibres of `proj`, as subcomplexes of `total`. -/
structure SymmetricMonoidalInfinityCategory : Type (u + 1) where
  /-- The total space `C^⊗`. -/
  total : SSet.{u}
  /-- The map to the nerve of the category of pointed finite sets. -/
  proj : total ⟶ NFin.{u}
  /-- The map is a coCartesian fibration that satisfies the Segal condition. -/
  isSymmetricMonoidal : IsSymmetricMonoidal proj

end InfinityCat
