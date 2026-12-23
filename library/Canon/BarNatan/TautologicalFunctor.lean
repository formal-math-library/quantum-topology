/-
The tautological functor of an object of `Cob³/l(B)`.
-/
import Canon.BarNatan.Cob3
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# The tautological functor

Bar-Natan attaches to an object `O` of the category `Cob³/l(B)` of smoothings with boundary `B`
and formal combinations of cobordisms modulo the local relations the functor `F_O` from
`Cob³/l(B)` to the category of `ℤ`-modules whose value on an object `O'` is the group
`Mor(O, O')` and which acts on morphisms by composition.

## Main definitions

* `BarNatan.tautologicalFunctor X`: the tautological functor `F_O` of an object of `Cob3l k`.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The tautological functor `F_O` of an object `O` of `Cob³/l(B)`, a functor from `Cob³/l(B)`
to the category of `ℤ`-modules. Its value on an object `O'` is the abelian group `Mor(O, O')` of
the morphisms from `O` to `O'`, and a morphism `F : O' ⟶ O''` is sent to the homomorphism
`Mor(O, O') → Mor(O, O'')` that composes with `F`: it maps `G` to the composite of `G` followed
by `F`, written `F ∘ G` in the source.

Convention: the set `B` of boundary points is recorded by its number `k` of points, so the category is `Cob3l k`; the functor is the covariant `ℤ`-linear Yoneda functor of Mathlib at the object.

See more: bar-natan-tangles-cobordisms p.39
See more: bar-natan-tangles-cobordisms p.39 -/
noncomputable def tautologicalFunctor (X : Cob3l k) : Cob3l k ⥤ ModuleCat ℤ :=
  (linearCoyoneda ℤ (Cob3l k)).obj (Opposite.op X)

end BarNatan
