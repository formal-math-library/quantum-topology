import Canon.InfinityCat.SymmetricMonoidal

/-!
# Unit vertices of maps to the nerve of pointed finite sets

For a map `p : C ⟶ N(Fin_*)` a unit vertex is the end of a coCartesian edge over the pointed map
from `{*}` to `{*, 1}`.  For a symmetric monoidal infinity-category these are its unit objects,
read without choosing a functor of coCartesian transport, so the notion makes sense before `p` is
known to be a coCartesian fibration.

## Main definitions

* `InfinityCat.IsUnitVertex p x`: `x` is a unit vertex of `p`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {C : SSet.{u}}

/-- A vertex `x` of `C` is a *unit vertex* of `p : C ⟶ N(Fin_*)` if some `p`-coCartesian edge
over the map from `{*}` to `{*, 1}` ends at it: it is the tensor product of the empty family.

See more: lurie-ha p.183
Convention: the unit is determined up to a contractible space of choices, so it is a condition on a vertex; any map to pointed finite sets is allowed, the source's case being a symmetric monoidal infinity-category. -/
def IsUnitVertex (p : C ⟶ NFin.{u}) (x : C _⦋0⦌) : Prop :=
  ∃ e : C _⦋1⦌, p.app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge p e ∧ C.δ 0 e = x

end InfinityCat
