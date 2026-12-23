import Canon.InfinityCat.Good

/-!
# Sifted-complete symmetric monoidal infinity-categories

A symmetric monoidal infinity-category is sifted-complete if its underlying infinity-category
has the colimits of all small sifted shapes and its tensor product preserves them. This is the
condition called good in `Canon.InfinityCat.Good`.

* `InfinityCat.IsSiftedComplete q`: the map `q : V ⟶ N(Fin_*)` is a sifted-complete symmetric
  monoidal infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A symmetric monoidal infinity-category, given as a map `q : V ⟶ N(Fin_*)`, is
*sifted-complete* if, for every small sifted simplicial set `K`, its underlying
infinity-category has colimits of all diagrams indexed by `K` and its tensor product preserves
them. Here `V` lives in the universe `u + 1`, and `K` is small if its sets of simplices are
small with respect to the universe `u`.

See more: lurie-ha p.972
Convention: the map `q` is asked to be a symmetric monoidal infinity-category as part of the condition; the tensor products of any number of factors are asked to preserve the colimits in each variable separately, which for sifted shapes amounts to the preservation by the tensor product of two variables jointly. -/
def IsSiftedComplete {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) : Prop :=
  IsGood q

end InfinityCat
