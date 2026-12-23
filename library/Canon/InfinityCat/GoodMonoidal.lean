import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.MonoidalTensor

/-!
# Good monoidal infinity-categories

A monoidal infinity-category is good if its underlying infinity-category has the colimits of
all small sifted diagrams and its tensor product, a functor of two variables, preserves them.

## Main definitions

* `InfinityCat.IsGoodMonoidal p`: the map `p : V ⟶ N(Δᵒᵖ)` is a good monoidal
  infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

/-- A map `p : V ⟶ N(Δᵒᵖ)` is a *good* monoidal infinity-category if it is a monoidal
infinity-category and, for every small sifted simplicial set `K`, the underlying
infinity-category `S` has colimits of all diagrams indexed by `K`, and every tensor product
`S × S ⟶ S` of `p` carries the colimit cocones of the diagrams in `S × S` indexed by `K` to
colimit cocones. Here `V` lives in the universe `u + 1`, and `K` is small if its sets of
simplices are small with respect to the universe `u`.

See more: lurie-classification-tft-cobordism-hypothesis p.88
Convention: monoidal infinity-categories are coCartesian fibrations over `N(Δᵒᵖ)` with Segal's condition, required of `p`; every tensor product (unique up to equivalence) must preserve the colimits; infinity-categories are quasicategories in universe `u + 1`, shapes simplicial sets, small means `u`-small. -/
def IsGoodMonoidal {V : SSet.{u + 1}} (p : V ⟶ NDelta.{u + 1} 1) : Prop :=
  IsDeltaMonoidal 1 p ∧ ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
    HasColimitsOfShape K (deltaUnderlying 1 p : SSet.{u + 1}) ∧
      ∀ T : (deltaUnderlying 1 p : SSet.{u + 1}) ⊗ (deltaUnderlying 1 p : SSet.{u + 1}) ⟶
        (deltaUnderlying 1 p : SSet.{u + 1}), IsMonoidalProduct p T → PreservesColimitsOfShape K T

end InfinityCat
