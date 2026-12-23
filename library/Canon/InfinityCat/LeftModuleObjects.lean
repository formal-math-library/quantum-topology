import Canon.InfinityCat.LeftModules

/-!
# The infinity-category of left modules over varying algebras

The left modules in an infinity-category left tensored over `p : A ⟶ N(Δᵒᵖ)` by `r : M ⟶ A`,
over all algebras at once, form an infinity-category of their own, the source of the forgetful
map to the algebras.

## Main definitions

* `InfinityCat.leftModuleObjects p r`: the infinity-category `LMod(M)` as a simplicial set.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed

namespace InfinityCat

variable {A M : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A)

/-- The infinity-category `LMod(M)` of left modules over all algebras, as a simplicial set in its
own right, as `algebraObjects` is for the algebras: its objects are the left modules, and its
simplices are the simplices of sections all of whose vertices are left modules.

See more: lurie-ha p.519 ; lurie-ha p.516
Convention: as for a single left module, the model is that over `N(Δᵒᵖ)`; `p` and `r` may be any maps. -/
noncomputable abbrev leftModuleObjects : SSet.{u} := (leftModules p r : SSet.{u})

end InfinityCat
