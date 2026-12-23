import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Classification
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Chains with transformations in a class of arrows

For a class `W` of arrows of `K` the chains of a given length, with the transformations lying in
`W` at every vertex, form a category.

See more: Rezk, *A model for the homotopy theory of homotopy theory*, Section 3.3.

## Main definitions

* `Canon.ChainLevel W k`, `Canon.ChainLevel.map`
-/

open CategoryTheory

namespace Canon

variable {K : Type} [SmallCategory K]

variable (W : MorphismProperty K) [W.IsMultiplicative]

/-- Chains of length `k`, with transformations in `W` at every vertex: the category whose nerve is
the space of `k`-simplices of the classification diagram. -/
abbrev ChainLevel (k : ℕ) : Type :=
  WideSubcategory (W.functorCategory (Fin (k + 1)))

variable {W} {K' : Type} [SmallCategory K'] {W' : MorphismProperty K'} [W'.IsMultiplicative]
  (j : K ⥤ K') (hj : ∀ ⦃a b : K⦄ (f : a ⟶ b), W f → W' (j.map f))

/-- A functor respecting the classes carries chains of one length to such chains. -/
def ChainLevel.map (k : ℕ) : ChainLevel W k ⥤ ChainLevel W' k where
  obj c := ⟨c.obj ⋙ j⟩
  map f := ⟨Functor.whiskerRight f.hom j, fun i ↦ hj _ (f.property i)⟩
  map_id _ := WideSubcategory.hom_ext _ (NatTrans.ext (funext fun _ ↦ j.map_id _))
  map_comp _ _ := WideSubcategory.hom_ext _ (NatTrans.ext (funext fun _ ↦ j.map_comp _ _))

end Canon
