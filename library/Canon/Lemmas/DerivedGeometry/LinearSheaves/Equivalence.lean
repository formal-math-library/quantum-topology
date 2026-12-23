import Canon.Lemmas.DerivedGeometry.LinearSheaves.Module
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Pullback
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FunctorModule.ColimitMap

/-!
# Pullback as an equivalence of DG categories

Pullback along a map of prestacks, as a functor linear over the complexes, is an equivalence of the
underlying infinity-categories exactly when the pullback of sheaves is.

## Main results

* `DerivedGeometry.LinearSheaves.isEquivalence_fibreMap_map_iff`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry.Prestack

namespace DerivedGeometry.LinearSheaves

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : Prestack k}

attribute [local instance] quasicategory_dgAlgebra

/-- The linear functor of a map of prestacks is an equivalence exactly when pullback along it is. -/
theorem isEquivalence_fibreMap_map_iff (f : X ⟶ Y) :
    IsEquivalence (fibreMap (functorModule.map
        (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f)
        (pullback_toPoint_comp f)) (functorModule.map_toBase _ _) (NMarked.pt 0)) ↔
      IsEquivalence (underlyingPullback f) := by
  have hX := isEquivalence_functorModuleFamily X
  have hY := isEquivalence_functorModuleFamily Y
  have h := functorModule.fibreMap_map_family
    (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f)
    (pullback_toPoint_comp f) 0
  exact ⟨fun hf => hY.of_comp_left (h ▸ hf.comp hX), fun hf => hX.of_comp_right (h ▸ hY.comp hf)⟩

end DerivedGeometry.LinearSheaves
