import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HomSpaceSegal

/-!
# Spaces of arrows as strict fibres

When, at every level, the map sending an arrow to its two ends is a Kan fibration, the strict
fibre over a pair of objects maps to the space of arrows between them by a weak equivalence.

## Main definitions and results

* `CobordismGeneral.Algebras.fibreToHomSpace`: the comparison, by constant paths.
* `CobordismGeneral.Algebras.isWeakEquivalence_fibreToHomSpace`: it is levelwise a weak
  equivalence when the fibre is a pullback along a fibration.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CobordismGeneral.Algebras

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The map sending an arrow of the first direction to its source and target. -/
abbrev arrowEnds : X.curry _⦋1⦌ ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
  lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

variable {X} {x y : X.Obj} {F : NUpleSimplicialSpace.{u} n} (k : F ⟶ X.curry _⦋1⦌)
  (w : k ≫ arrowEnds X = toPoint F ≫ lift (X.objPoint x) (X.objPoint y))

/-- A family of arrows with the given ends maps to the space of arrows, by constant paths. -/
noncomputable def fibreToHomSpace : F ⟶ X.homSpace x y where
  app K := hoPullback.lift (a := k.app K) (b := (toPoint F).app K) (congrArg (fun t => t.app K) w)
  naturality K L φ := by
    dsimp only [NUpleSimplicialSpace.homSpace, hoPullbackFunctor]
    erw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ (k.naturality φ) ((toPoint F).naturality φ)

/-- When the ends form a fibration with the given family as fibre, the comparison is a weak
equivalence. -/
theorem isWeakEquivalence_fibreToHomSpace (K : (Fin n → SimplexCategory)ᵒᵖ)
    [Fibration ((arrowEnds X).app K)]
    (h : IsPullback (k.app K) ((toPoint F).app K) ((arrowEnds X).app K)
      ((lift (X.objPoint x) (X.objPoint y)).app K)) :
    IsWeakEquivalence ((fibreToHomSpace k w).app K) :=
  isWeakEquivalence_hoPullback_lift_of_fibration_fst h

end CobordismGeneral.Algebras
