import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.HomotopyPaths

/-!
# The isomorphism of a homotopy at a composite row

The three sides of composition witnesses are maps of spans. So the isomorphism of a homotopy at a
cell with two segments and no steps, an isomorphism of composition witnesses, goes along the three
sides to the isomorphisms at the sides, by `EdgeHomotopy.map_rowMorphism`.

## Main definitions

* `HigherFusion.compFirstMap`, `compSecondMap`, `compCompositeMap`: the three sides, as maps of
  spans.

## Main results

* `HigherFusion.compFirstMap_spaceMap`, `compSecondMap_spaceMap`, `compCompositeMap_spaceMap`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3} (x y z : X.Obj)

/-- The side from the first vertex to the second, as a map of spans. -/
abbrev compFirstMap :
    ObjectsSpan.Map (compsSpan x y z) (arrowsSpan x y) (SimplexCategory.δ (2 : Fin 3)) where
  base := lift (fst _ _) (snd _ _ ≫ fst _ _)
  base_proj := fun v : Fin 2 => by
    fin_cases v <;> rfl
  vertices_base := by
    ext : 1 <;> simp [← Functor.map_comp, ← op_comp, SimplexCategory.const_comp] <;> rfl
  objects_base := by ext : 1 <;> simp

/-- The side from the second vertex to the third, as a map of spans. -/
abbrev compSecondMap :
    ObjectsSpan.Map (compsSpan x y z) (arrowsSpan y z) (SimplexCategory.δ (0 : Fin 3)) where
  base := snd _ _
  base_proj := fun v : Fin 2 => by
    fin_cases v <;> rfl
  vertices_base := by
    ext : 1 <;> simp [← Functor.map_comp, ← op_comp, SimplexCategory.const_comp] <;> rfl
  objects_base := by ext : 1 <;> simp

/-- The side from the first vertex to the third, as a map of spans. -/
abbrev compCompositeMap :
    ObjectsSpan.Map (compsSpan x y z) (arrowsSpan x z) (SimplexCategory.δ (1 : Fin 3)) where
  base := lift (fst _ _) (snd _ _ ≫ snd _ _)
  base_proj := fun v : Fin 2 => by
    fin_cases v <;> rfl
  vertices_base := by
    ext : 1 <;> simp [← Functor.map_comp, ← op_comp, SimplexCategory.const_comp] <;> rfl
  objects_base := by ext : 1 <;> simp

/-- The map of spaces of the first side. -/
theorem compFirstMap_spaceMap : (compFirstMap x y z).spaceMap = X.compFirst x y z := rfl

/-- The map of spaces of the second side. -/
theorem compSecondMap_spaceMap : (compSecondMap x y z).spaceMap = X.compSecond x y z := rfl

/-- The map of spaces of the composite side. -/
theorem compCompositeMap_spaceMap :
    (compCompositeMap x y z).spaceMap = X.compComposite x y z := rfl

end HigherFusion
