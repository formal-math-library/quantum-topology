import Canon.HigherFusion.GappedBoundary.BarShape
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index

/-!
# The walking adjunction with two indices

The walking adjunction is constant in the third direction, so it comes from a diagram with two
indices.

## Main definitions

* `HigherFusion.adjunctionShape₂`: the walking adjunction with two indices.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion

/-- The cells of the walking adjunction, indexed by the first two directions. -/
def adjunctionCells₂ : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj K := FreeAdjunctionCell (K.unop 0).len (K.unop 1).len
  map f := ↾fun w => w.restrict (f.unop 0) (f.unop 1)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The walking adjunction with two indices. -/
abbrev adjunctionShape₂ : Canon.MultiSimplicialSpace.{0} 2 :=
  adjunctionCells₂ ⋙ discrete

/-- The walking adjunction forgets its third index. -/
theorem adjunctionShape_eq : adjunctionShape = (initFunctor 2).op ⋙ adjunctionShape₂ :=
  rfl

end HigherFusion
