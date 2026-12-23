import Canon.HigherFusion.Ribbon.Proofs.TangleComparison

/-!
# Tangles in the boxes of standard cells

At a cell with standard intervals a family of tangles has one parameter, so reading it in the
space of tangles and forgetting that it lies in the boxes of the cell give the same constant
family.

## Main results

* `HigherFusion.reading_comp_tangleValues`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat
open TangleGeneral.Labels

noncomputable section

namespace HigherFusion

/-- The standard cell of a multi-index, as a cell with operators. -/
abbrev standardBox (k : Fin 3 → SimplexCategory) : BoxCell :=
  Cell.standard fun i => (k i).len

/-- At a standard cell, reading a family of tangles gives the constant family of the family
around the cell. -/
theorem reading_comp_tangleValues (k : Fin 3 → SimplexCategory) :
    OrientedTang.onCells.reading k ≫ tangleValues.app (op (standardBox k)) =
      fromCell (standardBox k) ≫ (aroundCell (standardBox k)).ι := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine ParameterFamily.ext' fun p θ η => ?_
  have hθ : θ = (OrderHom.const (Fin (L.unop.len + 1)) 0).comp η :=
    OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  subst hθ
  exact ((OrientedTangSimplex.toLabelled_spatial η _).symm.trans
    (congrArg OrientedTangSimplex.toLabelled
      (σ.2.2 L.unop.len p η (OrderHom.const _ 0) OrderHom.id)) :)

end HigherFusion

end
