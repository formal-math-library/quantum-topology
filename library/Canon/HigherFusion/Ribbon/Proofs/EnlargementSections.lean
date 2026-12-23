import Canon.HigherFusion.Ribbon.Proofs.BeadCalculus
import Canon.HigherFusion.Ribbon.Proofs.SectionRibbon
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Additive
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridAdjoints
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridSegal

/-!
# The calculus for the enlargement by finite families

The enlargement of a small ribbon category by finite families is again one, so the calculus holds
for its double delooping, and the inclusion carries the twist to that of the enlargement.

## Main definitions

* `HigherFusion.Enlargement.rigid`: the enlargement is rigid.

## Main results

* `HigherFusion.Enlargement.hasCalculusAt`, `HigherFusion.Enlargement.isEquivalence_eval`
* `HigherFusion.Enlargement.incl_map_twist`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion.Enlargement

/-- The enlargement is rigid: it is braided and has right duals. -/
instance rigid (C : Type) [SmallCategory C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] : RigidCategory (Enlargement C) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E]

variable (E) in
/-- The calculus holds for the double delooping of the enlargement. -/
theorem hasCalculusAt (J : BoxCell) : HasCalculusAt (gridDelooping (Enlargement E)) J :=
  hasCalculusAt_of_isKMonoidal (isKMonoidal_gridDelooping _)
    (hasAdjoints_gridDelooping _) J

variable (E) in
/-- A section on the framed pictures into a cell with values in the enlargement amounts to its
value at the identity. -/
theorem isEquivalence_eval (J : BoxCell) :
    (PseudoSection.eval (P := framedSet (BoxCell.toFramed.obj J))
      (K := cellGroupoids (Enlargement E)) (d := op J) (ULift.up (𝟙 _))).IsEquivalence :=
  isEquivalence_eval_of_hasCalculusAt (hasCalculusAt E J)

variable {θ : 𝟭 E ≅ 𝟭 E} (hθ : TensorCat.IsRibbon θ)

include hθ

/-- The inclusion carries the twist to that of the enlargement. -/
theorem incl_map_twist (x : E) :
    (incl E).map (θ.hom.app x) = (twist θ).hom.app ((incl E).obj x) :=
  (isRibbonFunctor_incl hθ).2.2 x

end HigherFusion.Enlargement

end
