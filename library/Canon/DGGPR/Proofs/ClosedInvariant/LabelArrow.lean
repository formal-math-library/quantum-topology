/-
Endomorphisms of a line of two ends as colours of a coupon.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.RibbonDiagram.Figure
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Endomorphisms of a line of two ends as colours of a coupon
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Limits RibbonGraphB Set Function
open Canon Canon.SlicedTangle
open RibbonSkein.OtherBridge (labelArrow labelColour)

noncomputable section

universe v

namespace DGGPR.Spanning

/-- An endomorphism of a line of two ends is the colour of a coupon on their row. -/
theorem exists_labelArrow_eq {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (a b : C × Bool) (box : CouponColour C [a, b] [a, b]) :
    ∃ f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of a) (.of b)) ⟶
        RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of a) (.of b)),
      labelArrow (⟨[a, b], [a, b], box⟩ : CouponLabel C (CouponColour C)) =
        Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of a) (.of b))).hom ≫ f ≫
          (RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of a) (.of b))).inv) := by
  refine ⟨(RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of a) (.of b))).inv ≫
    labelColour ⟨[a, b], [a, b], box⟩ ≫
      (RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of a) (.of b))).hom,
    congrArg Arrow.mk ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact ((Category.assoc _ _ _).trans ((whisker_eq _ (Iso.hom_inv_id _)).trans
    (Category.comp_id _))).symm

end DGGPR.Spanning

end
