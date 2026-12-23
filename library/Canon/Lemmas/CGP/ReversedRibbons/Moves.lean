/-
The moves on expressions with reversed ribbons.
-/
import Canon.Lemmas.CGP.ReversedRibbons.Evaluation
import Canon.Lemmas.RibbonDiagram.RowRibbon

/-!
# Moves on expressions with reversed ribbons

Expressions in elementary graphs that are related by the moves are still related by the moves when
all their ribbons are reversed and their colours replaced.

## Main results

* `CGP.ReversedRibbons.isotopicB_turnExpr`: the statement.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory RibbonDiagramB

noncomputable section

namespace CGP.ReversedRibbons

attribute [local instance] Row.rightRigid in
/-- A full twist slides round the nested cups over a row. -/
theorem isotopicB_nestedCup_twist {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X : Row C) :
    IsotopicB ((nestedCup X).comp
        ((RibbonDiagramB.twist X).tensor (RibbonDiagramB.id (dualRow X))))
      ((nestedCup X).comp
        ((RibbonDiagramB.id X).tensor (RibbonDiagramB.twist (dualRow X)))) := by
  have h : η_ X Xᘁ ≫ X ◁ ((Row.twist (C := C)).hom.app X)ᘁ =
      η_ X Xᘁ ≫ (Row.twist (C := C)).hom.app X ▷ Xᘁ :=
    coevaluation_comp_rightAdjointMate _
  exact Row.isotopic (h.symm.trans (congrArg (η_ X Xᘁ ≫ X ◁ ·) (Row.rightAdjointMate_twist X)))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D] [BraidedCategory D]
  {θD : 𝟭 D ≅ 𝟭 D} (hθD : TensorCat.IsRibbon θD) (F : C ⥤ D) [F.Monoidal] {c : C → D}
  (ι : ∀ V, F.obj V ≅ (c V)ᘁ)

/-- **Isotopic expressions remain isotopic when their ribbons are reversed.** -/
theorem isotopicB_turnExpr {X Y : FreeMonoidalCategory (C × Bool)} {f g : RibbonDiagramB C X Y}
    (h : IsotopicB f g) : IsotopicB (turnExpr hθD F ι f) (turnExpr hθD F ι g) := by
  induction h with
  | refl f => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂
  | id_comp f => exact .id_comp _
  | comp_id f => exact .comp_id _
  | assoc f g h => exact .assoc _ _ _
  | tensor_id X Y => exact .tensor_id _ _
  | tensor_comp f₁ g₁ f₂ g₂ => exact .tensor_comp _ _ _ _
  | struct_id X => exact .struct_id _
  | struct_comp s s' =>
    have h := IsotopicB.struct_comp ((turnRow c).map s) ((turnRow c).map s')
    rwa [← Functor.map_comp] at h
  | struct_tensor s s' =>
    have h := IsotopicB.struct_tensor ((turnRow c).map s) ((turnRow c).map s')
    rwa [Subsingleton.elim ((turnRow c).map s ⊗ₘ (turnRow c).map s')
      ((turnRow c).map (s ⊗ₘ s'))] at h
  | alpha_naturality f g h => exact .alpha_naturality _ _ _
  | lambda_naturality f => exact .lambda_naturality _
  | rho_naturality f => exact .rho_naturality _
  | @coupon_struct X X' Y Y' s f s' =>
    have h := IsotopicB.coupon_struct ((turnRow c).map s)
      ((rowIso hθD F ι X).inv ≫ F.map f ≫ (rowIso hθD F ι Y).hom) ((turnRow c).map s')
    exact Eq.mp (congrArg (fun t => IsotopicB _ (RibbonDiagramB.coupon _ _ t))
      (conj_comp F f (map_project_comp_rowIso hθD F ι s)
        (map_project_comp_rowIso hθD F ι s'))) h
  | crossing_crossingInv X Y => exact .crossing_crossingInv _ _
  | crossingInv_crossing X Y => exact .crossingInv_crossing _ _
  | crossing_naturality f g => exact .crossing_naturality _ _
  | hexagon_forward X Y Z => exact .hexagon_forward _ _ _
  | hexagon_reverse X Y Z => exact .hexagon_reverse _ _ _
  | twist_twistInv X => exact .twist_twistInv _
  | twistInv_twist X => exact .twistInv_twist _
  | twist_naturality f => exact .twist_naturality _
  | twist_tensor X Y => exact .twist_tensor _ _
  | cup_cap V =>
    exact (Row.isotopic (@ExactPairing.evaluation_coevaluation (Row D) _ _
      (FreeMonoidalCategory.of (c V, false)) (FreeMonoidalCategory.of (c V, true))
      (Row.dualRowPairing (FreeMonoidalCategory.of (c V, false))))).trans
        (.symm (.struct_comp _ _))
  | cap_cup V =>
    exact (Row.isotopic (@ExactPairing.coevaluation_evaluation (Row D) _ _
      (FreeMonoidalCategory.of (c V, false)) (FreeMonoidalCategory.of (c V, true))
      (Row.dualRowPairing (FreeMonoidalCategory.of (c V, false))))).trans
        (.symm (.struct_comp _ _))
  | twist_cup V => exact isotopicB_nestedCup_twist (FreeMonoidalCategory.of (c V, false))

end CGP.ReversedRibbons
