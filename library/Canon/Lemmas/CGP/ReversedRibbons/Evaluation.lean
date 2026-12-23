/-
Expressions in elementary graphs with all ribbons reversed and their colours replaced.
-/
import Canon.Lemmas.CGP.ReversedRibbons.Squares
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.RibbonDiagram.RowDuality
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Coloured expressions with reversed ribbons

Let `F : C ⥤ D` be a braided functor that respects the twists, and let `c V` be an object of `D`
whose dual is isomorphic to `F.obj V`, for every object `V` of `C`.  A ribbon graph coloured by `C`,
given by an expression in elementary graphs, becomes a ribbon graph coloured by `D` when all its
ribbons are reversed and `V` is replaced by `c V`.  The value of the new graph is the image of the
value of the old one under `F`, up to these isomorphisms.

## Main definitions

* `CGP.ReversedRibbons.turnRow`: rows of signed colours with opposite signs and replaced colours.
* `CGP.ReversedRibbons.turnExpr`: an expression with reversed ribbons and replaced colours.

## Main results

* `CGP.ReversedRibbons.map_eval_comp_rowIso`: the value of an expression with reversed ribbons.
* `CGP.ReversedRibbons.turnExpr_closure`: the closure of an expression with reversed ribbons.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory RibbonDiagramB
open CategoryTheory.Functor.LaxMonoidal (ε μ)
open CategoryTheory.Functor.OplaxMonoidal (η δ)

noncomputable section

namespace CGP.ReversedRibbons

/-- Bracketed rows of signed colours with opposite signs and replaced colours. -/
def turnRow {C : Type u} {D : Type u'} (c : C → D) :
    FreeMonoidalCategory (C × Bool) ⥤ FreeMonoidalCategory (D × Bool) :=
  FreeMonoidalCategory.project fun a => FreeMonoidalCategory.of (c a.1, !a.2)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

section Duals

variable (F : C ⥤ D) [F.Monoidal] {V : C} {X Y : D} [ExactPairing X Y] (i : F.obj V ≅ X)

/-- The image of the dual of an object is a dual of its image. -/
def dualIso : F.obj Vᘁ ≅ Y :=
  rightDualIso (Functor.Monoidal.mapExactPairing F V Vᘁ) (exactPairingCongrLeft i)

/-- The image of a coevaluation. -/
theorem map_coevaluation_comp :
    F.map (η_ V Vᘁ) ≫ δ F V Vᘁ ≫ (i.hom ⊗ₘ (dualIso F i).hom) = η F ≫ η_ X Y := by
  have h : (ε F ≫ F.map (η_ V Vᘁ) ≫ δ F V Vᘁ) ≫ F.obj V ◁ (dualIso F i).hom =
      η_ X Y ≫ i.inv ▷ Y :=
    ExactPairing.coevaluation_whiskerLeft_rightDualIso_hom
      (Functor.Monoidal.mapExactPairing F V Vᘁ) (exactPairingCongrLeft i)
  have h' := congrArg (fun f => η F ≫ f ≫ i.hom ▷ Y) h
  simp only [Category.assoc, Functor.Monoidal.η_ε_assoc] at h'
  rw [MonoidalCategory.tensorHom_def', h', ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Category.comp_id]

/-- The image of an evaluation. -/
theorem map_evaluation_comp :
    F.map (ε_ V Vᘁ) ≫ η F = (δ F Vᘁ V ≫ ((dualIso F i).hom ⊗ₘ i.hom)) ≫ ε_ X Y := by
  have h : (dualIso F i).hom ▷ F.obj V ≫ Y ◁ i.hom ≫ ε_ X Y =
      μ F Vᘁ V ≫ F.map (ε_ V Vᘁ) ≫ η F :=
    ExactPairing.rightDualIso_hom_whiskerRight_evaluation
      (Functor.Monoidal.mapExactPairing F V Vᘁ) (exactPairingCongrLeft i)
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, h]
  simp

end Duals

variable [RightRigidCategory D] [BraidedCategory D] {θD : 𝟭 D ≅ 𝟭 D}
  (hθD : TensorCat.IsRibbon θD)

section Monoidal

variable (F : C ⥤ D) [F.Monoidal] {c : C → D} (ι : ∀ V, F.obj V ≅ (c V)ᘁ)

/-- The image of the object of a signed colour is the object of the replaced colour with the
opposite sign. -/
def signedIso : ∀ a : C × Bool, F.obj (signedObj a) ≅ signedObj (c a.1, !a.2)
  | (V, true) => ι V
  | (V, false) => @dualIso C _ _ _ D _ _ F _ V (c V)ᘁ (c V)
      (objDualRowPairing hθD (FreeMonoidalCategory.of (c V, false))) (ι V)

/-- The image of the object of a row is the object of the turned row. -/
def rowIso : ∀ X : FreeMonoidalCategory (C × Bool),
    F.obj (RibbonDiagramB.obj X) ≅ RibbonDiagramB.obj ((turnRow c).obj X)
  | .of a => signedIso hθD F ι a
  | .unit => (Functor.Monoidal.εIso F).symm
  | .tensor X Y => (Functor.Monoidal.μIso F _ _).symm ≪≫ (rowIso X ⊗ᵢ rowIso Y)

/-- The comparison of the objects of rows is natural for products of rebracketings. -/
theorem map_project_tensorHom_comp_rowIso {W X Y Z : FreeMonoidalCategory (C × Bool)} (f : W ⟶ Y)
    (g : X ⟶ Z)
    (hf : F.map ((FreeMonoidalCategory.project signedObj).map f) ≫ (rowIso hθD F ι Y).hom =
      (rowIso hθD F ι W).hom ≫ (FreeMonoidalCategory.project signedObj).map ((turnRow c).map f))
    (hg : F.map ((FreeMonoidalCategory.project signedObj).map g) ≫ (rowIso hθD F ι Z).hom =
      (rowIso hθD F ι X).hom ≫ (FreeMonoidalCategory.project signedObj).map ((turnRow c).map g)) :
    F.map ((FreeMonoidalCategory.project signedObj).map (f ⊗ₘ g)) ≫
        (rowIso hθD F ι (Y.tensor Z)).hom =
      (rowIso hθD F ι (W.tensor X)).hom ≫
        (FreeMonoidalCategory.project signedObj).map ((turnRow c).map (f ⊗ₘ g)) := by
  have h := map_tensorHom_comp F hf hg
  have e := congrArg (FreeMonoidalCategory.project signedObj).map
    (Subsingleton.elim ((turnRow c).map (f ⊗ₘ g)) ((turnRow c).map f ⊗ₘ (turnRow c).map g))
  exact (congrArg (F.map · ≫ (rowIso hθD F ι (Y.tensor Z)).hom) (project_map_tensorHom f g)).trans
    (h.trans (congrArg ((rowIso hθD F ι (W.tensor X)).hom ≫ ·)
      (e.trans (project_map_tensorHom _ _)).symm))

/-- The comparison of the objects of rows is natural for rebracketings. -/
theorem map_project_comp_rowIso {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    F.map ((FreeMonoidalCategory.project signedObj).map s) ≫ (rowIso hθD F ι Y).hom =
      (rowIso hθD F ι X).hom ≫
        (FreeMonoidalCategory.project signedObj).map ((turnRow c).map s) := by
  have hid (X : FreeMonoidalCategory (C × Bool)) :
      F.map ((FreeMonoidalCategory.project signedObj).map (𝟙 X)) ≫ (rowIso hθD F ι X).hom =
        (rowIso hθD F ι X).hom ≫
          (FreeMonoidalCategory.project signedObj).map ((turnRow c).map (𝟙 X)) :=
    (congrArg (· ≫ (rowIso hθD F ι X).hom) (F.map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  induction s using Quotient.inductionOn with
  | _ s =>
    induction s with
    | id X => exact hid X
    | α_hom X Y Z => exact map_associator_comp F _ _ _
    | α_inv X Y Z => exact map_inv_comp F (α_ _ _ _) (α_ _ _ _) _ _ (map_associator_comp F _ _ _)
    | l_hom X => exact map_leftUnitor_comp F _
    | l_inv X => exact map_inv_comp F (λ_ _) (λ_ _) _ _ (map_leftUnitor_comp F _)
    | ρ_hom X => exact map_rightUnitor_comp F _
    | ρ_inv X => exact map_inv_comp F (ρ_ _) (ρ_ _) _ _ (map_rightUnitor_comp F _)
    | @comp X Y Z f g hf hg =>
      change F.map ((FreeMonoidalCategory.project signedObj).map
          ((⟦f⟧ : X ⟶ Y) ≫ (⟦g⟧ : Y ⟶ Z))) ≫ (rowIso hθD F ι Z).hom =
        (rowIso hθD F ι X).hom ≫ (FreeMonoidalCategory.project signedObj).map ((turnRow c).map
          ((⟦f⟧ : X ⟶ Y) ≫ (⟦g⟧ : Y ⟶ Z)))
      simp only [Functor.map_comp]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans (Category.assoc _ _ _))))
    | @whiskerLeft X Y Z f hf =>
      have h := map_project_tensorHom_comp_rowIso hθD F ι (𝟙 X) (⟦f⟧ : Y ⟶ Z) (hid X) hf
      rwa [id_tensorHom] at h
    | @whiskerRight X Y f Z hf =>
      have h := map_project_tensorHom_comp_rowIso hθD F ι (⟦f⟧ : X ⟶ Y) (𝟙 Z) hf (hid Z)
      rwa [tensorHom_id] at h
    | @tensor W X Y Z f g hf hg => exact map_project_tensorHom_comp_rowIso hθD F ι ⟦f⟧ ⟦g⟧ hf hg

/-- An expression in elementary graphs with all ribbons reversed and their colours replaced. -/
def turnExpr : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y →
    RibbonDiagramB D ((turnRow c).obj X) ((turnRow c).obj Y)
  | _, _, .id X => .id ((turnRow c).obj X)
  | _, _, .comp f g => (turnExpr f).comp (turnExpr g)
  | _, _, .tensor f g => (turnExpr f).tensor (turnExpr g)
  | _, _, .struct s => .struct ((turnRow c).map s)
  | _, _, .crossing X Y => .crossing ((turnRow c).obj X) ((turnRow c).obj Y)
  | _, _, .crossingInv X Y => .crossingInv ((turnRow c).obj X) ((turnRow c).obj Y)
  | _, _, .twist X => .twist ((turnRow c).obj X)
  | _, _, .twistInv X => .twistInv ((turnRow c).obj X)
  | _, _, .cup V => nestedCup (FreeMonoidalCategory.of (c V, false))
  | _, _, .cap V => nestedCap (FreeMonoidalCategory.of (c V, false))
  | _, _, .coupon X Y f => .coupon ((turnRow c).obj X) ((turnRow c).obj Y)
      ((rowIso hθD F ι X).inv ≫ F.map f ≫ (rowIso hθD F ι Y).hom)

/-- The closure of an expression between ends `(V, +)` turns into the closure of the turned
expression. -/
theorem turnExpr_closure {V : C} (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
    (FreeMonoidalCategory.of (V, true))) :
    turnExpr hθD F ι (closure T) =
      closure (X := FreeMonoidalCategory.of (c V, false)) (turnExpr hθD F ι T) := rfl

end Monoidal

variable [BraidedCategory C] (F : C ⥤ D) [F.Braided] {θ : 𝟭 C ≅ 𝟭 C} {c : C → D}
  (ι : ∀ V, F.obj V ≅ (c V)ᘁ)

/-- **The value of an expression with reversed ribbons** is the image of the value of the
expression, for a braided functor that respects the twists. -/
theorem map_eval_comp_rowIso (hθ : ∀ V, F.map (θ.hom.app V) = θD.hom.app (F.obj V))
    {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) :
    F.map (RibbonDiagramB.eval θ f) ≫ (rowIso hθD F ι Y).hom =
      (rowIso hθD F ι X).hom ≫ RibbonDiagramB.eval θD (turnExpr hθD F ι f) := by
  induction f with
  | id X =>
    exact (congrArg (· ≫ (rowIso hθD F ι X).hom) (F.map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  | comp f g hf hg =>
    exact (congrArg (· ≫ _) (F.map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hg).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hf).trans (Category.assoc _ _ _)))))
  | tensor f g hf hg => exact map_tensorHom_comp F hf hg
  | struct s => exact map_project_comp_rowIso hθD F ι s
  | crossing X Y => exact map_braiding_comp F _ _
  | crossingInv X Y =>
    exact map_inv_comp F (β_ _ _) (β_ _ _) (rowIso hθD F ι (X.tensor Y)).hom
      (rowIso hθD F ι (Y.tensor X)).hom (map_braiding_comp F _ _)
  | twist X => exact map_twist_comp F hθ (rowIso hθD F ι X).hom
  | twistInv X => exact map_inv_comp F (θ.app _) (θD.app _) _ _ (map_twist_comp F hθ _)
  | cup V =>
    exact @map_coevaluation_comp C _ _ _ D _ _ F _ V (c V)ᘁ (c V)
      (objDualRowPairing hθD (FreeMonoidalCategory.of (c V, false))) (ι V)
  | cap V =>
    exact @map_evaluation_comp C _ _ _ D _ _ F _ V (c V)ᘁ (c V)
      (objDualRowPairing hθD (FreeMonoidalCategory.of (c V, false))) (ι V)
  | coupon X Y f =>
    change F.map f ≫ (rowIso hθD F ι Y).hom = (rowIso hθD F ι X).hom ≫ (rowIso hθD F ι X).inv ≫
      F.map f ≫ (rowIso hθD F ι Y).hom
    rw [Iso.hom_inv_id_assoc]

end CGP.ReversedRibbons
