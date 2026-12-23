import Canon.Bridge.Proofs.CGP.SlicedSlides
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.RowJoin

/-!
# Classes of the drawings of expressions

An expression in elementary graphs is read in the category of classes of ribbon diagrams over the
square by the crossings and full twists of that category and the drawings of cups, caps and
coupons.  What it stands for is then the class of every diagram that draws it.

## Main definitions and results

* `RibbonDiagramB.OtherBridge.classReading`: the reading.
* `RibbonDiagramB.OtherBridge.value_comp_rowEq`: its value is the class of the drawings.
* `RibbonDiagramB.OtherBridge.isomorphic_of_value_eq`: equal values give isomorphic drawings.
-/

universe w v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace RibbonGraphB.Block

/-- A crossing run backwards is the crossing back. -/
theorem cross_one_sub (h m m' : Block) (t : ℝ) : cross h m m' (1 - t) = cross h m' m t := by
  have h₁ := smoothStep_one_sub (a := 7 / 9) (b := 8 / 9) (by norm_num) t
  have h₂ := smoothStep_one_sub (a := 4 / 9) (b := 5 / 9) (by norm_num) t
  have h₃ := smoothStep_one_sub (a := 1 / 9) (b := 2 / 9) (by norm_num) t
  norm_num at h₁ h₂ h₃
  rw [cross, cross, slide3, slide3, h₁, h₂, h₃]
  module

end RibbonGraphB.Block

namespace RibbonDiagramB.OtherBridge

/-- Two squares one after the other make a square. -/
theorem comp_square {D : Type*} [Category D] {x y z x' y' z' : D} {a : x ⟶ y} {b : y ⟶ z}
    {f : x' ⟶ y'} {g : y' ⟶ z'} {h : x' ⟶ z'} {p : x ⟶ x'} {q : y ⟶ y'} {r : z ⟶ z'}
    (h₁ : a ≫ q = p ≫ f) (h₂ : b ≫ r = q ≫ g) (h₃ : f ≫ g = h) : (a ≫ b) ≫ r = p ≫ h := by
  rw [Category.assoc, h₂, reassoc_of% h₁, h₃]

/-- The tensor product of two squares is a square. -/
theorem tensor_square {D : Type*} [Category D] [MonoidalCategory D]
    {x y x' y' u w u' w' : D} {a : x ⟶ y} {b : u ⟶ w} {f : x' ⟶ y'} {g : u' ⟶ w'}
    {p : x ⟶ x'} {q : y ⟶ y'} {p' : u ⟶ u'} {q' : w ⟶ w'} (h₁ : a ≫ q = p ≫ f)
    (h₂ : b ≫ q' = p' ≫ g) : (a ⊗ₘ b) ≫ (q ⊗ₘ q') = (p ⊗ₘ p') ≫ (f ⊗ₘ g) := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁, h₂]

/-- A square with isomorphisms on two sides, read backwards. -/
theorem inv_square {D : Type*} [Category D] {x y x' y' : D} (a : x ≅ y) (b : x' ≅ y')
    {p : x ⟶ x'} {q : y ⟶ y'} (h : a.hom ≫ q = p ≫ b.hom) : a.inv ≫ p = q ≫ b.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← h, Iso.inv_hom_id_assoc]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : Type w) [CommRing k]

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory

/-- The class of a diagram between the boundaries of two rows, read between the products of their
centre points. -/
def rowClass {X Y : FreeMonoidalCategory (C × Bool)} (D : Diagram (boundary X) (boundary Y)) :
    (FreeMonoidalCategory.project (pointObject k)).obj X ⟶
      (FreeMonoidalCategory.project (pointObject k)).obj Y :=
  (rowEq k X).hom ≫
    (show boundaryObject k X ⟶ boundaryObject k Y from D.toHom k) ≫ (rowEq k Y).inv

/-- The reading of cups, caps and coupons by their drawings. -/
def classReading : Interpretation C (RibbonCat k C) where
  point := pointObject k
  twist A := (RibbonCat.twistIso k C).app A
  cup V := rowClass k (X := FreeMonoidalCategory.unit)
    (Y := (FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (V, false)))
    (isDrawn_cup V).choose
  cap V := rowClass k
    (X := (FreeMonoidalCategory.of (V, false)).tensor (FreeMonoidalCategory.of (V, true)))
    (Y := FreeMonoidalCategory.unit) (isDrawn_cap V).choose
  coupon X Y f := rowClass k (RibbonDiagramB.isDrawn (RibbonDiagramB.coupon X Y f)).choose

/-- The value of an expression is the class of every diagram that draws it. -/
theorem value_comp_rowEq {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y)
    {D : Diagram (boundary X) (boundary Y)} (hD : D.figure = T.figure) :
    (classReading k).value T ≫ (rowEq k Y).hom =
      (rowEq k X).hom ≫ (show boundaryObject k X ⟶ boundaryObject k Y from D.toHom k) := by
  have hfix : ∀ {U W : FreeMonoidalCategory (C × Bool)} (F G : Diagram (boundary U) (boundary W)),
      F.figure = G.figure → rowClass k F ≫ (rowEq k W).hom =
        (rowEq k U).hom ≫ (show boundaryObject k U ⟶ boundaryObject k W from G.toHom k) := by
    intro U W F G h
    rw [rowClass, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Diagram.toHom_eq_of_figure_eq k h.symm]
  induction T with
  | id X =>
    rw [Interpretation.value]
    refine (Category.id_comp _).trans (((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)).symm)
    exact (RibbonCat.idHom_eq k hD).symm
  | @comp X Y Z f g hf hg =>
    obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn f
    obtain ⟨G, hG⟩ := RibbonDiagramB.isDrawn g
    have hS : F.IsStack G D := by
      constructor <;> rw [hD, hF, hG] <;> rfl
    exact comp_square (hf hF) (hg hG) (RibbonCat.stackHom_toHom k hS)
  | @tensor X₁ Y₁ X₂ Y₂ f g hf hg =>
    obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn f
    obtain ⟨G, hG⟩ := RibbonDiagramB.isDrawn g
    have hT : F.IsTensor G D := by
      show D.figure = _
      rw [hD, hF, hG]
      rfl
    refine (congrArg (_ ≫ ·) (rowEq_tensor k Y₁ Y₂)).trans
      ((tensor_square (hf hF) (hg hG)).trans ?_)
    exact congrArg₂ (· ≫ ·) (rowEq_tensor k X₁ X₂).symm (RibbonCat.tensorHom_toHom k hT)
  | @struct X Y s =>
    exact (project_map_comp_rowEq k s).trans (congrArg (_ ≫ ·) (toHom_struct k s hD).symm)
  | crossing X Y =>
    refine (congrArg (_ ≫ ·) (rowEq_tensor k Y X)).trans ?_
    refine (BraidedCategory.braiding_naturality _ _).symm.trans ?_
    exact congrArg₂ (· ≫ ·) (rowEq_tensor k X Y).symm (RibbonCat.braidHom_eq k _ _ hD)
  | crossingInv X Y =>
    refine (congrArg (_ ≫ ·) (rowEq_tensor k X Y)).trans ?_
    refine (inv_square (β_ _ _) (β_ (boundaryObject k X) (boundaryObject k Y))
      (BraidedCategory.braiding_naturality (rowEq k X).hom (rowEq k Y).hom).symm).trans ?_
    have e : (β_ (boundaryObject k X) (boundaryObject k Y)).inv =
        (show boundaryObject k (Y.tensor X) ⟶ boundaryObject k (X.tensor Y) from D.toHom k) := by
      show RibbonCat.braidInvHom k (boundary X) (boundary Y) = D.toHom k
      refine RibbonCat.pathHom_eq k _ _ _ (hD.trans ?_)
      rw [iSup_fin_two, sup_comm]
      exact congrArg₂ (· ⊔ ·)
        (congrArg _ (funext fun t => (Block.cross_one_sub Block.back Block.rHalf Block.lHalf t).symm))
        (congrArg _ (funext fun t => (Block.cross_one_sub Block.front Block.lHalf Block.rHalf t).symm))
    exact congrArg₂ (· ≫ ·) (rowEq_tensor k Y X).symm e
  | twist X =>
    refine ((RibbonCat.twistIso k C).hom.naturality (rowEq k X).hom).symm.trans ?_
    exact congrArg (_ ≫ ·) (RibbonCat.twistHom_eq k _ hD)
  | twistInv X =>
    refine ((RibbonCat.twistIso k C).inv.naturality (rowEq k X).hom).symm.trans ?_
    refine congrArg (_ ≫ ·) ?_
    show RibbonCat.twistInvHom k (boundary X) = D.toHom k
    exact RibbonCat.pathHom_eq k _ _ _ (hD.trans iSup_const.symm)
  | cup V => exact hfix _ _ ((isDrawn_cup V).choose_spec.trans hD.symm)
  | cap V => exact hfix _ _ ((isDrawn_cap V).choose_spec.trans hD.symm)
  | coupon X Y f =>
    exact hfix _ _ ((RibbonDiagramB.isDrawn (RibbonDiagramB.coupon X Y f)).choose_spec.trans hD.symm)

/-- Expressions with equal values are drawn by isomorphic diagrams. -/
theorem isomorphic_of_value_eq {X Y : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X Y} (h : (classReading ℤ).value T = (classReading ℤ).value T')
    {D D' : Diagram (boundary X) (boundary Y)} (hD : D.figure = T.figure)
    (hD' : D'.figure = T'.figure) : D.Isomorphic D' := by
  refine RibbonCat.isomorphic_of_toHom_eq ?_
  have e := (value_comp_rowEq ℤ T hD).symm.trans
    ((congrArg (· ≫ _) h).trans (value_comp_rowEq ℤ T' hD'))
  exact (cancel_epi (rowEq ℤ X).hom).1 e

end RibbonDiagramB.OtherBridge

end
