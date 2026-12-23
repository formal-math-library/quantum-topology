import Canon.Bridge.Proofs.CGP.SlicedInterpretation
import Canon.Lemmas.RibbonDiagram.RowSlides

/-!
# Rebracketings of rows among the classes of ribbon diagrams

The product of the centre points of a row is its boundary. So a rebracketing of the products of
centre points in the monoidal category of classes of ribbon diagrams is the slide between the
boundaries of the rows.

## Main definitions and results

* `RibbonDiagramB.OtherBridge.rowEq`: the product of the centre points is the boundary.
* `RibbonDiagramB.OtherBridge.project_map_comp_rowEq`: rebracketings are slides.
-/

universe w v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace RibbonDiagramB.OtherBridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (k : Type w)
  [CommRing k]

attribute [local instance] RibbonCat.monoidalCategory

/-- The centre point of a signed colour as an object of the category of classes of diagrams. -/
abbrev pointObject (a : C × Bool) : RibbonCat k C := RibbonDiagramB.point a

/-- The product of the centre points of a row is its boundary. -/
theorem project_obj_eq_boundary : ∀ X : FreeMonoidalCategory (C × Bool),
    (FreeMonoidalCategory.project (pointObject k)).obj X = boundaryObject k X
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ (fun A B : RibbonCat k C => A ⊗ B) (project_obj_eq_boundary X)
      (project_obj_eq_boundary Y)

/-- The identification of the product of the centre points of a row with its boundary. -/
abbrev rowEq (X : FreeMonoidalCategory (C × Bool)) :
    (FreeMonoidalCategory.project (pointObject k)).obj X ≅ boundaryObject k X :=
  eqToIso (project_obj_eq_boundary k X)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The tensor product of two identifications of equal objects is one. -/
theorem tensorHom_eqToHom {D : Type*} [Category D] [MonoidalCategory D] {A A' B B' : D}
    (h : A = A') (h' : B = B') :
    eqToHom h ⊗ₘ eqToHom h' = eqToHom (congrArg₂ (fun U W : D => U ⊗ W) h h') := by
  subst h h'
  exact id_tensorHom_id _ _

/-- The identification of a juxtaposed row. -/
theorem rowEq_tensor (X Y : FreeMonoidalCategory (C × Bool)) :
    (rowEq k (X.tensor Y)).hom = (rowEq k X).hom ⊗ₘ (rowEq k Y).hom :=
  (tensorHom_eqToHom (project_obj_eq_boundary k X) (project_obj_eq_boundary k Y)).symm

/-- The identification of three rows bracketed to the left. -/
theorem rowEq_left (X Y Z : FreeMonoidalCategory (C × Bool)) :
    (rowEq k ((X.tensor Y).tensor Z)).hom =
      ((rowEq k X).hom ⊗ₘ (rowEq k Y).hom) ⊗ₘ (rowEq k Z).hom :=
  (rowEq_tensor k (X.tensor Y) Z).trans (congrArg (· ⊗ₘ _) (rowEq_tensor k X Y))

/-- The identification of three rows bracketed to the right. -/
theorem rowEq_right (X Y Z : FreeMonoidalCategory (C × Bool)) :
    (rowEq k (X.tensor (Y.tensor Z))).hom =
      (rowEq k X).hom ⊗ₘ ((rowEq k Y).hom ⊗ₘ (rowEq k Z).hom) :=
  (rowEq_tensor k X (Y.tensor Z)).trans (congrArg (_ ⊗ₘ ·) (rowEq_tensor k Y Z))

/-- A square of identifications round a tensor product with an unchanged factor on the left. -/
theorem whiskerLeft_comp_slide {W Y Z : FreeMonoidalCategory (C × Bool)}
    {m : (FreeMonoidalCategory.project (pointObject k)).obj Y ⟶
      (FreeMonoidalCategory.project (pointObject k)).obj Z} (h : ends Y = ends Z)
    (hm : m ≫ (rowEq k Z).hom = (rowEq k Y).hom ≫ slide k h) :
    ((FreeMonoidalCategory.project (pointObject k)).obj W ◁ m) ≫
        ((rowEq k W).hom ⊗ₘ (rowEq k Z).hom) =
      ((rowEq k W).hom ⊗ₘ (rowEq k Y).hom) ≫ (slide k (rfl : ends W = ends W) ⊗ₘ slide k h) := by
  rw [slide_self, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hm,
    Category.id_comp, Category.comp_id]

/-- A square of identifications round a tensor product with an unchanged factor on the right. -/
theorem whiskerRight_comp_slide {W Y Z : FreeMonoidalCategory (C × Bool)}
    {m : (FreeMonoidalCategory.project (pointObject k)).obj Y ⟶
      (FreeMonoidalCategory.project (pointObject k)).obj Z} (h : ends Y = ends Z)
    (hm : m ≫ (rowEq k Z).hom = (rowEq k Y).hom ≫ slide k h) :
    (m ▷ (FreeMonoidalCategory.project (pointObject k)).obj W) ≫
        ((rowEq k Z).hom ⊗ₘ (rowEq k W).hom) =
      ((rowEq k Y).hom ⊗ₘ (rowEq k W).hom) ≫ (slide k h ⊗ₘ slide k (rfl : ends W = ends W)) := by
  rw [slide_self, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hm,
    Category.id_comp, Category.comp_id]

/-- A rebracketing of the products of centre points is the slide. -/
theorem project_map_comp_rowEq {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    (FreeMonoidalCategory.project (pointObject k)).map s ≫ (rowEq k Y).hom =
      (rowEq k X).hom ≫ slide k (ends_eq_of_hom s) := by
  induction s using FreeMonoidalCategory.Hom.inductionOn with
  | id X =>
    refine ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ X)).trans
      (Category.id_comp _)).trans ?_
    exact ((congrArg (_ ≫ ·) (slide_self k X)).trans (Category.comp_id _)).symm
  | α_hom X Y Z =>
    refine (congrArg ((α_ _ _ _).hom ≫ ·) (rowEq_right k X Y Z)).trans ?_
    refine (associator_naturality _ _ _).symm.trans ?_
    exact congrArg₂ (· ≫ ·) (rowEq_left k X Y Z).symm (associator_eq_slide k X Y Z)
  | α_inv X Y Z =>
    refine (congrArg ((α_ _ _ _).inv ≫ ·) (rowEq_left k X Y Z)).trans ?_
    refine (associator_inv_naturality _ _ _).symm.trans ?_
    exact congrArg₂ (· ≫ ·) (rowEq_right k X Y Z).symm (inv_eq_slide k (X := (X.tensor Y).tensor Z)
      (Y := X.tensor (Y.tensor Z)) (α_ _ _ _) _ (associator_eq_slide k X Y Z))
  | l_hom X =>
    refine (leftUnitor_naturality _).symm.trans ?_
    exact congrArg₂ (· ≫ ·) ((id_tensorHom _ _).symm.trans (rowEq_tensor k .unit X).symm)
      (leftUnitor_eq_slide k X)
  | l_inv X =>
    refine Eq.trans (congrArg ((λ_ _).inv ≫ ·)
      ((rowEq_tensor k .unit X).trans (id_tensorHom _ _))) ?_
    refine (leftUnitor_inv_naturality _).symm.trans ?_
    exact congrArg (_ ≫ ·) (inv_eq_slide k (X := FreeMonoidalCategory.unit.tensor X) (Y := X)
      (λ_ _) _ (leftUnitor_eq_slide k X))
  | ρ_hom X =>
    refine (rightUnitor_naturality _).symm.trans ?_
    exact congrArg₂ (· ≫ ·) ((tensorHom_id _ _).symm.trans (rowEq_tensor k X .unit).symm)
      (rightUnitor_eq_slide k X)
  | ρ_inv X =>
    refine Eq.trans (congrArg ((ρ_ _).inv ≫ ·)
      ((rowEq_tensor k X .unit).trans (tensorHom_id _ _))) ?_
    refine (rightUnitor_inv_naturality _).symm.trans ?_
    exact congrArg (_ ≫ ·) (inv_eq_slide k (X := X.tensor FreeMonoidalCategory.unit) (Y := X)
      (ρ_ _) _ (rightUnitor_eq_slide k X))
  | comp a b ha hb =>
    refine (congrArg (· ≫ _) (Functor.map_comp _ a b)).trans ?_
    rw [Category.assoc, hb, reassoc_of% ha, slide_comp]
  | @whiskerLeft W Y Z a ha =>
    have h := (whiskerLeft_comp_slide k (W := W) (ends_eq_of_hom a) ha).trans
      (congrArg₂ (· ≫ ·) (rowEq_tensor k W Y).symm (slide_tensor k _ _))
    refine Eq.trans ?_ h
    exact congrArg₂ (· ≫ ·) (project_map_whiskerLeft _ W a) (rowEq_tensor k W Z)
  | @whiskerRight Y Z a W ha =>
    have h := (whiskerRight_comp_slide k (W := W) (ends_eq_of_hom a) ha).trans
      (congrArg₂ (· ≫ ·) (rowEq_tensor k Y W).symm (slide_tensor k _ _))
    refine Eq.trans ?_ h
    exact congrArg₂ (· ≫ ·) (project_map_whiskerRight _ a W) (rowEq_tensor k Z W)

end RibbonDiagramB.OtherBridge

end
