/-
A ribbon category whose objects are rows of signed marks.
-/
import Canon.Other.Proofs.Category.Ribbon
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Canon.RibbonDiagram.Figure

/-!
# Rows of marks as a ribbon category

Rows of signed marks, with the natural numbers as the morphisms between any two rows, form a
ribbon category in which an object is its list of entries.  It serves to number the ribbons and
coupons of a graph along isotopies.

## Main definitions

* `Export.MarkRow`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Export

universe u

/-- Rows of signed marks. -/
@[ext] structure MarkRow (P : Type u) where
  /-- The entries. -/
  ends : List (P × Bool)

variable {P : Type u}

/-- The morphisms between any two rows are the natural numbers, composed by addition. -/
instance : Category (MarkRow P) where
  Hom _ _ := ULift.{u} ℕ
  id _ := ⟨0⟩
  comp f g := ⟨f.down + g.down⟩
  id_comp _f := ULift.ext _ _ (Nat.zero_add _)
  comp_id _f := ULift.ext _ _ (Nat.add_zero _)
  assoc _f _g _h := ULift.ext _ _ (Nat.add_assoc _ _ _)

/-- Morphisms of rows are equal when their weights are. -/
theorem MarkRow.hom_ext {X Y : MarkRow P} {f g : X ⟶ Y} (h : f.down = g.down) : f = g :=
  ULift.ext _ _ h

/-- The weight of a composite is the sum of the weights. -/
@[simp] theorem MarkRow.comp_down {X Y Z : MarkRow P} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).down = f.down + g.down := rfl

/-- An identity has weight zero. -/
@[simp] theorem MarkRow.id_down (X : MarkRow P) : (𝟙 X : X ⟶ X).down = 0 := rfl

/-- The isomorphism of weight zero between two rows. -/
def MarkRow.iso (X Y : MarkRow P) : X ≅ Y := ⟨⟨0⟩, ⟨0⟩, rfl, rfl⟩

/-- Rows are tensored by concatenation, with weights added. -/
instance : MonoidalCategoryStruct (MarkRow P) where
  tensorObj X Y := ⟨X.ends ++ Y.ends⟩
  whiskerLeft _ _ _ f := ⟨f.down⟩
  whiskerRight f _ := ⟨f.down⟩
  tensorHom f g := ⟨f.down + g.down⟩
  tensorUnit := ⟨[]⟩
  associator _ _ _ := MarkRow.iso _ _
  leftUnitor _ := MarkRow.iso _ _
  rightUnitor _ := MarkRow.iso _ _

/-- Whiskering on the left keeps the weight. -/
@[simp] theorem MarkRow.whiskerLeft_down (X : MarkRow P) {Y Z : MarkRow P} (f : Y ⟶ Z) :
    (X ◁ f).down = f.down := rfl
/-- Whiskering on the right keeps the weight. -/
@[simp] theorem MarkRow.whiskerRight_down {Y Z : MarkRow P} (f : Y ⟶ Z) (X : MarkRow P) :
    (f ▷ X).down = f.down := rfl
/-- The weight of a tensor product is the sum of the weights. -/
@[simp] theorem MarkRow.tensorHom_down {X Y X' Y' : MarkRow P} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g).down = f.down + g.down := rfl
/-- The isomorphism between two rows has weight zero. -/
@[simp] theorem MarkRow.iso_hom (X Y : MarkRow P) : (MarkRow.iso X Y).hom.down = 0 := rfl
/-- The inverse of the isomorphism between two rows has weight zero. -/
@[simp] theorem MarkRow.iso_inv (X Y : MarkRow P) : (MarkRow.iso X Y).inv.down = 0 := rfl
/-- The associator has weight zero. -/
@[simp] theorem MarkRow.associator_hom (X Y Z : MarkRow P) : (α_ X Y Z).hom.down = 0 := rfl
/-- The inverse associator has weight zero. -/
@[simp] theorem MarkRow.associator_inv (X Y Z : MarkRow P) : (α_ X Y Z).inv.down = 0 := rfl
/-- The left unitor has weight zero. -/
@[simp] theorem MarkRow.leftUnitor_hom (X : MarkRow P) : (λ_ X).hom.down = 0 := rfl
/-- The right unitor has weight zero. -/
@[simp] theorem MarkRow.rightUnitor_hom (X : MarkRow P) : (ρ_ X).hom.down = 0 := rfl
/-- The inverse left unitor has weight zero. -/
@[simp] theorem MarkRow.leftUnitor_inv (X : MarkRow P) : (λ_ X).inv.down = 0 := rfl
/-- The inverse right unitor has weight zero. -/
@[simp] theorem MarkRow.rightUnitor_inv (X : MarkRow P) : (ρ_ X).inv.down = 0 := rfl

/-- The rows form a monoidal category. -/
instance : MonoidalCategory (MarkRow P) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun _ _ => MarkRow.hom_ext rfl)
  (tensorHom_comp_tensorHom := fun _ _ _ _ => MarkRow.hom_ext (by simp; omega))
  (id_tensorHom := fun _ {_ _} _ => MarkRow.hom_ext (by simp))
  (tensorHom_id := fun _ _ => MarkRow.hom_ext (by simp))
  (associator_naturality := fun _ _ _ => MarkRow.hom_ext (by simp; omega))
  (leftUnitor_naturality := fun _ => MarkRow.hom_ext (by simp))
  (rightUnitor_naturality := fun _ => MarkRow.hom_ext (by simp))
  (pentagon := fun _ _ _ _ => MarkRow.hom_ext (by simp))
  (triangle := fun _ _ => MarkRow.hom_ext (by simp))

/-- The braiding of rows has weight zero. -/
instance : BraidedCategory (MarkRow P) where
  braiding X Y := MarkRow.iso _ _
  braiding_naturality_right _ _ _ _ := MarkRow.hom_ext (by simp)
  braiding_naturality_left _ _ := MarkRow.hom_ext (by simp)
  hexagon_forward _ _ _ := MarkRow.hom_ext (by simp)
  hexagon_reverse _ _ _ := MarkRow.hom_ext (by simp)

/-- The braiding has weight zero. -/
@[simp] theorem MarkRow.braiding_hom (X Y : MarkRow P) : (β_ X Y).hom.down = 0 := rfl

/-- The row read backwards with all signs turned. -/
def MarkRow.turn (X : MarkRow P) : MarkRow P := ⟨(X.ends.map fun a => (a.1, !a.2)).reverse⟩

/-- A row and the turned row are paired with weight zero. -/
instance MarkRow.pairing (X : MarkRow P) : ExactPairing X X.turn where
  coevaluation' := ⟨0⟩
  evaluation' := ⟨0⟩
  coevaluation_evaluation' := MarkRow.hom_ext (by simp)
  evaluation_coevaluation' := MarkRow.hom_ext (by simp)

/-- Every row has the turned row as right dual. -/
instance : RightRigidCategory (MarkRow P) where
  rightDual X := ⟨X.turn⟩

/-- The twist of a row is the identity. -/
instance : Canon.RibbonCategory (MarkRow P) where
  twist _ := Iso.refl _
  twist_naturality _ := MarkRow.hom_ext (by simp)
  twist_tensor _ _ := MarkRow.hom_ext (by simp)
  twist_rightDual X := MarkRow.hom_ext (by simp [rightAdjointMate])

/-- The object of a signed point is the row with that entry. -/
theorem MarkRow.signedObj_point (p : P) (d : Bool) :
    RibbonDiagramB.signedObj ((⟨[(p, true)]⟩ : MarkRow P), d) = ⟨[(p, d)]⟩ := by
  cases d <;> rfl

end Export
