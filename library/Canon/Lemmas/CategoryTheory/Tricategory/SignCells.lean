import Canon.CategoryTheory.Bicategory.Free.Quiver
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.Lemmas.DefectTQFT.Gray.Builder.Pasting

/-!
# A 2-category of signs

One object, two 1-cells and two 2-cells between any two 1-cells; all composites are sums mod 2. Each
1-cell is its own dual in two ways, which differ in the evaluation of the nontrivial 1-cell.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.SignCells

/-- The object of the 2-category of signs. -/
inductive Cells : Type
  | pt

/-- The 1-cells are the elements of `Bool`, with the elements of `Bool` as 2-cells. -/
local instance homCat : Category.{0} Bool where
  Hom _ _ := Bool
  id _ := false
  comp := xor
  id_comp f := Bool.false_xor f
  comp_id f := Bool.xor_false f
  assoc f g h := Bool.xor_assoc f g h

instance : Bicategory.{0, 0} Cells where
  Hom _ _ := Bool
  id _ := false
  comp := xor
  homCategory _ _ := homCat
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := ⟨false, false, rfl, rfl⟩
  leftUnitor _ := ⟨false, false, rfl, rfl⟩
  rightUnitor _ := ⟨false, false, rfl, rfl⟩
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft := by rintro _ _ _ _ (_ | _) <;> rfl
  comp_whiskerLeft := by rintro _ _ _ _ _ _ _ _ (_ | _) <;> rfl
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id := by rintro _ _ _ _ (_ | _) <;> rfl
  whiskerRight_comp := by rintro _ _ _ _ _ _ (_ | _) _ _ <;> rfl
  whisker_assoc := by rintro _ _ _ _ _ _ _ (_ | _) _ <;> rfl
  whisker_exchange := by rintro _ _ _ _ _ _ _ (_ | _) (_ | _) <;> rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

variable {a b : Cells}

theorem iso_eq {f g : a ⟶ b} (h : f = g) (e : f ≅ g) (he : e.hom = false) : e = eqToIso h := by
  subst h; exact Iso.ext he

instance : Bicategory.Strict Cells where
  id_comp f := Bool.false_xor f
  comp_id f := Bool.xor_false f
  assoc f g h := Bool.xor_assoc f g h
  leftUnitor_eqToIso _ := iso_eq _ _ rfl
  rightUnitor_eqToIso _ := iso_eq _ _ rfl
  associator_eqToIso _ _ _ := iso_eq _ _ rfl

/-- Addition of signs. -/
def add : Cells × Cells ⥤ᵖ Cells where
  obj _ := .pt
  map f := xor f.1 f.2
  map₂ η := xor η.1 η.2
  mapId _ := ⟨false, false, rfl, rfl⟩
  mapComp _ _ := ⟨false, false, rfl, rfl⟩
  map₂_id _ := rfl
  map₂_comp := by rintro _ _ _ _ _ ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> rfl
  map₂_whisker_left := by rintro _ _ _ _ _ _ ⟨_ | _, _ | _⟩ <;> rfl
  map₂_whisker_right := by rintro _ _ _ _ _ ⟨_ | _, _ | _⟩ _ <;> rfl
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

theorem add_isCubical : add.IsCubical :=
  ⟨fun _ => ⟨rfl, iso_eq _ _ rfl⟩,
    fun f g h => ⟨by cases f <;> cases g <;> cases h <;> rfl, iso_eq _ _ rfl⟩,
    fun f g h => ⟨by cases f <;> cases g <;> cases h <;> rfl, iso_eq _ _ rfl⟩⟩

theorem zero_add : (Bicategory.Prod.sectR Cells.pt Cells).toPseudofunctor.comp add =
    Pseudofunctor.id Cells :=
  DefectTQFT.Pasting.pseudofunctor_ext (fun _ => rfl) (fun f => heq_of_eq (Bool.false_xor f))
    (fun η => heq_of_eq (Bool.false_xor η)) (fun _ => .rfl) (fun _ _ => .rfl)

theorem add_zero : (Bicategory.Prod.sectL Cells Cells.pt).toPseudofunctor.comp add =
    Pseudofunctor.id Cells :=
  DefectTQFT.Pasting.pseudofunctor_ext (fun _ => rfl) (fun f => heq_of_eq (Bool.xor_false f))
    (fun η => heq_of_eq (Bool.xor_false η)) (fun _ => .rfl) (fun _ _ => .rfl)

theorem add_assoc : (add.prod (Pseudofunctor.id Cells)).comp add =
    (Bicategory.Prod.reassoc Cells Cells Cells).toPseudofunctor.comp
      (((Pseudofunctor.id Cells).prod add).comp add) :=
  DefectTQFT.Pasting.pseudofunctor_ext (fun _ => rfl)
    (fun _ => heq_of_eq (Bool.xor_assoc _ _ _)) (fun _ => heq_of_eq (Bool.xor_assoc _ _ _))
    (fun _ => .rfl) (fun _ _ => .rfl)

/-- Each 1-cell is its own dual. The evaluation and the coevaluation of the nontrivial 1-cell are
the sign `l`. -/
def pivotal (l : Bool) : StrictPivotal Cells where
  dual f := f
  adj f :=
    { unit := (l && f : Bool)
      counit := (l && f : Bool)
      left_triangle := by cases l <;> cases f <;> rfl
      right_triangle := by cases l <;> cases f <;> rfl }
  dual_id _ := rfl
  dual_comp f g := Bool.xor_comm f g
  dualCompIso_eq f g := iso_eq _ _ (by cases l <;> cases f <;> cases g <;> rfl)
  dualIdIso_eq _ := iso_eq _ _ (by cases l <;> rfl)
  dual_dual _ := rfl
  mate_mate {_ _ f g} η := by cases l <;> cases f <;> cases g <;> cases η <;> rfl

end CategoryTheory.SignCells
