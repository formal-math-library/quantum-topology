/-
The invertible 2-cells of an identity as the 2-cells of a delooping.
-/
import Canon.Lemmas.Bicategory.DiscDeloop

/-!
# The loops at an object of a bicategory

The invertible 2-cells of the identity of an object `a` form an abelian group `Loops a`.  The
bicategory with one object, one 1-cell and these 2-cells maps to the given bicategory.
-/

universe w v u

open CategoryTheory Bicategory DiscDeloop

namespace ComplementaryLemmas.UnitHomomorphism

variable {B : Type u} [Bicategory.{w, v} B]

/-- The invertible 2-cells from the identity of `a` to itself. -/
def Loops (a : B) : Type w :=
  𝟙 a ≅ 𝟙 a

/-- Two 2-cells of an identity commute. -/
theorem comp_comm_of_id {a : B} (η θ : 𝟙 a ⟶ 𝟙 a) : η ≫ θ = θ ≫ η := by
  have h := whisker_exchange η θ
  rw [id_whiskerLeft, whiskerRight_id, unitors_equal, unitors_inv_equal] at h
  simpa using h.symm

instance (a : B) : Add (Loops a) :=
  ⟨Iso.trans⟩

instance (a : B) : Zero (Loops a) :=
  ⟨Iso.refl (𝟙 a)⟩

instance (a : B) : Neg (Loops a) :=
  ⟨Iso.symm⟩

instance (a : B) : AddCommGroup (Loops a) where
  add_assoc f g h := Iso.trans_assoc f g h
  zero_add f := Iso.refl_trans f
  add_zero f := Iso.trans_refl f
  neg_add_cancel f := Iso.symm_self_id f
  add_comm f g := Iso.ext (comp_comm_of_id f.hom g.hom)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The homomorphism to a bicategory from the delooping of the loops at an object. -/
def loopFunctor (a : B) : DiscDeloop PUnit.{1} (Loops a) ⥤ᵖ B where
  obj _ := a
  map _ := 𝟙 a
  map₂ η := Iso.hom (val (Loops a) η)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ (𝟙 a)).symm
  map₂_whisker_left _ _ _ _ := by
    rw [val_whiskerLeft]
    simp
  map₂_whisker_right _ _ := by
    rw [val_whiskerRight]
    simp [unitors_equal, unitors_inv_equal]
  map₂_associator _ _ _ := by
    rw [val_associator_hom]
    change 𝟙 _ = _
    simp [unitors_inv_equal]
  map₂_left_unitor _ := by
    rw [val_leftUnitor_hom]
    change 𝟙 _ = _
    simp
  map₂_right_unitor _ := by
    rw [val_rightUnitor_hom]
    change 𝟙 _ = _
    simp

end ComplementaryLemmas.UnitHomomorphism
