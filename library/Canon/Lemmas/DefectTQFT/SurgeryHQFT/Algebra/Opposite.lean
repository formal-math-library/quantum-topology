import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.OneFour
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The tetrahedra read backwards

Half-braidings of a class of objects give half-braidings of it in the opposite category, by their
inverses.  Reading backwards exchanges the morphisms at positive and negative tetrahedra.

* `DefectTQFT.NeutralBraiding.op`: the half-braidings in the opposite category.
* `DefectTQFT.NeutralBraiding.tetra_op`, `DefectTQFT.NeutralBraiding.tetraNeg_op`: the exchange.
-/

open CategoryTheory MonoidalCategory Opposite

noncomputable section

universe v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

/-- The half-braidings of the same objects in the opposite category: the inverse ones. -/
protected def op : NeutralBraiding Cᵒᵖ where
  mem X := N.mem X.unop
  tensor_mem hX hY := N.tensor_mem hX hY
  β X hX Y := (N.β X.unop hX Y.unop).symm.op
  natural_left {X X'} hX hX' f Y := Quiver.Hom.unop_inj (by
    have h := N.natural_left hX' hX f.unop Y.unop
    simp only [unop_comp, unop_whiskerRight, unop_whiskerLeft, Iso.op_hom, Iso.symm_hom,
      Quiver.Hom.unop_op]
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h)
  natural_right X hX {Y Y'} f := Quiver.Hom.unop_inj (by
    have h := N.natural_right X.unop hX f.unop
    simp only [unop_comp, unop_whiskerRight, unop_whiskerLeft, Iso.op_hom, Iso.symm_hom,
      Quiver.Hom.unop_op]
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h)
  hexagon_forward X hX Y Z := Quiver.Hom.unop_inj (by
    have h : (N.β X.unop hX (Y.unop ⊗ Z.unop)) = (α_ _ _ _).symm ≪≫
        whiskerRightIso (N.β X.unop hX Y.unop) Z.unop ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso Y.unop (N.β X.unop hX Z.unop) ≪≫ (α_ _ _ _).symm :=
      Iso.ext (by simp [N.β_tensor_right X.unop hX])
    simp [h])
  hexagon_reverse X Y hX hY Z := Quiver.Hom.unop_inj (by
    have h : (N.β (X.unop ⊗ Y.unop) (N.tensor_mem hX hY) Z.unop) = α_ _ _ _ ≪≫
        whiskerLeftIso X.unop (N.β Y.unop hY Z.unop) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (N.β X.unop hX Z.unop) Y.unop ≪≫ α_ _ _ _ :=
      Iso.ext (by simp [N.β_tensor_left X.unop Y.unop hX hY])
    simp [h])

@[simp]
theorem op_β_hom_unop (X : Cᵒᵖ) (hX : N.op.mem X) (Y : Cᵒᵖ) :
    (N.op.β X hX Y).hom.unop = (N.β X.unop hX Y.unop).inv :=
  rfl

@[simp]
theorem op_β_inv_unop (X : Cᵒᵖ) (hX : N.op.mem X) (Y : Cᵒᵖ) :
    (N.op.β X hX Y).inv.unop = (N.β X.unop hX Y.unop).hom :=
  rfl

/-- The positive tetrahedron read backwards is the negative one. -/
theorem tetra_op {x02 x02' x13 x13' : C} (x03' x01 x12 x23 : C) (ev : x02 ⊗ x02' ⟶ 𝟙_ C)
    (cv : 𝟙_ C ⟶ x13 ⊗ x13') (h : N.mem (triangle x02' x01 x12)) :
    (N.op.tetra (Opposite.op x03') (Opposite.op x01) (Opposite.op x12) (Opposite.op x23)
        (x02 := Opposite.op x02) (x02' := Opposite.op x02') (x13 := Opposite.op x13)
        (x13' := Opposite.op x13') cv.op ev.op h).unop =
      N.tetraNeg x03' x01 x12 x23 ev cv h := by
  simp [tetra, tetraNeg, merge, split, insert, uninsert, monoidalComp]
  monoidal

/-- The negative tetrahedron read backwards is the positive one. -/
theorem tetraNeg_op {x02 x02' x13 x13' : C} (x03' x01 x12 x23 : C) (ev : x13 ⊗ x13' ⟶ 𝟙_ C)
    (cv : 𝟙_ C ⟶ x02 ⊗ x02') (h : N.mem (triangle x02' x01 x12)) :
    (N.op.tetraNeg (Opposite.op x03') (Opposite.op x01) (Opposite.op x12) (Opposite.op x23)
        (x02 := Opposite.op x02) (x02' := Opposite.op x02') (x13 := Opposite.op x13)
        (x13' := Opposite.op x13') cv.op ev.op h).unop =
      N.tetra x03' x01 x12 x23 ev cv h := by
  simp [tetra, tetraNeg, merge, split, insert, uninsert, monoidalComp]
  monoidal

end DefectTQFT.NeutralBraiding

end
