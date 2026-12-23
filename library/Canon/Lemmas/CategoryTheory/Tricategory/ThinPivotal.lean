import Canon.CategoryTheory.Bicategory.Free.Quiver
import Canon.Lemmas.CategoryTheory.Tricategory.ThinModel

/-!
# Strictly pivotal thin 2-categories

An anti-involution of a monoid chooses duals for the thin 2-category on it.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.ThinModel

variable {O M : Type} [Monoid M]

/-- A monoid anti-involution chooses duals making a thin 2-category strictly pivotal. -/
def pivotal (d : M → M) (d_one : d 1 = 1) (d_mul : ∀ x y, d (x * y) = d y * d x)
    (d_d : ∀ x, d (d x) = x) : StrictPivotal (Cells O M) where
  dual f := ⟨d f.val⟩
  adj _ :=
    { unit := PUnit.unit
      counit := PUnit.unit
      left_triangle := Subsingleton.elim _ _
      right_triangle := Subsingleton.elim _ _ }
  dual_id _ := congrArg Arr.mk d_one
  dual_comp f g := congrArg Arr.mk (d_mul f.val g.val)
  dualCompIso_eq _ _ := Subsingleton.elim _ _
  dualIdIso_eq _ := Subsingleton.elim _ _
  dual_dual f := congrArg Arr.mk (d_d f.val)
  mate_mate _ := Subsingleton.elim _ _

end CategoryTheory.ThinModel
