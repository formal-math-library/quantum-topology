/-
The monoidal category with one morphism.
-/
import Canon.TensorCat.Pivotal
import Mathlib.Algebra.Group.PUnit
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The category with one morphism

`Discrete PUnit` as a preadditive, rigid and pivotal monoidal category; all its objects are zero.
-/

namespace DefectTQFT.PointCategory

open CategoryTheory MonoidalCategory Limits

/-- The one morphism between two objects. -/
@[instance_reducible]
def unique (X Y : Discrete PUnit.{1}) : Unique (X ⟶ Y) where
  default := Discrete.eqToHom (Subsingleton.elim _ _)
  uniq _ := Subsingleton.elim _ _

attribute [local instance] unique

/-- The one preadditive structure. -/
@[instance_reducible]
def preadditive : Preadditive (Discrete PUnit.{1}) where
  homGroup _ _ :=
    { add := fun f _ => f
      zero := default
      neg := fun f => f
      sub := fun f _ => f
      nsmul := fun _ f => f
      zsmul := fun _ f => f
      add_assoc := fun _ _ _ => Subsingleton.elim _ _
      zero_add := fun _ => Subsingleton.elim _ _
      add_zero := fun _ => Subsingleton.elim _ _
      sub_eq_add_neg := fun _ _ => Subsingleton.elim _ _
      nsmul_zero := fun _ => Subsingleton.elim _ _
      nsmul_succ := fun _ _ => Subsingleton.elim _ _
      zsmul_zero' := fun _ => Subsingleton.elim _ _
      zsmul_succ' := fun _ _ => Subsingleton.elim _ _
      zsmul_neg' := fun _ _ => Subsingleton.elim _ _
      neg_add_cancel := fun _ => Subsingleton.elim _ _
      add_comm := fun _ _ => Subsingleton.elim _ _ }

attribute [local instance] preadditive

theorem monoidalPreadditive : MonoidalPreadditive (Discrete PUnit.{1}) where

/-- The one rigid structure. -/
@[instance_reducible]
def rightRigid : RightRigidCategory (Discrete PUnit.{1}) where
  rightDual X :=
    { rightDual := X
      exact :=
        { evaluation' := default
          coevaluation' := default
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

attribute [local instance] rightRigid

/-- The one pivotal structure. -/
@[instance_reducible]
def pivotal : PivotalCategoryB (Discrete PUnit.{1}) where
  pivotalIso _ := Discrete.eqToIso (Subsingleton.elim _ _)
  pivotalIso_naturality _ := Subsingleton.elim _ _
  pivotalIso_tensor _ _ := Subsingleton.elim _ _

/-- All objects are zero. -/
theorem isZero (X : Discrete PUnit.{1}) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (Subsingleton.elim _ _)

end DefectTQFT.PointCategory
