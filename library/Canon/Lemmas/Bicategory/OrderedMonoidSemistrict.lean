import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Canon.Lemmas.Bicategory.OrderedMonoidGray

/-!
# The semistrict monoidal 2-category of an ordered monoid

The locally discrete 2-category of an ordered monoid `M` has the elements of `M` as objects, one
1-morphism `a ⟶ b` when `a ≤ b` and only identity 2-morphisms.  The multiplication of `M` makes
it a semistrict monoidal 2-category.  For the monoid of the monotone maps of a preorder under
composition, a 1-morphism from the composite of two maps to the identity is an inequality
between monotone maps.

## Main definitions

* `OrderedMonoidGray.semistrict M`: the semistrict monoidal 2-category of an ordered monoid.
-/

open CategoryTheory Bicategory

universe u

namespace OrderedMonoidGray

variable (M : Type u) [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- The semistrict monoidal 2-category of an ordered monoid `M`: the objects are the elements of
`M`, there is one 1-morphism `a ⟶ b` when `a ≤ b`, the only 2-morphisms are identities, the
tensor product is the multiplication of `M` and the unit object is `1`. -/
def semistrict : SemistrictMonoidal (LocallyDiscrete M) where
  tensorObj a b := ⟨a.as * b.as⟩
  tensorUnit := ⟨1⟩
  tensorLeft a _ _ := tensor (a.as * ·) (fun _ _ h => mul_le_mul_right h _)
  tensorRight b _ _ := tensor (· * b.as) (fun _ _ h => mul_le_mul_left h _)
  tensorLeft_id _ _ := cell_eq _ _
  tensorLeft_comp _ _ _ _ _ _ := cell_eq _ _
  tensorLeft_whiskerLeft := by intros; exact Subsingleton.elim _ _
  tensorLeft_whiskerRight := by intros; exact Subsingleton.elim _ _
  tensorRight_id _ _ := cell_eq _ _
  tensorRight_comp _ _ _ _ _ _ := cell_eq _ _
  tensorRight_whiskerLeft := by intros; exact Subsingleton.elim _ _
  tensorRight_whiskerRight := by intros; exact Subsingleton.elim _ _
  tensorObj_unit_left _ := congrArg LocallyDiscrete.mk (one_mul _)
  tensorObj_unit_right _ := congrArg LocallyDiscrete.mk (mul_one _)
  tensorObj_assoc _ _ _ := congrArg LocallyDiscrete.mk (mul_assoc _ _ _)
  tensorLeft_unit _ _ := heq_of_hom (congrArg LocallyDiscrete.mk (one_mul _))
    (congrArg LocallyDiscrete.mk (one_mul _)) _ _
  tensorRight_unit _ _ := heq_of_hom (congrArg LocallyDiscrete.mk (mul_one _))
    (congrArg LocallyDiscrete.mk (mul_one _)) _ _
  tensorLeft_tensorLeft _ _ _ _ := heq_of_hom (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm)
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm) _ _
  tensorRight_tensorRight _ _ _ _ := heq_of_hom (congrArg LocallyDiscrete.mk (mul_assoc _ _ _))
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _)) _ _
  tensorLeft_tensorRight _ _ _ _ := heq_of_hom (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm)
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm) _ _
  interchange _ _ := eqToIso (cell_eq _ _)
  interchange_id_left := by intros; exact Subsingleton.elim _ _
  interchange_id_right := by intros; exact Subsingleton.elim _ _
  interchange_comp_left := by intros; exact Subsingleton.elim _ _
  interchange_comp_right := by intros; exact Subsingleton.elim _ _
  interchange_naturality_left := by intros; exact Subsingleton.elim _ _
  interchange_naturality_right := by intros; exact Subsingleton.elim _ _
  interchange_tensorLeft _ _ _ _ _ _ _ := heq_of_twoCell
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _)) (congrArg LocallyDiscrete.mk (mul_assoc _ _ _))
    _ _
  interchange_tensorRight_tensorLeft _ _ _ _ _ _ _ := heq_of_twoCell
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _)) (congrArg LocallyDiscrete.mk (mul_assoc _ _ _))
    _ _
  interchange_tensorRight _ _ _ _ _ _ _ := heq_of_twoCell
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm)
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm) _ _

end OrderedMonoidGray
