import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Canon.Lemmas.Bicategory.GrayInterchange

/-!
# Semistrict monoidal 2-categories: the tensor products componentwise

The equalities of 2-functors in a semistrict monoidal 2-category are stated for the functors on
the categories of 1-morphisms.  This file gives them on single 1-morphisms and 2-morphisms, and
turns a semistrict monoidal 2-category into a Gray monoid in the form of
`CategoryTheory.Bicategory.GrayMonoid`.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.toGrayMonoid`: the Gray monoid with the same
  tensor products and the inverse interchange 2-isomorphisms.
-/

namespace CategoryTheory.Bicategory

universe w v u

namespace SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : SemistrictMonoidal B)

/-- Tensoring on the left with the identity object does nothing to a 1-morphism. -/
theorem tensorLeft_unit_obj {X Y : B} (f : X ⟶ Y) :
    HEq ((M.tensorLeft M.tensorUnit).obj f) f :=
  obj_heq_of_heq (M.tensorObj_unit_left X) (M.tensorObj_unit_left Y) (M.tensorLeft_unit X Y) f

/-- Tensoring on the left with the identity object does nothing to a 2-morphism. -/
theorem tensorLeft_unit_map {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M.tensorLeft M.tensorUnit).map α) α :=
  map_heq_of_heq (M.tensorObj_unit_left X) (M.tensorObj_unit_left Y) (M.tensorLeft_unit X Y) α

/-- Tensoring on the right with the identity object does nothing to a 1-morphism. -/
theorem tensorRight_unit_obj {X Y : B} (f : X ⟶ Y) :
    HEq ((M.tensorRight M.tensorUnit).obj f) f :=
  obj_heq_of_heq (M.tensorObj_unit_right X) (M.tensorObj_unit_right Y) (M.tensorRight_unit X Y) f

/-- Tensoring on the right with the identity object does nothing to a 2-morphism. -/
theorem tensorRight_unit_map {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M.tensorRight M.tensorUnit).map α) α :=
  map_heq_of_heq (M.tensorObj_unit_right X) (M.tensorObj_unit_right Y) (M.tensorRight_unit X Y) α

/-- Tensoring a 1-morphism on the left with `A'` and then with `A` is tensoring it with
`A ⊗ A'`. -/
theorem tensorLeft_tensorLeft_obj (A A' : B) {X Y : B} (f : X ⟶ Y) :
    HEq ((M.tensorLeft A).obj ((M.tensorLeft A').obj f))
      ((M.tensorLeft (M.tensorObj A A')).obj f) :=
  obj_heq_of_heq (M.tensorObj_assoc A A' X).symm (M.tensorObj_assoc A A' Y).symm
    (M.tensorLeft_tensorLeft A A' X Y) f

/-- Tensoring a 2-morphism on the left with `A'` and then with `A` is tensoring it with
`A ⊗ A'`. -/
theorem tensorLeft_tensorLeft_map (A A' : B) {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M.tensorLeft A).map ((M.tensorLeft A').map α))
      ((M.tensorLeft (M.tensorObj A A')).map α) :=
  map_heq_of_heq (M.tensorObj_assoc A A' X).symm (M.tensorObj_assoc A A' Y).symm
    (M.tensorLeft_tensorLeft A A' X Y) α

/-- Tensoring a 1-morphism on the right with `A` and then with `A'` is tensoring it with
`A ⊗ A'`. -/
theorem tensorRight_tensorRight_obj (A A' : B) {X Y : B} (f : X ⟶ Y) :
    HEq ((M.tensorRight A').obj ((M.tensorRight A).obj f))
      ((M.tensorRight (M.tensorObj A A')).obj f) :=
  obj_heq_of_heq (M.tensorObj_assoc X A A') (M.tensorObj_assoc Y A A')
    (M.tensorRight_tensorRight A A' X Y) f

/-- Tensoring a 2-morphism on the right with `A` and then with `A'` is tensoring it with
`A ⊗ A'`. -/
theorem tensorRight_tensorRight_map (A A' : B) {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M.tensorRight A').map ((M.tensorRight A).map α))
      ((M.tensorRight (M.tensorObj A A')).map α) :=
  map_heq_of_heq (M.tensorObj_assoc X A A') (M.tensorObj_assoc Y A A')
    (M.tensorRight_tensorRight A A' X Y) α

/-- Tensoring a 1-morphism on the left and on the right can be done in either order. -/
theorem tensorLeft_tensorRight_obj (A A' : B) {X Y : B} (f : X ⟶ Y) :
    HEq ((M.tensorLeft A).obj ((M.tensorRight A').obj f))
      ((M.tensorRight A').obj ((M.tensorLeft A).obj f)) :=
  obj_heq_of_heq (M.tensorObj_assoc A X A').symm (M.tensorObj_assoc A Y A').symm
    (M.tensorLeft_tensorRight A A' X Y) f

/-- Tensoring a 2-morphism on the left and on the right can be done in either order. -/
theorem tensorLeft_tensorRight_map (A A' : B) {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M.tensorLeft A).map ((M.tensorRight A').map α))
      ((M.tensorRight A').map ((M.tensorLeft A).map α)) :=
  map_heq_of_heq (M.tensorObj_assoc A X A').symm (M.tensorObj_assoc A Y A').symm
    (M.tensorLeft_tensorRight A A' X Y) α

/-- Tensoring on the left takes the identity 1-morphism of an equality of objects to that of
the equality of the tensor products. -/
theorem tensorLeft_eqToHom (A : B) {X Y : B} (h : X = Y) :
    (M.tensorLeft A).obj (eqToHom h) = eqToHom (congrArg (M.tensorObj A) h) := by
  subst h
  exact M.tensorLeft_id A X

/-- Tensoring on the right takes the identity 1-morphism of an equality of objects to that of
the equality of the tensor products. -/
theorem tensorRight_eqToHom (A : B) {X Y : B} (h : X = Y) :
    (M.tensorRight A).obj (eqToHom h) = eqToHom (congrArg (fun Z => M.tensorObj Z A) h) := by
  subst h
  exact M.tensorRight_id A X

/-- Tensoring a 1-morphism on the left with `A'` and then with `A` is tensoring it with
`A ⊗ A'`, as an equality of 1-morphisms along the associativity of the tensor product of
objects. -/
theorem tensorLeft_tensorLeft_obj_eq (A A' : B) {X Y : B} (f : X ⟶ Y) :
    (M.tensorLeft A).obj ((M.tensorLeft A').obj f) =
      eqToHom (M.tensorObj_assoc A A' X).symm ≫ (M.tensorLeft (M.tensorObj A A')).obj f ≫
        eqToHom (M.tensorObj_assoc A A' Y) :=
  (conj_eqToHom_iff_heq _ _ (M.tensorObj_assoc A A' X).symm (M.tensorObj_assoc A A' Y).symm).mpr
    (M.tensorLeft_tensorLeft_obj A A' f)

/-- Tensoring a 1-morphism on the right with `A` and then with `A'` is tensoring it with
`A ⊗ A'`, as an equality of 1-morphisms along the associativity of the tensor product of
objects. -/
theorem tensorRight_tensorRight_obj_eq (A A' : B) {X Y : B} (f : X ⟶ Y) :
    (M.tensorRight A').obj ((M.tensorRight A).obj f) =
      eqToHom (M.tensorObj_assoc X A A') ≫ (M.tensorRight (M.tensorObj A A')).obj f ≫
        eqToHom (M.tensorObj_assoc Y A A').symm :=
  (conj_eqToHom_iff_heq _ _ (M.tensorObj_assoc X A A') (M.tensorObj_assoc Y A A')).mpr
    (M.tensorRight_tensorRight_obj A A' f)

/-- Tensoring a 1-morphism on the left and on the right can be done in either order, as an
equality of 1-morphisms along the associativity of the tensor product of objects. -/
theorem tensorLeft_tensorRight_obj_eq (A A' : B) {X Y : B} (f : X ⟶ Y) :
    (M.tensorLeft A).obj ((M.tensorRight A').obj f) =
      eqToHom (M.tensorObj_assoc A X A').symm ≫ (M.tensorRight A').obj ((M.tensorLeft A).obj f) ≫
        eqToHom (M.tensorObj_assoc A Y A') :=
  (conj_eqToHom_iff_heq _ _ (M.tensorObj_assoc A X A').symm (M.tensorObj_assoc A Y A').symm).mpr
    (M.tensorLeft_tensorRight_obj A A' f)

/-- The Gray monoid of a semistrict monoidal 2-category in the form of
`CategoryTheory.Bicategory.GrayMonoid`, whose interchange 2-isomorphisms go from
`(A' ⊗ g) ∘ (f ⊗ X)` to `(f ⊗ X') ∘ (A ⊗ g)`: they are the inverses of those of `M`. -/
def toGrayMonoid : GrayMonoid B where
  tensorObj := M.tensorObj
  tensorUnit := M.tensorUnit
  tensorObj_assoc := M.tensorObj_assoc
  tensorObj_unit_left := M.tensorObj_unit_left
  tensorObj_unit_right := M.tensorObj_unit_right
  leftTensor A := M.tensorLeft A
  rightTensor A := M.tensorRight A
  leftTensor_id := M.tensorLeft_id
  leftTensor_comp := M.tensorLeft_comp
  rightTensor_id := M.tensorRight_id
  rightTensor_comp := M.tensorRight_comp
  leftTensor_whiskerLeft := M.tensorLeft_whiskerLeft
  leftTensor_whiskerRight := M.tensorLeft_whiskerRight
  rightTensor_whiskerLeft := M.tensorRight_whiskerLeft
  rightTensor_whiskerRight := M.tensorRight_whiskerRight
  leftTensor_unit := M.tensorLeft_unit
  rightTensor_unit := M.tensorRight_unit
  leftTensor_tensor := M.tensorLeft_tensorLeft
  rightTensor_tensor := M.tensorRight_tensorRight
  leftTensor_rightTensor := M.tensorLeft_tensorRight
  interchange f g := (M.interchange f g).symm
  interchange_naturality_left α g := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (M.interchange_naturality_left α g).symm
  interchange_naturality_right f _ _ β := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (M.interchange_naturality_right f β).symm
  interchange_comp_left f f' g := by
    rw [Iso.symm_hom, ← cancel_epi (M.interchange (f ≫ f') g).hom, Iso.hom_inv_id,
      M.interchange_comp_left]
    simp
  interchange_comp_right f g g' := by
    rw [Iso.symm_hom, ← cancel_epi (M.interchange f (g ≫ g')).hom, Iso.hom_inv_id,
      M.interchange_comp_right]
    simp
  leftTensor_interchange c {a a' b b'} f g := by
    refine (inv_heq_of_hom_heq (M.tensorObj_assoc c a b) (M.tensorObj_assoc c a' b') ?_ ?_
      (M.interchange ((M.tensorLeft c).obj f) g) ((M.tensorLeft c).mapIso (M.interchange f g))
      (M.interchange_tensorLeft c f g)).symm
    · rw [M.tensorLeft_comp]
      exact comp_heq_comp (M.tensorObj_assoc c a b) (M.tensorObj_assoc c a b')
        (M.tensorObj_assoc c a' b') (M.tensorLeft_tensorLeft_obj c a g).symm
        (M.tensorLeft_tensorRight_obj c b' f).symm
    · rw [M.tensorLeft_comp]
      exact comp_heq_comp (M.tensorObj_assoc c a b) (M.tensorObj_assoc c a' b)
        (M.tensorObj_assoc c a' b') (M.tensorLeft_tensorRight_obj c b f).symm
        (M.tensorLeft_tensorLeft_obj c a' g).symm
  rightTensor_interchange c {a a' b b'} f g := by
    refine (inv_heq_of_hom_heq (M.tensorObj_assoc a b c).symm (M.tensorObj_assoc a' b' c).symm
      ?_ ?_ (M.interchange f ((M.tensorRight c).obj g))
      ((M.tensorRight c).mapIso (M.interchange f g)) (M.interchange_tensorRight c f g)).symm
    · rw [M.tensorRight_comp]
      exact comp_heq_comp (M.tensorObj_assoc a b c).symm (M.tensorObj_assoc a b' c).symm
        (M.tensorObj_assoc a' b' c).symm (M.tensorLeft_tensorRight_obj a c g)
        (M.tensorRight_tensorRight_obj b' c f).symm
    · rw [M.tensorRight_comp]
      exact comp_heq_comp (M.tensorObj_assoc a b c).symm (M.tensorObj_assoc a' b c).symm
        (M.tensorObj_assoc a' b' c).symm (M.tensorRight_tensorRight_obj b c f).symm
        (M.tensorLeft_tensorRight_obj a' c g)
  interchange_middle c {a a' b b'} f g := by
    refine inv_heq_of_hom_heq (M.tensorObj_assoc a c b) (M.tensorObj_assoc a' c b') ?_ ?_
      (M.interchange ((M.tensorRight c).obj f) g) (M.interchange f ((M.tensorLeft c).obj g))
      (M.interchange_tensorRight_tensorLeft c f g)
    · exact comp_heq_comp (M.tensorObj_assoc a c b) (M.tensorObj_assoc a c b')
        (M.tensorObj_assoc a' c b') (M.tensorLeft_tensorLeft_obj a c g).symm
        (M.tensorRight_tensorRight_obj c b' f)
    · exact comp_heq_comp (M.tensorObj_assoc a c b) (M.tensorObj_assoc a' c b)
        (M.tensorObj_assoc a' c b') (M.tensorRight_tensorRight_obj c b f)
        (M.tensorLeft_tensorLeft_obj a' c g).symm

end SemistrictMonoidal

end CategoryTheory.Bicategory
