import Canon.CategoryTheory.IsSmallCategory
import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Skeletal
import Mathlib.Order.Category.Preord

/-!
# Tests for small categories

Mathlib's `SmallCategory` structures, finite posets and categories with one object are small.
The category of sets is not small, and neither is the category with the sets as objects and
exactly one morphism between any two of them, although it is equivalent to a category with one
object and one morphism.  A category whose morphisms between any two objects form a set is
small exactly when it is isomorphic to a category whose objects and morphisms are types of the
universe of sets, and is then essentially small.
-/

namespace CategoryTheory.IsSmallCategorySanity

universe w v u v' u'

/-- A type of the universe `w` with Mathlib's `SmallCategory` structure is a small category. -/
theorem of_smallCategory (C : Type w) [SmallCategory C] : IsSmallCategory.{w} C :=
  small_self C

/-- A functor that is surjective on objects carries a small category onto a small category. -/
theorem of_surjective_obj {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) (hF : Function.Surjective F.obj) (h : IsSmallCategory.{w} C) :
    IsSmallCategory.{w} D :=
  @small_of_surjective C D h F.obj hF

/-- A functor that is injective on objects reflects smallness: in particular a subcategory of a
small category is small. -/
theorem of_injective_obj {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) (hF : Function.Injective F.obj) (h : IsSmallCategory.{w} D) :
    IsSmallCategory.{w} C :=
  @small_of_injective C D h F.obj hF

/-- The source's notion: a category whose morphisms between any two objects form a set is small
exactly when it is isomorphic (equivalent by a functor that is bijective on objects) to a
category whose objects and whose morphisms are types of the universe `w` of sets. -/
theorem iff_exists_smallCategory (C : Type u) [Category.{v} C] [LocallySmall.{w} C] :
    IsSmallCategory.{w} C ↔
      ∃ (D : Type w) (_ : SmallCategory D) (F : D ⥤ C),
        F.IsEquivalence ∧ Function.Bijective F.obj := by
  constructor
  · intro h
    have : Small.{w} C := h
    refine ⟨ShrinkHoms (Shrink.{w} C), inferInstance,
      ShrinkHoms.inverse (Shrink.{w} C) ⋙ (Shrink.equivalence.{w} C).inverse, inferInstance, ?_⟩
    exact (equivShrink C).symm.bijective
  · rintro ⟨D, _, F, -, hF⟩
    exact of_surjective_obj F hF.2 (of_smallCategory D)

/-- A small category whose morphisms between any two objects form a set is essentially small:
it is equivalent to a category whose objects and morphisms lie in the universe `w`. -/
theorem essentiallySmall (C : Type u) [Category.{v} C] [LocallySmall.{w} C]
    (h : IsSmallCategory.{w} C) : EssentiallySmall.{w} C := by
  have : Small.{w} C := h
  infer_instance

/-- The opposite of a small category is small. -/
theorem op (C : Type u) [Category.{v} C] (h : IsSmallCategory.{w} C) :
    IsSmallCategory.{w} Cᵒᵖ :=
  @small_of_injective Cᵒᵖ C h Opposite.unop Opposite.unop_injective

/-- The category with one object and one morphism is small in every universe. -/
theorem discrete_punit : IsSmallCategory.{w} (Discrete PUnit.{u + 1}) :=
  small_of_injective (f := fun _ => PUnit.unit.{w + 1}) fun ⟨_⟩ ⟨_⟩ _ => rfl

/-- The poset `{0 < 1 < 2}`, as a category, is small. -/
theorem fin_three : IsSmallCategory.{0} (Fin 3) :=
  of_smallCategory (Fin 3)

/-- A monoid, as a category with one object, is small in every universe, whatever the size of
the monoid: its objects form a set with one element. -/
theorem singleObj (M : Type u) [Monoid M] : IsSmallCategory.{w} (SingleObj M) :=
  small_of_injective (f := fun _ => PUnit.unit.{w + 1}) fun _ _ _ => rfl

/-- The monoid of all maps from the type of sets to itself, as a category with one object, is
small, although its morphisms do not form a set: only the objects are counted. -/
theorem singleObj_end_type : IsSmallCategory.{w} (SingleObj (Function.End (Type w))) :=
  singleObj _

/-- The morphisms of the preceding small category do not form a set: it is not locally small,
so it is not one of the source's categories. -/
theorem not_locallySmall_singleObj_end_type :
    ¬ LocallySmall.{w} (SingleObj (Function.End (Type w))) := by
  intro h
  have hs : Small.{w} (Function.End (Type w)) :=
    inferInstanceAs (Small.{w} (SingleObj.star (Function.End (Type w)) ⟶ SingleObj.star _))
  exact not_small_type.{w, w}
    (@small_of_injective (Type w) (Function.End (Type w)) hs (fun A _ => A)
      (fun A B hAB => congrFun hAB PUnit))

/-- The category of the sets, that is of the types of the universe `w`, is not small: its
objects form a proper class. -/
theorem not_types : ¬ IsSmallCategory.{w} (Type w) :=
  fun h => not_small_type.{w, w} h

/-- The category with the sets as objects and exactly one morphism between any two of them is
not small, although it is equivalent to the category with one object and one morphism. -/
theorem not_codiscrete_type : ¬ IsSmallCategory.{w} (Codiscrete (Type w)) := by
  intro h
  have : Small.{w} (Codiscrete (Type w)) := h
  exact not_small_type.{w, w}
    (small_of_injective (f := Codiscrete.mk) fun _ _ h => congrArg Codiscrete.as h)

/-- The category with the sets as objects and exactly one morphism between any two of them is
essentially small: smallness is not invariant under equivalence of categories. -/
theorem essentiallySmall_codiscrete_type : EssentiallySmall.{w} (Codiscrete (Type w)) := by
  rw [essentiallySmall_iff]
  refine ⟨?_, ⟨fun _ _ => inferInstanceAs (Small.{w} Unit)⟩⟩
  have hsub : Subsingleton (Skeleton (Codiscrete (Type w))) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound ⟨Codiscrete.iso x y⟩⟩
  infer_instance

end CategoryTheory.IsSmallCategorySanity
