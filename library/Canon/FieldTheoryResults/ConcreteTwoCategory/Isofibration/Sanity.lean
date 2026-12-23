/-
Tests for isofibrations.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory.Isofibration
import Canon.FieldTheoryResults.ConcreteTwoCategory.StrictPullback
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.DeriveFintype

/-!
# Tests for isofibrations

Identities, functors to discrete categories and the functor that forgets the multiplication of
groups are isofibrations; points of a codiscrete category and of a group are none.  Isofibrations
pull back, and the strict fibre product along one is the homotopy fibre product.
-/

noncomputable section

namespace FurtherNotions.IsofibrationTests

universe u v

open CategoryTheory FieldTheoryResults

/-- The point `false` of the codiscrete category on two points. -/
def falsePoint : Discrete PUnit ⥤ Codiscrete Bool := (Functor.const _).obj ⟨false⟩

/-- The object of the permutations of three letters as a category with one object. -/
def loops : Discrete PUnit ⥤ SingleObj (Equiv.Perm (Fin 3)) :=
  (Functor.const _).obj (SingleObj.star _)

/-- The transposition of the first two letters as an automorphism of the one object. -/
def swapIso : SingleObj.star (Equiv.Perm (Fin 3)) ≅ SingleObj.star (Equiv.Perm (Fin 3)) where
  hom := Equiv.swap 0 1
  inv := Equiv.swap 0 1
  hom_inv_id := Equiv.swap_mul_self _ _
  inv_hom_id := Equiv.swap_mul_self _ _

/-- An identity functor is an isofibration. -/
theorem isIsofibration_id (A : Type u) [Category.{v} A] : IsIsofibration (𝟭 A) where
  exists_lift _ y e := ⟨y, e, rfl, by simp⟩

/-- A functor to a discrete category is an isofibration. -/
theorem isIsofibration_toDiscrete {A : Type u} [Category.{v} A] {J : Type u} (F : A ⥤ Discrete J) :
    IsIsofibration F where
  exists_lift x _ e := ⟨x, Iso.refl x, Discrete.ext (Discrete.eq_of_hom e.hom),
    Subsingleton.elim _ _⟩

/-- Forgetting the multiplication of groups is an isofibration: a bijection from a group to a set
carries the multiplication along. -/
theorem isIsofibration_groups : IsIsofibration (forget GrpCat.{u}) := by
  refine ⟨fun x y e => ?_⟩
  let : Group y := e.symm.toEquiv.group
  let m : y ≃* x := e.symm.toEquiv.mulEquiv
  exact ⟨GrpCat.of y, m.symm.toGrpIso, rfl, rfl⟩

/-- **Only isomorphisms are to lift**: the lower end of an arrow is an isofibration, though it does
not reach the upper end. -/
theorem isIsofibration_lowerEnd :
    IsIsofibration ((Functor.const (Discrete PUnit)).obj false) where
  exists_lift x _ e := ⟨x, Iso.refl x, le_antisymm e.hom.le e.inv.le, Subsingleton.elim _ _⟩

/-- A point of the codiscrete category on two points is no isofibration: the isomorphism to the
other point has no lift. -/
theorem not_isIsofibration_point : ¬ IsIsofibration falsePoint := by
  intro h
  obtain ⟨_, -, he, -⟩ := h.exists_lift ⟨⟨⟩⟩ (y := (⟨true⟩ : Codiscrete Bool))
    ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  exact Bool.false_ne_true (congrArg Codiscrete.as he)

/-- The object of a group is hit by the point but its non-trivial automorphisms have no lift: the
point is no isofibration, though it lifts all objects. -/
theorem not_isIsofibration_loops : ¬ IsIsofibration loops := by
  intro h
  obtain ⟨_, _, _, he⟩ := h.exists_lift ⟨⟨⟩⟩ (y := SingleObj.star _)
    swapIso
  have : (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 := he
  revert this
  decide

/-- An isofibration also lifts the isomorphisms into the image of an object. -/
theorem exists_lift_into {A B : Type u} [Category.{v} A] [Category.{v} B] (F : A ⥤ B)
    [IsIsofibration F] (x : A) {y : B} (e : y ≅ F.obj x) :
    ∃ (x' : A) (e' : x' ≅ x) (h : y = F.obj x'), eqToHom h ≫ F.map e'.hom = e.hom := by
  obtain ⟨x', e', h, w⟩ := IsIsofibration.exists_lift (F := F) x e.symm
  refine ⟨x', e'.symm, h.symm, ?_⟩
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Iso.symm_hom] at w ⊢
  have w' : F.mapIso e' = e.symm := Iso.ext w
  rw [← Functor.mapIso_inv, w', Iso.symm_inv]

/-- **The strict fibre product along an isofibration is the homotopy fibre product**: of two objects
with isomorphic images the second is isomorphic to one with the same image as the first. -/
theorem exists_eq_of_iso {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    (F : A ⥤ B) (G : C ⥤ B) [IsIsofibration G] {a : A} {c : C} (e : F.obj a ≅ G.obj c) :
    ∃ (c' : C) (h : F.obj a = G.obj c') (i : c ≅ c'), e.hom ≫ G.map i.hom = eqToHom h := by
  obtain ⟨c', i, h, w⟩ := IsIsofibration.exists_lift (F := G) c e.symm
  refine ⟨c', h.symm, i, ?_⟩
  rw [← cancel_mono (eqToHom h), Category.assoc, w]
  simp

/-- **An isofibration pulls back to an isofibration.** -/
theorem isIsofibration_pullback {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    (F : A ⥤ B) (G : C ⥤ B) [IsIsofibration G] : IsIsofibration (StrictPullback.π₁ F G) := by
  refine ⟨fun x a e => ?_⟩
  change x.fst ≅ a at e
  obtain ⟨c, h, i, w⟩ := exists_eq_of_iso F G ((F.mapIso e).symm ≪≫ eqToIso x.eq)
  have hw : F.map e.hom ≫ eqToHom h = eqToHom x.eq ≫ G.map i.hom := by simp [← w]
  have hw' : F.map e.inv ≫ eqToHom x.eq = eqToHom h ≫ G.map i.inv := by simp [← w]
  exact ⟨⟨a, c, h⟩, ⟨⟨e.hom, i.hom, hw⟩, ⟨e.inv, i.inv, hw'⟩, StrictPullback.hom_ext (by simp)
    (by simp), StrictPullback.hom_ext (by simp) (by simp)⟩, rfl, Category.comp_id _⟩

end FurtherNotions.IsofibrationTests

end
