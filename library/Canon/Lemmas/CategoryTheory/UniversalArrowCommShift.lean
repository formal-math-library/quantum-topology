import Canon.Lemmas.CategoryTheory.UniversalArrowActions
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Universal arrows and shifts

Let a functor `F` commute with shifts. An arrow to a shifted value of `F` that is universal gives a
universal arrow to the value of `F` at a shifted object.

## Main results

* `CategoryTheory.Functor.isUniversalArrowTo_commShiftIso_inv`
-/

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D)
  [F.CommShift ℤ] {K : D} {P : C} {n : ℤ} {η : K ⟶ (F.obj P)⟦n⟧}

/-- A universal arrow to a shifted value of a functor that commutes with shifts gives a universal
arrow to its value at a shifted object. -/
theorem isUniversalArrowTo_commShiftIso_inv
    (hη : ∀ N, Function.Bijective fun g : P ⟶ N ↦ η ≫ (shiftFunctor D n).map (F.map g)) :
    F.IsUniversalArrowTo (η ≫ (F.commShiftIso n).inv.app P) := by
  intro N
  let S := shiftFunctor C n
  let e : S.obj (S.objPreimage N) ≅ N := S.objObjPreimageIso N
  have h₁ : Function.Bijective fun g : P ⟶ S.objPreimage N ↦ S.map g ≫ e.hom :=
    e.homToEquiv.bijective.comp ⟨S.map_injective, S.map_surjective⟩
  let i := (F.commShiftIso n).symm.app (S.objPreimage N) ≪≫ F.mapIso e
  refine (Function.Bijective.of_comp_iff _ h₁).1 ((congrArg Function.Bijective
    (funext fun g ↦ ?_)).mpr ((i.homToEquiv (Z := K)).bijective.comp (hη _)))
  have h : (shiftFunctor D n).map (F.map g) ≫ (F.commShiftIso n).inv.app (S.objPreimage N) =
      (F.commShiftIso n).inv.app P ≫ F.map (S.map g) := (F.commShiftIso n).inv.naturality g
  change (η ≫ (F.commShiftIso n).inv.app P) ≫ F.map (S.map g ≫ e.hom) =
    (η ≫ (shiftFunctor D n).map (F.map g)) ≫ (F.commShiftIso n).inv.app _ ≫ F.map e.hom
  rw [F.map_comp, Category.assoc, Category.assoc, reassoc_of% h]

end CategoryTheory.Functor
