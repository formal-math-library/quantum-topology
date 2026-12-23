import Mathlib.Algebra.Group.Int.Defs
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Shift.CommShift

universe v u

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.TrivialShift

variable (C : Type u) [Category.{v} C]

/-- The shift by the identity functors. -/
def core : ShiftMkCore C ℤ where
  F _ := 𝟭 C
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm

@[implicit_reducible]
def hasShift : HasShift C ℤ := hasShiftMk C ℤ (core C)

attribute [local instance] hasShift

lemma shiftFunctorAdd_hom_app (a b : ℤ) (X : C) : (shiftFunctorAdd C a b).hom.app X = 𝟙 X := by
  rw [ShiftMkCore.shiftFunctorAdd_eq]
  rfl

lemma shiftFunctorAdd_inv_app (a b : ℤ) (X : C) : (shiftFunctorAdd C a b).inv.app X = 𝟙 X := by
  rw [ShiftMkCore.shiftFunctorAdd_eq]
  rfl

lemma shiftFunctorZero_hom_app (X : C) : (shiftFunctorZero C ℤ).hom.app X = 𝟙 X := by
  rw [ShiftMkCore.shiftFunctorZero_eq]
  rfl

lemma shiftFunctorZero_inv_app (X : C) : (shiftFunctorZero C ℤ).inv.app X = 𝟙 X := by
  rw [ShiftMkCore.shiftFunctorZero_eq]
  rfl

lemma shiftFunctorAdd'_hom_app (a b c : ℤ) (h : a + b = c) (X : C) :
    (shiftFunctorAdd' C a b c h).hom.app X = 𝟙 X := by
  subst h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd, shiftFunctorAdd_hom_app]

lemma shiftFunctorZero'_hom_app (a : ℤ) (h : a = 0) (X : C) :
    (shiftFunctorZero' C a h).hom.app X = 𝟙 X := by
  subst h
  simp only [shiftFunctorZero', eqToIso_refl, Iso.refl_trans]
  exact shiftFunctorZero_hom_app C X

variable {C}

/-- Every functor commutes with the identity. -/
@[implicit_reducible]
def commShift (F : C ⥤ C) : F.CommShift ℤ where
  commShiftIso _ := NatIso.ofComponents (fun X => Iso.refl (F.obj X)) fun f =>
    (Category.comp_id (F.map f)).trans (Category.id_comp (F.map f)).symm
  commShiftIso_zero := by
    ext X
    rw [Functor.CommShift.isoZero_hom_app, shiftFunctorZero_hom_app, shiftFunctorZero_inv_app]
    exact ((Category.comp_id (F.map (𝟙 X))).trans (F.map_id X)).symm
  commShiftIso_add a b := by
    ext X
    rw [Functor.CommShift.isoAdd_hom_app, shiftFunctorAdd_hom_app, shiftFunctorAdd_inv_app]
    refine Eq.symm ?_
    change F.map (𝟙 X) ≫ 𝟙 (F.obj X) ≫ 𝟙 (F.obj X) ≫ 𝟙 (F.obj X) = 𝟙 (F.obj X)
    simp

attribute [local instance] commShift

lemma commShiftIso_hom_app (F : C ⥤ C) (a : ℤ) (X : C) :
    (F.commShiftIso a).hom.app X = 𝟙 (F.obj X) :=
  rfl

end ComplementaryLemmas.TrivialShift
