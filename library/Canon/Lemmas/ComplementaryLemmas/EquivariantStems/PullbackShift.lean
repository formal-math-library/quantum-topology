import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Shift.Pullback

/-!
# Functors into a category with a pulled back shift

A functor commutes with a shift that is pulled back along a homomorphism if it commutes, compatibly
with zero and sums, with the values of the shift at the images.
-/

open CategoryTheory

namespace ComplementaryLemmas.EquivariantStems

variable {C D : Type*} [Category* C] [Category* D] {A B : Type*} [AddMonoid A] [AddMonoid B]
  [HasShift C A] [HasShift D B]

/-- The functor, with the pulled back shift on its target. -/
def toPullback (F : C ⥤ D) (φ : A →+ B) : C ⥤ PullbackShift D φ := F

lemma pullback_add_inv_app (φ : A →+ B) (a b : A) (Y : PullbackShift D φ) :
    (shiftFunctorAdd (PullbackShift D φ) a b).inv.app Y =
      (shiftFunctorAdd' D (φ a) (φ b) (φ (a + b)) (map_add φ a b).symm).inv.app Y := by
  rw [← shiftFunctorAdd'_eq_shiftFunctorAdd,
    pullbackShiftFunctorAdd'_inv_app φ Y a b _ rfl _ _ _ rfl rfl rfl]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id]

/-- A functor that commutes with the shift by `a` up to the shift by `φ a` commutes with the pulled
back shift. -/
@[reducible] noncomputable def commShiftOfPullback (F : C ⥤ D) (φ : A →+ B)
    (e : ∀ a, shiftFunctor C a ⋙ F ≅ F ⋙ shiftFunctor D (φ a))
    (h0 : ∀ X, (e 0).hom.app X = F.map ((shiftFunctorZero C A).hom.app X) ≫
      (shiftFunctorZero' D (φ 0) (map_zero φ)).inv.app (F.obj X))
    (hadd : ∀ a b X, (e (a + b)).hom.app X = F.map ((shiftFunctorAdd C a b).hom.app X) ≫
      (e b).hom.app (X⟦a⟧) ≫ ((e a).hom.app X)⟦φ b⟧' ≫
        (shiftFunctorAdd' D (φ a) (φ b) (φ (a + b)) (map_add φ a b).symm).inv.app (F.obj X)) :
    (toPullback F φ).CommShift A where
  commShiftIso a := e a
  commShiftIso_zero := by
    ext X
    refine (h0 X).trans ?_
    rw [Functor.CommShift.isoZero_hom_app, pullbackShiftFunctorZero'_inv_app]
    exact congrArg _ (Category.comp_id _).symm
  commShiftIso_add a b := by
    ext X
    refine ((hadd a b X).trans ?_).trans
      (Functor.CommShift.isoAdd_hom_app (F := toPullback F φ) (e a) (e b) X).symm
    rw [pullback_add_inv_app]
    rfl

end ComplementaryLemmas.EquivariantStems
