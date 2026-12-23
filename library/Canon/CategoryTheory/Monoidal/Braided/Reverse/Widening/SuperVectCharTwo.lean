import Canon.CategoryTheory.Monoidal.Braided.Reverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Basic


namespace SuperVectCharTwoWidening

open CategoryTheory MonoidalCategory GradedObject.Monoidal

theorem braiding_odd_odd_zmodTwo (X Y : SuperVect (ZMod 2)) :
    ιTensorObj (C := ModuleCat (ZMod 2)) X Y 1 1 0 (rfl : (1 : ZMod 2) + 1 = 0) ≫
        (β_ X Y).hom 0 =
      (β_ ((X : GradedObject (ZMod 2) (ModuleCat (ZMod 2))) 1)
          ((Y : GradedObject (ZMod 2) (ModuleCat (ZMod 2))) 1)).hom ≫
        ιTensorObj (C := ModuleCat (ZMod 2)) Y X 1 1 0 (rfl : (1 : ZMod 2) + 1 = 0) ∧
      ringChar (ZMod 2) = 2 ∧ (2 : ZMod 2) = 0 := by
  refine ⟨?_, ZMod.ringChar_zmod_n 2, rfl⟩
  have h11 : (1 : ZMod 2).val * (1 : ZMod 2).val = 1 := rfl
  have hneg : (-1 : ZMod 2) = 1 := rfl
  have key (X Y : GradedObject (ZMod 2) (ModuleCat (ZMod 2))) [GradedObject.HasTensor X Y]
      [GradedObject.HasTensor Y X] :
      ιTensorObj X Y 1 1 0 (rfl : (1 : ZMod 2) + 1 = 0) ≫
        (SuperVect.koszulBraiding (ZMod 2) X Y).hom 0 =
      (β_ (X 1) (Y 1)).hom ≫ ιTensorObj Y X 1 1 0 (rfl : (1 : ZMod 2) + 1 = 0) := by
    simp only [SuperVect.koszulBraiding, ι_tensorObjDesc, h11, pow_one,
      hneg, one_smul]
  exact key X Y

theorem not_finite_polynomial_object :
    ¬ Module.Finite ℚ ((fun _ => ModuleCat.of ℚ (Polynomial ℚ) : SuperVect ℚ) 0) :=
  Polynomial.not_finite

end SuperVectCharTwoWidening
