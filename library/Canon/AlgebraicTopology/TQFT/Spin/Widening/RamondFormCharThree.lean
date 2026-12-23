import Canon.AlgebraicTopology.TQFT.Spin
import Mathlib.Algebra.Field.ZMod


namespace SpinWidening.RamondForm

local instance neZero_two_zmod_three : NeZero (2 : ZMod 3) := ⟨by decide⟩

theorem nondegenerate_mul_smul {K : Type*} [Field K] (c : K) (hc : c ≠ 0) :
    ((LinearMap.mul K K).compr₂ (c⁻¹ • LinearMap.id)).Nondegenerate :=
  ⟨fun x hx => by simpa [hc] using hx 1, fun y hy => by simpa [hc] using hy 1⟩

def arfAlgebra {K : Type*} [Field K] [NeZero (2 : K)] (c : K) (hc : c ≠ 0) :
    SpinClosedAlgebra K K K where
  traceMap := c⁻¹ • LinearMap.id
  grading := -LinearMap.id
  pairing := LinearMap.mul K K
  finite_ns := inferInstance
  finite_r := inferInstance
  nondegenerate_ns := nondegenerate_mul_smul c hc
  grading_grading x := by simp
  pairing_grading x y := by simp
  pairing_smul a x y := by simp [mul_assoc]
  pairing_smul_right a x y := by simp [mul_left_comm]
  pairing_assoc x y z := by simp only [LinearMap.mul_apply', smul_eq_mul]; ring
  pairing_comm x y := mul_comm x y
  nondegenerate_r := nondegenerate_mul_smul c hc
  euler_eq := rfl

def arfThree : SpinClosedAlgebra (ZMod 3) (ZMod 3) (ZMod 3) := arfAlgebra 2 (NeZero.ne 2)

theorem arfThree_pairing_ramondForm :
    arfThree.pairing 1 1 = 1 ∧ arfThree.ramondForm 1 1 = 2 := by
  refine ⟨by simp [arfThree, arfAlgebra], ?_⟩
  simp only [arfThree, arfAlgebra, SpinClosedAlgebra.ramondForm, LinearMap.compr₂_apply,
    LinearMap.mul_apply', LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
  exact inv_eq_of_mul_eq_one_right (by decide)

theorem arfThree_ramondForm_nondegenerate : arfThree.ramondForm.Nondegenerate :=
  arfThree.nondegenerate_r

theorem not_charZero_zmod_three : ¬ CharZero (ZMod 3) := by
  intro h
  have h3 : ((3 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3) := by decide
  exact absurd (Nat.cast_injective h3) (by decide)

theorem widening :
    (∃ A : SpinClosedAlgebra (ZMod 3) (ZMod 3) (ZMod 3),
      A.ramondForm.Nondegenerate ∧ A.ramondForm 1 1 = 2) ∧ ¬ CharZero (ZMod 3) :=
  ⟨⟨arfThree, arfThree_ramondForm_nondegenerate, arfThree_pairing_ramondForm.2⟩,
    not_charZero_zmod_three⟩

end SpinWidening.RamondForm
