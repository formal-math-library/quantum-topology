import Canon.AlgebraicTopology.TQFT.Spin
import Mathlib.Algebra.Field.ZMod


namespace SpinWidening.Euler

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

theorem dualBasis_mul_self {K : Type*} [Field K] (c : K) (hc : c ≠ 0) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (h : ((LinearMap.mul K K).compr₂ (c⁻¹ • LinearMap.id)).Nondegenerate)
    (b : Module.Basis ι K K) (i : ι) :
    LinearMap.BilinForm.dualBasis _ h b i * b i = c := by
  have := LinearMap.BilinForm.apply_dualBasis_left h b i i
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.smul_apply,
    LinearMap.id_apply, smul_eq_mul, if_true] at this
  exact ((inv_mul_eq_one₀ hc).mp this).symm

theorem eulerElement_mul {K : Type*} [Field K] (c : K) (hc : c ≠ 0) (g : K →ₗ[K] K)
    (h : ((LinearMap.mul K K).compr₂ (c⁻¹ • LinearMap.id)).Nondegenerate) :
    (LinearMap.mul K K).eulerElement (c⁻¹ • LinearMap.id) g h = g 1 * c := by
  unfold LinearMap.eulerElement
  have key : ∀ i, (LinearMap.mul K K) (g (LinearMap.BilinForm.dualBasis _ h
      (Module.finBasis K K) i)) (Module.finBasis K K i) = g 1 * c := fun i => by
    have hg : g (LinearMap.BilinForm.dualBasis _ h (Module.finBasis K K) i) =
        LinearMap.BilinForm.dualBasis _ h (Module.finBasis K K) i * g 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [LinearMap.mul_apply', hg, mul_right_comm, dualBasis_mul_self c hc, mul_comm]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Module.finrank_self, one_smul]

def arfThree : SpinClosedAlgebra (ZMod 3) (ZMod 3) (ZMod 3) := arfAlgebra 2 (NeZero.ne 2)

theorem eulerElement_three :
    (LinearMap.mul (ZMod 3) (ZMod 3)).eulerElement ((2 : ZMod 3)⁻¹ • LinearMap.id)
      LinearMap.id (nondegenerate_mul_smul 2 (NeZero.ne 2)) = 2 := by
  rw [eulerElement_mul 2 (NeZero.ne 2)]
  decide

theorem arfThree_euler :
    arfThree.eulerNS = 2 ∧ arfThree.eulerR = 2 ∧ arfThree.eulerOdd = 1 ∧
      arfThree.eulerOdd ≠ arfThree.eulerR := by
  have hns : arfThree.eulerNS = 2 := by
    rw [SpinClosedAlgebra.eulerNS]
    exact (eulerElement_mul 2 (NeZero.ne 2) _ _).trans (by decide)
  have hr : arfThree.eulerR = 2 := by
    rw [SpinClosedAlgebra.eulerR]
    exact (eulerElement_mul 2 (NeZero.ne 2) _ _).trans (by decide)
  have ho : arfThree.eulerOdd = 1 := by
    rw [SpinClosedAlgebra.eulerOdd]
    refine (eulerElement_mul 2 (NeZero.ne 2) _ _).trans ?_
    simp only [arfThree, arfAlgebra, LinearMap.restrictScalars_apply, LinearMap.neg_apply,
      LinearMap.id_apply]
    decide
  refine ⟨hns, hr, ho, ?_⟩
  rw [ho, hr]
  decide

theorem not_charZero_zmod_three : ¬ CharZero (ZMod 3) := by
  intro h
  have h3 : ((3 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3) := by decide
  exact absurd (Nat.cast_injective h3) (by decide)

theorem widening :
    (∃ A : SpinClosedAlgebra (ZMod 3) (ZMod 3) (ZMod 3), A.eulerOdd = 1 ∧ A.eulerR = 2) ∧
      ¬ CharZero (ZMod 3) :=
  ⟨⟨arfThree, arfThree_euler.2.2.1, arfThree_euler.2.1⟩, not_charZero_zmod_three⟩

end SpinWidening.Euler
