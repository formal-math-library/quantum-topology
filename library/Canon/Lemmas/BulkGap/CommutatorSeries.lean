/-
The Heisenberg evolution as the exponential series of the commutator with the Hamiltonian.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg

/-!
# The series of the Heisenberg evolution

The commutator with an element `H` of a C⋆-algebra is a bounded operator, and the evolution
`e^{itH} a e^{-itH}` is the exponential series of this operator.

* `ComparisonTheorems.BulkGap.commutatorMap`: the commutator with `H`.
* `ComparisonTheorems.BulkGap.hasSum_heisenberg`: the evolution as a series of iterated commutators.
-/

open LatticeDynamics
open scoped Nat

namespace ComparisonTheorems.BulkGap

variable {A : Type*} [CStarAlgebra A]

/-- The commutator `a ↦ H a - a H` with `H`. -/
noncomputable def commutatorMap (H : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A H - (ContinuousLinearMap.mul ℂ A).flip H

/-- The commutator, applied. -/
theorem commutatorMap_apply (H a : A) : commutatorMap H a = H * a - a * H := rfl

/-- The exponential of an operator whose powers take `b` to the image of the powers of `x`. -/
theorem exp_apply_eq {T m : A →L[ℂ] A} {x b : A} (h : ∀ n, (T ^ n) b = m (x ^ n)) :
    NormedSpace.exp T b = m (NormedSpace.exp x) := by
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL
    (ContinuousLinearMap.apply ℂ A b)).unique ?_
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).mapL m).congr_fun fun n => ?_
  simp [h]

/-- **The evolution as a series of iterated commutators.** -/
theorem hasSum_heisenberg (H : A) (t : ℝ) (a : A) :
    HasSum (fun n : ℕ => ((n ! : ℂ)⁻¹ * (Complex.I * t) ^ n) • (commutatorMap H ^ n) a)
      (heisenberg H t a) := by
  set x : A := (Complex.I * t : ℂ) • H with hx
  set L : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A x
  set R : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A).flip (-x)
  have hLn : ∀ (b : A) (n : ℕ), (L ^ n) b = (ContinuousLinearMap.mul ℂ A).flip b (x ^ n) :=
    fun b n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']; exact (mul_assoc _ _ _).symm
  have hRn : ∀ (b : A) (n : ℕ), (R ^ n) b = ContinuousLinearMap.mul ℂ A b ((-x) ^ n) :=
    fun b n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ]; exact mul_assoc _ _ _
  have hsum : (Complex.I * t : ℂ) • commutatorMap H = L + R := ContinuousLinearMap.ext fun b => by
    simp [L, R, hx, commutatorMap_apply, sub_eq_add_neg]
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((Complex.I * t : ℂ) • commutatorMap H)).mapL (ContinuousLinearMap.apply ℂ A a)
  let +nondep : NormedAlgebra ℚ (A →L[ℂ] A) := .restrictScalars ℚ ℂ _
  have hexp : NormedSpace.exp ((Complex.I * t : ℂ) • commutatorMap H) a = heisenberg H t a := by
    rw [hsum, NormedSpace.exp_add_of_commute
      (ContinuousLinearMap.ext fun b => (mul_assoc x b (-x)).symm : Commute L R),
      mul_apply_eq_comp, exp_apply_eq (hRn a), exp_apply_eq (hLn _)]
    exact (mul_assoc _ _ _).symm
  rw [← hexp]
  refine h.congr_fun fun n => ?_
  have hpow : (((Complex.I * t : ℂ) • commutatorMap H) ^ n) a =
      (Complex.I * t : ℂ) ^ n • (commutatorMap H ^ n) a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, smul_apply, map_smul, smul_smul, ← pow_succ',
        pow_succ' (commutatorMap H), mul_apply_eq_comp]
  show _ = (n ! : ℂ)⁻¹ • (((Complex.I * t : ℂ) • commutatorMap H) ^ n) a
  rw [hpow, smul_smul]

end ComparisonTheorems.BulkGap
