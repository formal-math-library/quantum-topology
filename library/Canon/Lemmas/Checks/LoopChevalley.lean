/-
The generators of the Borel algebra in the Chevalley presentation of the quantum loop algebra.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSlTwo
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.QuantumAffineBorel

/-!
# Chevalley relations for the generators of the Borel algebra

The quantum loop algebra has Chevalley generators `e_i`, `f_i`, `k_i^{±1}`.  At the nodes of the
finite diagram `e_i = QuantumAffine.Borel.e C q i` and `k_i^{±1} = QuantumAffine.Borel.k C q (±1) i`
satisfy, with `f_i = x^-_{i,0}`, the relations of this presentation that contain `e_i`.  The
commutator with `f_i` tells `e_i` from its multiple by `k_i`, which satisfies the others.

## Main statements

* `Checks.LoopChevalley.e_commutator_f`
* `Checks.LoopChevalley.k_mul_e_mul_k`
* `Checks.LoopChevalley.qSerre_e`
* `Checks.LoopChevalley.k_mul_e_commutator_f_ne`
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Checks.LoopChevalley

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- `[e_i, f_j] = δ_ij (k_i - k_i⁻¹) / (q_i - q_i⁻¹)`. -/
theorem e_commutator_f (i j : I) :
    (Borel.e C q i : QuantumLoop C q) * toLoop C q (x C q (-1) j 0) -
        toLoop C q (x C q (-1) j 0) * Borel.e C q i =
      if i = j then ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
        ((Borel.k C q 1 i : QuantumLoop C q) - Borel.k C q (-1) i) else 0 := by
  rw [Borel.e, Borel.k, Borel.k, ← map_mul, ← map_mul, ← map_sub, ← map_sub, ← map_smul]
  split_ifs with h
  · rw [← h, x_zero_commutator]
  · rw [x_mul_x_of_ne h, sub_self, map_zero]

/-- `k_i e_j k_i⁻¹ = q_i^{C_ij} e_j`. -/
theorem k_mul_e_mul_k (i j : I) :
    Borel.k C q 1 i * Borel.e C q j * Borel.k C q (-1) i =
      ((qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) • Borel.e C q j := by
  refine Subtype.ext ?_
  change toLoop C q (k C q 1 i) * toLoop C q (x C q 1 j 0) * toLoop C q (k C q (-1) i) =
    ((qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) • toLoop C q (x C q 1 j 0)
  rw [← map_mul, k_mul_x, map_smul, smul_mul_assoc, ← map_mul, mul_assoc, k_mul_k_neg, mul_one,
    Units.val_one, one_mul]

/-- The quantum Serre relation of `e_i` and `e_j` for `i ≠ j`. -/
theorem qSerre_e {i j : I} (h : i ≠ j) :
    qSerre ℂ (qPow C q i) (C.serreExp i j) (Borel.e C q i : QuantumLoop C q) (Borel.e C q j) =
      0 := by
  have := congrArg (toLoop C q) (qSerre_x_zero (C := C) (q := q) 1 h)
  rw [map_zero] at this
  rw [← this]
  simp [qSerre, Borel.e]

/-- For `sl(2)` the element `k e` does not have the commutator with `f` that `e` has. -/
theorem k_mul_e_commutator_f_ne (hq : (q : ℂ) ^ 2 ≠ 1) :
    ((Borel.k CartanDatum.slTwo q 1 0 * Borel.e CartanDatum.slTwo q 0 : borel CartanDatum.slTwo q) :
          QuantumLoop CartanDatum.slTwo q) * toLoop CartanDatum.slTwo q (x _ q (-1) 0 0) -
        toLoop CartanDatum.slTwo q (x _ q (-1) 0 0) *
          (Borel.k CartanDatum.slTwo q 1 0 * Borel.e CartanDatum.slTwo q 0 :
            borel CartanDatum.slTwo q) ≠
      ((qPow CartanDatum.slTwo q 0 : ℂ) - ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ))⁻¹ •
        ((Borel.k CartanDatum.slTwo q 1 0 : QuantumLoop CartanDatum.slTwo q) -
          Borel.k CartanDatum.slTwo q (-1) 0) := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hp : qPow CartanDatum.slTwo q 0 = q := pow_one q
  have hv : (qPow CartanDatum.slTwo q 0 : ℂ) - ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ) ≠ 0 := by
    rw [hp, Units.val_inv_eq_inv_val]
    intro h
    refine hq ?_
    field_simp at h
    linear_combination h
  let φ : QuantumLoop CartanDatum.slTwo q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    RingQuot.liftAlgHom ℂ ⟨evalRep CartanDatum.slTwo q 1 hv, by
      rintro _ _ ⟨rfl, rfl⟩
      simp [evalRep, cHalf, freeC, evalGen]⟩
  have hφ (u) : φ (toLoop CartanDatum.slTwo q u) = evalRep CartanDatum.slTwo q 1 hv u :=
    RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u
  intro h
  have h' := congrFun (congrFun (congrArg φ h) 0) 0
  rw [Subalgebra.coe_mul, Borel.k, Borel.k, Borel.e] at h'
  simp only [map_sub, map_mul, map_smul, hφ] at h'
  rw [hp, Units.val_inv_eq_inv_val] at hv
  simp [evalRep, x, freeX, k, freeK, evalGen, hp, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, inv_mul_cancel₀ hv] at h'
  exact hq (by rw [h']; simp)

end Checks.LoopChevalley
