import Canon.Bridge.Proofs.QuantumGroup.ComplexDeformation.Braiding

/-!
# The weight forms of two matching data whose symmetrisers have greatest common divisor one

The scaled form on weights is the determinant of the Cartan matrix times the normalised form of
the older part of the library. No symmetriser has to be one.

## Main results

* `Export.WeightFormGcd.index_mul_weightForm`
-/

noncomputable section

open Matrix QuantumGroup Bridge.ComplexDeformation

namespace Export.WeightFormGcd

variable {I : Type*} [Fintype I] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {C : CartanDatum ι} {D : Canon.CartanDatum I} {e : I ≃ ι}

/-- The forms on the weights of two matching data agree. -/
theorem index_mul_weightForm (h : IsDatumMatch D C e) (hD : D.IsFiniteType)
    (hd : Finset.univ.gcd D.d = 1) (μ ν : I → ℤ) :
    (C.index : ℚ) * D.weightForm μ ν =
      C.scaledWeightForm (reindexWeight e μ) (reindexWeight e ν) := by
  let := Classical.decEq I
  set q : I → ℚ := fun i => (D.d i : ℚ) * ν i
  set A : Matrix I I ℚ := (C.cartan.submatrix e e).map (Int.castRingHom ℚ)
  set B : Matrix I I ℚ := (C.cartan.adjugate.submatrix e e).map (Int.castRingHom ℚ)
  have hdot : D.dotMatrix = Matrix.diagonal (fun i => (D.d i : ℚ)) * A := by
    ext i j
    simp [Canon.CartanDatum.dotMatrix, Canon.CartanDatum.dot, A, Matrix.diagonal_mul, h.cartan]
  have hAB : A * B = (C.index : ℚ) • 1 := by
    rw [← Matrix.map_mul, Matrix.submatrix_mul_equiv, Matrix.mul_adjugate]
    ext i j
    rcases eq_or_ne i j with rfl | hij <;>
      simp [CartanDatum.index, ← Matrix.diagonal_intCast, *]
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit_dotMatrix
  have hsolve : D.dotMatrix *ᵥ (B *ᵥ fun i => (ν i : ℚ)) = (C.index : ℚ) • q := by
    rw [hdot, ← Matrix.mulVec_mulVec _ _ A, Matrix.mulVec_mulVec _ A, hAB,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
    congr 1
    funext i
    simp [q, Matrix.mulVec_diagonal]
  have hinv : (C.index : ℚ) • (D.dotMatrix⁻¹ *ᵥ q) = B *ᵥ fun i => (ν i : ℚ) := by
    rw [← Matrix.mulVec_smul, ← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  rw [Canon.CartanDatum.weightForm, Canon.CartanDatum.symmetriserGcd, hd, Nat.cast_one, div_one,
    ← smul_eq_mul, ← dotProduct_smul]
  simp only [show (fun i => ((D.d i : ℚ) * ν i)) = q from rfl]
  convert congrArg (fun v => (fun i => ((D.d i : ℚ) * μ i)) ⬝ᵥ v) hinv using 1
  simp only [CartanDatum.scaledWeightForm, dotProduct, Matrix.mulVec, B, ← e.sum_comp,
    Matrix.map_apply, Matrix.submatrix_apply, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, eq_intCast, h.d_eq, reindexWeight_apply, Equiv.symm_apply_apply,
    Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Export.WeightFormGcd

end
