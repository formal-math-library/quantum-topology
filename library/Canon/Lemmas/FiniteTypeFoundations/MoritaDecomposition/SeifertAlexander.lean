import Canon.Lemmas.Alexander.SeifertNormalized
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.Homology
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.SecondJohnsonQuotient

/-!
# The Casson term of a Seifert matrix of a symplectic system

For an integral matrix `V` of size `2 h` with `V - Vᵀ` plus or minus the symplectic form, the
normalised Seifert determinant `T ^ (-h) det (T V - Vᵀ)` has half second derivative
`h / 4 - tr ((P S)²) / 2` at `1`, `P` the bivector of a system and `S` the symmetrised form
whose pullback `V` is.

## Main results

* `FiniteTypeFoundations.det_omegaMatrix`: the symplectic form has determinant one.
* `FiniteTypeFoundations.half_derivative_seifertDet`: the value.
* `FiniteTypeFoundations.det_sub_transpose_reindex`,
  `FiniteTypeFoundations.seifertDet_reindex`: passage to `Fin (2 h)`.
-/

open scoped Matrix LaurentPolynomial
open Matrix LaurentPolynomial

noncomputable section

namespace FiniteTypeFoundations

open MoritaCore (omegaMatrix)

variable {g h : ℕ}

/-- The integral and the rational symplectic matrices agree. -/
theorem omegaMatrix_map (h : ℕ) : (omegaMatrix h).map (Int.cast : ℤ → ℚ) = omega h := by
  ext (i | i) (j | j) <;>
    simp [omegaMatrix, omega, Matrix.J, Matrix.one_apply]

/-- The integral matrix squares to `-1`. -/
theorem omegaMatrix_mul_omegaMatrix (h : ℕ) : omegaMatrix h * omegaMatrix h = -1 := by
  simp [omegaMatrix, Matrix.J_squared]

/-- The determinant of the symplectic form is one. -/
theorem det_omegaMatrix (h : ℕ) : (omegaMatrix h).det = 1 := by
  have e : omegaMatrix h = Matrix.fromBlocks 1 1 0 1 * Matrix.fromBlocks 1 0 (-1) 1 *
      Matrix.fromBlocks 1 1 0 1 := by
    simp [omegaMatrix, Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂]
  simp

/-- The square of an integral unit is one. -/
theorem units_sq_int (σ : ℤˣ) : (σ : ℤ) ^ 2 = 1 := by
  rw [← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one]

/-- A unit multiple of the symplectic form has determinant one. -/
theorem det_units_smul_omegaMatrix (h : ℕ) (σ : ℤˣ) : ((σ : ℤ) • omegaMatrix h).det = 1 := by
  rw [Matrix.det_smul, det_omegaMatrix, mul_one, Fintype.card_sum, Fintype.card_fin, ← two_mul,
    pow_mul, units_sq_int, one_pow]

/-- The Laurent polynomial `T ^ (-h) det (T V - Vᵀ)`. -/
def seifertDet (V : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) : ℤ[T;T⁻¹] :=
  T (-(h : ℤ)) * ((T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C).det

/-- **The value**: half the second derivative at `1` of the Seifert determinant. -/
theorem half_derivative_seifertDet (Θ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ)
    (W : Matrix (Fin g ⊕ Fin g) (Fin h ⊕ Fin h) ℚ)
    (V : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) (σ : ℤˣ)
    (hskew : V - Vᵀ = (σ : ℤ) • omegaMatrix h) (hV : V.map (Int.cast : ℤ → ℚ) = Wᵀ * Θ * W) :
    ((eval₂ (RingHom.id ℤ) 1 (derivative (derivative (seifertDet V))) : ℤ) : ℚ) / 2 =
      (h : ℚ) / 4 -
        (systemBivector W * symmetrization Θ *
          (systemBivector W * symmetrization Θ)).trace / 2 := by
  set M : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ := (σ : ℤ) • (omegaMatrix h * V) with hM
  have hσσ : (σ : ℤ) * (σ : ℤ) = 1 := by rw [← sq, units_sq_int]
  have hfac : (T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C =
      ((σ : ℤ) • omegaMatrix h).map C *
        (1 + (1 - T 1 : ℤ[T;T⁻¹]) • M.map (algebraMap ℤ ℤ[T;T⁻¹])) := by
    have hC : (algebraMap ℤ ℤ[T;T⁻¹] : ℤ → ℤ[T;T⁻¹]) = (C : ℤ →+* ℤ[T;T⁻¹]) := rfl
    have hJM : ((σ : ℤ) • omegaMatrix h) * M = -V := by
      rw [hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hσσ, one_smul, ← Matrix.mul_assoc,
        omegaMatrix_mul_omegaMatrix, Matrix.neg_mul, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hC, ← Matrix.map_mul, hJM, ← hskew,
      Matrix.map_sub C (map_sub C), Matrix.map_neg C (map_neg C)]
    module
  have hdet : ((T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C).det =
      (1 + (1 - T 1 : ℤ[T;T⁻¹]) • M.map (algebraMap ℤ ℤ[T;T⁻¹])).det := by
    rw [hfac, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      det_units_smul_omegaMatrix, map_one, one_mul]
  rw [seifertDet, hdet, eval₂_one_derivative_derivative_T_mul_det]
  have key := seifert_trace_eq Θ W _ hV ((σ : ℤ) : ℚ) (by exact_mod_cast (units_sq_int σ))
    (by
      have := congrArg (fun A : Matrix _ _ ℤ => A.map (Int.cast : ℤ → ℚ)) hskew
      simp only [Matrix.map_sub _ (Int.cast_sub (R := ℚ)), Matrix.transpose_map] at this ⊢
      rw [this, ← omegaMatrix_map]
      ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul])
  rw [← key]
  have hmap : M.map (Int.cast : ℤ → ℚ) =
      ((σ : ℤ) : ℚ) • (omega h * V.map (Int.cast : ℤ → ℚ)) := by
    have hm : (omegaMatrix h * V).map (Int.cast : ℤ → ℚ) = omega h * V.map (Int.cast : ℤ → ℚ) := by
      rw [← omegaMatrix_map]
      exact Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [hM, ← hm]
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have ht : ((M.trace : ℤ) : ℚ) = (M.map (Int.cast : ℤ → ℚ)).trace :=
    AddMonoidHom.map_trace (Int.castAddHom ℚ) M
  have ht2 : (((M * M).trace : ℤ) : ℚ) =
      (M.map (Int.cast : ℤ → ℚ) * M.map (Int.cast : ℤ → ℚ)).trace := by
    rw [show M.map (Int.cast : ℤ → ℚ) * M.map (Int.cast : ℤ → ℚ) =
      (M * M).map (Int.cast : ℤ → ℚ) from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm]
    exact AddMonoidHom.map_trace (Int.castAddHom ℚ) _
  push_cast
  rw [ht, ht2, hmap]

/-- The index map from `Fin (2 h)` to the two halves. -/
def halves (h : ℕ) : Fin h ⊕ Fin h ≃ Fin (2 * h) :=
  finSumFinEquiv.trans (finCongr (two_mul h).symm)

/-- The reindexed matrix still has unimodular skew part. -/
theorem det_sub_transpose_reindex {V : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ} {σ : ℤˣ}
    (hskew : V - Vᵀ = (σ : ℤ) • omegaMatrix h) :
    (Matrix.reindex (halves h) (halves h) V -
      (Matrix.reindex (halves h) (halves h) V)ᵀ).det = 1 := by
  rw [Matrix.transpose_reindex, ← det_units_smul_omegaMatrix h σ, ← hskew,
    ← Matrix.det_reindex_self (halves h) (V - Vᵀ)]
  rfl

/-- The Seifert determinant of the reindexed matrix is the same. -/
theorem seifertDet_reindex (V : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) :
    (T (-(h : ℤ)) : ℤ[T;T⁻¹]) *
        ((T 1 : ℤ[T;T⁻¹]) • (Matrix.reindex (halves h) (halves h) V).map C -
          (Matrix.reindex (halves h) (halves h) V)ᵀ.map C).det = seifertDet V := by
  rw [seifertDet, ← Matrix.det_reindex_self (halves h) ((T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C)]
  rfl

/-- The Seifert determinant is Conway-normalised. -/
theorem isConwayNormalized_seifertDet {V : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ} {σ : ℤˣ}
    (hskew : V - Vᵀ = (σ : ℤ) • omegaMatrix h) : Alexander.IsConwayNormalized (seifertDet V) := by
  rw [← seifertDet_reindex]
  exact (Alexander.isConwayNormalized_det_seifert _ (det_sub_transpose_reindex hskew)).1

end FiniteTypeFoundations
