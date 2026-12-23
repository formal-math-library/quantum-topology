import Canon.Burau.RowReduced

/-!
# The matrices of the reduced Burau representation in another basis

Chmutov, Duzhin and Mostovoy write the reduced Burau representation in the basis `t e_l - e_{l+1}`.
There the matrix of a generator has `1`, `-t`, `t` in one row.  `Burau.rowReducedBurau` has `t`,
`-t`, `1` instead, because its basis vectors are multiplied by powers of `t`.

## Main results

* `Checks.BurauRowForm.rowReducedBurau_mul_diagonal`: the diagonal matrix of these powers conjugates
  one form of the matrix of a generator into the other.
* `Checks.BurauRowForm.exists_conj`: so the two representations are conjugate.
-/

open LaurentPolynomial Matrix

namespace Checks.BurauRowForm

/-- The matrix of the generator `σ i` in the basis `t e_l - e_{l+1}`: the identity matrix with `1`,
`-t`, `t` in its row `i`, around the diagonal. -/
noncomputable def generatorMatrix (m : ℕ) (i : Fin (m - 1)) :
    Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ) :=
  Matrix.of fun k l =>
    if k = i then
      if l.val + 1 = i.val then 1 else if l = i then -T 1
      else if l.val = i.val + 1 then T 1 else 0
    else if k = l then 1 else 0

/-- **Rescaling the basis by powers of `t` turns one row form of the reduced Burau representation
into the other.** -/
theorem rowReducedBurau_mul_diagonal (m : ℕ) (i : Fin (m - 1)) :
    (Burau.rowReducedBurau m (Braid.BraidGroup.σ i)).val * diagonal (fun l => T (l.val : ℤ)) =
      diagonal (fun l => T (l.val : ℤ)) * generatorMatrix m i := by
  refine Matrix.ext fun k l => ?_
  rw [mul_diagonal, diagonal_mul, Burau.rowReducedBurau, Braid.BraidGroup.lift_σ,
    IsUnit.unit_spec]
  simp only [Burau.rowReducedGeneratorMatrix, generatorMatrix, of_apply]
  split_ifs with h1 h2 h3 h4 h5
  · rw [← T_add, h1, ← h2, mul_one]
    push_cast
    rw [add_comm]
  · rw [h1, h3, mul_comm]
  · rw [one_mul, ← T_add, h1, h4]
    push_cast
    rfl
  · simp
  · rw [h5, mul_comm]
  · simp

/-- The diagonal matrix of the powers of `t` is invertible. -/
noncomputable def scaling (m : ℕ) : GL (Fin (m - 1)) (LaurentPolynomial ℤ) where
  val := diagonal fun l => T (l.val : ℤ)
  inv := diagonal fun l => T (-(l.val : ℤ))
  val_inv := by simp only [diagonal_mul_diagonal, ← T_add, add_neg_cancel, T_zero, diagonal_one]
  inv_val := by simp only [diagonal_mul_diagonal, ← T_add, neg_add_cancel, T_zero, diagonal_one]

/-- **The representation of the braid group with the matrices of Chmutov, Duzhin and Mostovoy** is
conjugate to `Burau.rowReducedBurau`. -/
theorem exists_conj (m : ℕ) :
    ∃ ρ : Braid.BraidGroup m →* GL (Fin (m - 1)) (LaurentPolynomial ℤ),
      (∀ i, (ρ (Braid.BraidGroup.σ i)).val = generatorMatrix m i) ∧
        ∀ g, Burau.rowReducedBurau m g = scaling m * ρ g * (scaling m)⁻¹ := by
  refine ⟨(MulAut.conj (scaling m)⁻¹).toMonoidHom.comp (Burau.rowReducedBurau m), fun i => ?_,
    fun g => ?_⟩
  · change (scaling m)⁻¹.val * (Burau.rowReducedBurau m (Braid.BraidGroup.σ i)).val *
      (scaling m)⁻¹⁻¹.val = _
    rw [inv_inv, mul_assoc]
    exact (congrArg _ (rowReducedBurau_mul_diagonal m i)).trans (Units.inv_mul_cancel_left _ _)
  · simp [mul_assoc]

end Checks.BurauRowForm
