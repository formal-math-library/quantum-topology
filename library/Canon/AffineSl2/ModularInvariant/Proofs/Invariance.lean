import Canon.AffineSl2.ModularInvariant.Statements
import Canon.Lemmas.ModularInvariant.SlTwo.Invariance
import Canon.Lemmas.ModularInvariant.SlTwo.InvarianceExceptional
import Canon.Lemmas.ModularInvariant.SlTwo.MatrixCandidates

/-!
# Proofs that the matrices of types `A`, `D` and `E` are modular invariants

The matrices are those of the invariant functions on shifted labels.
-/

open Finset Matrix ModularInvariant.SlTwo

namespace AffineSl2

/-- **Type A.** The identity matrix is a modular invariant.

Route: the identity on shifted labels is invariant, `isInvariant_candA`.  Departure: checked
directly, where the source takes the invariant of the modular category of local modules over an
algebra, by its Theorems 4.5 and 6.1, and compares with the list of Cappelli, Itzykson and Zuber. -/
theorem isModularInvariant_one_proved (k : ℕ) (_hk : 1 ≤ k) :
    IsModularInvariant k (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
  rw [← toMatrix_candA]
  exact isModularInvariant_toMatrix (isInvariant_candA _)

/-- **Type D.** The matrix of type `D` is a modular invariant at every positive even level.

Route: `isInvariant_candD`, by the sign `sn_natCast_sub_mul` of the reflected sine kernel.
Departure: checked directly, in place of the local modules over an algebra of the source's Theorems
4.5 and 6.1, of the constructions by simple currents and of the list of Cappelli, Itzykson and
Zuber. -/
theorem isModularInvariant_dSeriesMatrix_proved (k : ℕ) (hk : 2 ≤ k) (heven : Even k) :
    IsModularInvariant k (dSeriesMatrix k) := by
  rw [← toMatrix_candD heven]
  exact isModularInvariant_toMatrix
    (isInvariant_candD (by rw [Nat.even_iff] at heven; omega) (by omega))

/-- **Type E.** The exceptional matrices are modular invariants of neither type `A` nor type
`D`.

Route: `isInvariant_candE6`, `isInvariant_candE7` and `isInvariant_candE8`, by
`isInvariant_of_defect`, which makes commutation with `S` a finite computation with integers.
Departure: checked directly, in place of the local modules over an algebra of the source's Theorems
4.5 and 6.1 and of the list of Cappelli, Itzykson and Zuber. -/
theorem isModularInvariant_exceptional_proved :
    (IsModularInvariant 10 exceptionalE6 ∧ exceptionalE6 ≠ 1 ∧
        exceptionalE6 ≠ dSeriesMatrix 10) ∧
      (IsModularInvariant 16 exceptionalE7 ∧ exceptionalE7 ≠ 1 ∧
        exceptionalE7 ≠ dSeriesMatrix 16) ∧
      IsModularInvariant 28 exceptionalE8 ∧ exceptionalE8 ≠ 1 ∧
        exceptionalE8 ≠ dSeriesMatrix 28 := by
  rw [← toMatrix_candD (k := 10) (by decide), ← toMatrix_candD (k := 16) (by decide),
    ← toMatrix_candD (k := 28) (by decide), ← toMatrix_candA, ← toMatrix_candA, ← toMatrix_candA,
    ← toMatrix_candE6, ← toMatrix_candE7, ← toMatrix_candE8]
  have key : ∀ {k : ℕ} {z w : ℕ → ℕ → ℤ} (a b : Fin (k + 1)),
      z (a + 1) (b + 1) ≠ w (a + 1) (b + 1) →
      toMatrix k z ≠ toMatrix k w := by
    intro k z w a b h e
    have e' := congrFun (congrFun e a) b
    simp only [toMatrix, Matrix.of_apply] at e'
    exact h (by exact_mod_cast e')
  exact ⟨⟨isModularInvariant_toMatrix isInvariant_candE6,
      key ⟨0, by norm_num⟩ ⟨6, by norm_num⟩ (by decide),
      key ⟨0, by norm_num⟩ ⟨6, by norm_num⟩ (by decide)⟩,
    ⟨isModularInvariant_toMatrix isInvariant_candE7,
      key ⟨2, by norm_num⟩ ⟨8, by norm_num⟩ (by decide),
      key ⟨2, by norm_num⟩ ⟨8, by norm_num⟩ (by decide)⟩,
    isModularInvariant_toMatrix isInvariant_candE8,
      key ⟨0, by norm_num⟩ ⟨10, by norm_num⟩ (by decide),
      key ⟨0, by norm_num⟩ ⟨10, by norm_num⟩ (by decide)⟩

end AffineSl2
