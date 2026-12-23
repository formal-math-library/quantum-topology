/-
The coefficients of Labastida, Mariño, Ooguri and Vafa between a row and any diagram.
-/
import Canon.Lemmas.LMOV.Families
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Lemmas.SymmetricFunction.PowerSumDual
import Canon.Lemmas.SymmetricFunction.SmallDiagrams

/-!
# The transition coefficients of a row

The coefficient `M_(AB)` for a diagram `A` with one row is the Schur function of `B` at the power
sums `q⁻ⁿ - qⁿ`.  It vanishes unless `B` is a hook, and for a hook it is a monomial times the
difference `q⁻¹ - q`.

## Main results

* `Checks.TransitionHook.transitionCoefficient_row`: the coefficient as a value of a Schur function.
* `Checks.TransitionHook.transitionCoefficient_row_eq`: its value.
-/

open Homfly SymmetricFunction JacobiTrudi LMOV

noncomputable section

namespace Checks.TransitionHook

section Determinant

variable {C : Type*} [CommRing C]

/-- The complete functions at the power sums `xⁿ - (-y)ⁿ`. -/
def hookSeq (x y : C) : ℕ → C
  | 0 => 1
  | n + 1 => x ^ n * (x + y)

/-- The columns of a Jacobi–Trudi matrix of `hookSeq x y`, after `x` times the column before has
been taken off. -/
def hookDiff (y : C) (p : ℤ) : C :=
  if p = 1 then y else if p = 0 then 1 else 0

/-- Taking off `x` times the column before. -/
theorem extend_hookSeq (x y : C) (p : ℤ) :
    extend (hookSeq x y) (p + 1) = hookDiff y (p + 1) + x * extend (hookSeq x y) p := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · rw [extend_of_neg _ hp, mul_zero, add_zero]
    rcases eq_or_lt_of_le (Int.lt_iff_add_one_le.1 hp) with h | h
    · simp [h, hookDiff, extend, hookSeq]
    · rw [extend_of_neg _ h, hookDiff, if_neg (by omega), if_neg (by omega)]
  · simp [hookDiff, extend, hookSeq, add_comm]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = n + 1 := ⟨(p - 1).toNat, by omega⟩
    rw [hookDiff, if_neg (by omega), if_neg (by omega), zero_add,
      show ((n : ℤ) + 1 + 1) = ((n + 1 + 1 : ℕ) : ℤ) by push_cast; rfl,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, extend_natCast, extend_natCast,
      hookSeq, hookSeq]
    ring

/-- The determinant after the first row has been split off. -/
theorem jtDet_hookSeq (x y : C) {L : ℕ} (a : Fin (L + 1) → ℕ) (ha : 0 < a 0) :
    jtDet (hookSeq x y) a = hookSeq x y (a 0) *
      (Matrix.of fun i j : Fin L => hookDiff y ((a i.succ : ℤ) - i + j)).det := by
  rw [jtDet, Matrix.det_eq_of_forall_col_eq_smul_add_pred (B := Matrix.of fun i j =>
      Fin.cases (extend (hookSeq x y) ((a i : ℤ) - i))
        (fun k : Fin L => hookDiff y ((a i : ℤ) - i + k + 1)) j) (fun _ => x)
    (fun i => by simp) (fun i j => ?_), Matrix.det_succ_row_zero,
    Finset.sum_eq_single 0 (fun j _ hj => ?_) (by simp)]
  · simp only [Matrix.of_apply, Fin.cases_zero, Fin.val_zero, pow_zero, one_mul, Nat.cast_zero,
      sub_zero, extend_natCast]
    congr 2
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.zero_succAbove, Fin.cases_succ,
      Fin.val_succ]
    congr 1
    push_cast
    ring
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
    simp only [Matrix.of_apply, Fin.cases_succ, Fin.val_zero]
    rw [hookDiff, if_neg (by omega), if_neg (by omega)]
    simp
  · simp only [Matrix.of_apply, Fin.cases_succ, Fin.val_succ, Fin.val_castSucc]
    rw [← extend_hookSeq]
    congr 1
    push_cast
    ring

/-- **Schur functions at one variable of each sign.**  The determinant of a diagram that is no hook
is zero, and that of a hook is a monomial times `x + y`. -/
theorem jtDet_hookSeq_rowLen (x y : C) (B : YoungDiagram) (hB : 0 < B.colLen 0) :
    jtDet (hookSeq x y) (fun i : Fin (B.colLen 0) => B.rowLen i) =
      if B.rowLen 1 ≤ 1 then x ^ (B.rowLen 0 - 1) * (x + y) * y ^ (B.colLen 0 - 1) else 0 := by
  have hpos : ∀ i < B.colLen 0, 0 < B.rowLen i := fun i hi =>
    YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 hi)
  obtain ⟨L, hL⟩ : ∃ L, B.colLen 0 = L + 1 := ⟨B.colLen 0 - 1, by omega⟩
  have h0 := hpos 0 hB
  rw [hL] at hpos ⊢
  rw [jtDet_hookSeq x y _ h0]
  simp only [Fin.val_zero, Fin.val_succ]
  split_ifs with h
  · have h1 : ∀ i : Fin L, B.rowLen (i + 1) = 1 := fun i =>
      le_antisymm ((B.rowLen_anti _ _ (by omega)).trans h) (hpos _ (by omega))
    rw [Matrix.det_of_isLowerTriangular]
    · obtain ⟨r, hr⟩ : ∃ r, B.rowLen 0 = r + 1 := ⟨B.rowLen 0 - 1, by omega⟩
      simp [h1, hookDiff, hr, hookSeq]
    · intro i j hij
      have hij' : (i : ℕ) < j := hij
      rw [Matrix.of_apply, h1, hookDiff, if_neg (by omega), if_neg (by omega)]
  · obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun hL0 => h ?_
      rw [rowLen_eq_zero_of_colLen_le B (by omega)]
      exact zero_le_one
    rw [Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ?_, mul_zero]
    rw [Matrix.of_apply, hookDiff, if_neg, if_neg] <;> simp <;> omega

end Determinant

/-- The power sums `q⁻ⁿ - qⁿ`. -/
def diffPower (n : ℕ) : AQField :=
  ((AQField.q ^ n)⁻¹ : AQFieldˣ) - (AQField.q : AQField) ^ n

/-- The cells of a diagram with one row. -/
theorem card_eq_rowLen {A : YoungDiagram} (hA : A.colLen 0 = 1) : A.card = A.rowLen 0 := by
  rw [YoungDiagram.rowLen_eq_card]
  refine congrArg Finset.card (Finset.ext fun c => ?_)
  obtain ⟨i, j⟩ := c
  rw [YoungDiagram.mem_row_iff, YoungDiagram.mem_cells]
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  have h1 := YoungDiagram.mem_iff_lt_colLen.1 (A.up_left_mem le_rfl (Nat.zero_le j) h)
  simp only
  omega

/-- The expansion of a complete function in power sums: the characters of a row are `1`. -/
theorem schurCoeff_row {A : YoungDiagram} (hA : A.colLen 0 = 1) {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ typesOfSize A.card) : schurCoeff A μ = (cycleTypeCentralizer μ : ℚ)⁻¹ := by
  have h0 : 0 < A.rowLen 0 :=
    YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 (by omega))
  have h1 := coeff_completeOfPowerSum_C_mul_X (fun _ => (1 : ℚ)) μ
  rw [mem_typesOfSize.1 hμ, card_eq_rowLen hA] at h1
  rw [schurCoeff, powerSumExpansion, SmallDiagrams.schur_row_eq_X ℚ hA (n := A.rowLen 0 - 1)
    (by omega), specializePowerSum, MvPolynomial.aeval_X, Nat.sub_add_cancel h0]
  simpa [Finsupp.prod] using h1

/-- The coefficient of a row is the value of a Schur function. -/
theorem transitionCoefficient_row {A B : YoungDiagram} (hA : A.colLen 0 = 1)
    (h : A.card = B.card) :
    transitionCoefficient A B = specializePowerSum diffPower (schur ℚ B) := by
  rw [transitionCoefficient_eq, specializePowerSum_eq_aeval, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq]
  refine (Finset.sum_subset_zero_on_sdiff (fun μ hμ => ?_) (fun μ hμ => ?_) fun μ hμ => ?_).symm
  · rw [h]
    exact mem_typesOfSize.2 (weight_eq_card_of_coeff_ne_zero (MvPolynomial.mem_support_iff.1 hμ))
  · rw [schurCoeff, schurCoeff,
      MvPolynomial.notMem_support_iff.1 (Finset.mem_sdiff.1 hμ).2, mul_zero, map_zero, zero_mul]
  · have hw := mem_typesOfSize.2 (weight_eq_card_of_coeff_ne_zero
      (MvPolynomial.mem_support_iff.1 hμ))
    rw [← h] at hw
    have hz : (cycleTypeCentralizer μ : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos μ).ne'
    rw [schurCoeff_row hA hw, cycleFactor, ← mul_assoc, ← map_mul, mul_right_comm,
      inv_mul_cancel₀ hz, one_mul]
    rfl

/-- The complete functions at the power sums `q⁻ⁿ - qⁿ`. -/
theorem completeOfPowerSum_diffPower (n : ℕ) : completeOfPowerSum diffPower n =
    hookSeq ((AQField.q⁻¹ : AQFieldˣ) : AQField) (-(AQField.q : AQField)) n := by
  have h : diffPower = (fun k => ((AQField.q⁻¹ : AQFieldˣ) : AQField) ^ k) +
      fun k => -(AQField.q : AQField) ^ k := by
    funext k
    simp [diffPower, sub_eq_add_neg]
  rw [← coeff_completeSeries, h, completeSeries_add, completeSeries_pow, completeSeries_neg_pow,
    mul_sub, mul_one, mul_left_comm, map_sub, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [geomSeries, hookSeq]
  | succ n =>
    rw [PowerSeries.coeff_succ_mul_X]
    simp only [geomSeries, PowerSeries.coeff_mk, hookSeq]
    ring

/-- **The coefficients of a row.**  They vanish outside the hooks, and for a hook with `a + 1` cells
in the first row and `b + 1` in the first column the coefficient is
`(-1) ^ b q ^ (b - a) (q⁻¹ - q)`. -/
theorem transitionCoefficient_row_eq {A B : YoungDiagram} (hA : A.colLen 0 = 1)
    (h : A.card = B.card) : transitionCoefficient A B =
      if B.rowLen 1 ≤ 1 then (((AQField.q⁻¹ : AQFieldˣ) : AQField) ^ (B.rowLen 0 - 1) *
        (((AQField.q⁻¹ : AQFieldˣ) : AQField) - AQField.q)) *
          (-(AQField.q : AQField)) ^ (B.colLen 0 - 1) else 0 := by
  have hB : 0 < B.colLen 0 := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h1 : B = ⊥ := by
      refine YoungDiagram.ext (Finset.eq_empty_of_forall_notMem fun c hc => ?_)
      have := YoungDiagram.mem_iff_lt_colLen.1
        (B.up_left_mem le_rfl (Nat.zero_le c.2) ((B.mem_cells c).1 hc))
      omega
    rw [card_eq_zero_iff.2 h1, card_eq_rowLen hA] at h
    have h2 : 0 < A.rowLen 0 :=
      YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 (by omega))
    omega
  rw [transitionCoefficient_row hA h, ← AlgHom.coe_toRingHom,
    map_schur (h := hookSeq ((AQField.q⁻¹ : AQFieldˣ) : AQField) (-(AQField.q : AQField))) _ rfl
      (fun m => ?_) B le_rfl, jtDet_hookSeq_rowLen _ _ B hB, sub_eq_add_neg]
  rw [AlgHom.coe_toRingHom, specializePowerSum, MvPolynomial.aeval_X, completeOfPowerSum_diffPower]

end Checks.TransitionHook
