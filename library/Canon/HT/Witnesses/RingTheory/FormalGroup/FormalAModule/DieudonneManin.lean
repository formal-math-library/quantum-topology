import Canon.RingTheory.FormalGroup.FormalAModule.DieudonneManin
import Canon.RingTheory.FormalGroup.FormalAModule.DieudonneManin.Sanity

noncomputable section

open MvPowerSeries FormalAModule

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.DieudonneManin

/-- The substitution `V` of `G_{2,∞}` over `ℤ`. -/
abbrev V2 : ℕ → Matrix (Fin 2) (Fin 2) ℤ := infiniteHeightMatrices 2

theorem V2_fixed (k j : ℕ) : (V2 j).map (· ^ 2 ^ k) = V2 j := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [V2, infiniteHeightMatrices, shiftMatrix] <;> split_ifs <;> simp

theorem V2_one : (V2 1).map (algebraMap ℤ ℚ) = !![0, 1; 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [V2, infiniteHeightMatrices, shiftMatrix]

theorem V2_eq_zero {j : ℕ} (h : j ≠ 1) : V2 j = 0 := by
  simp [V2, infiniteHeightMatrices, h]

/-- `a_k(V) = 2^{-k} N^k` for `G_{2,∞}`. -/
theorem logCoeff_eq (k : ℕ) :
    typicalLogCoeff ℚ (2 : ℤ) 2 k V2 = ((2 : ℚ)⁻¹ ^ k) • !![(0 : ℚ), 1; 0, 0] ^ k := by
  induction k with
  | zero => simp [typicalLogCoeff]
  | succ k ih =>
    rw [Sanity.typicalLogCoeff_succ_of_fixed _ V2_fixed, Fin.sum_univ_succ]
    have hz : ∀ i : Fin k, V2 ((i.succ : ℕ) + 1) = 0 := fun i ↦ V2_eq_zero (by simp)
    simp only [Fin.val_zero, zero_add, Nat.sub_zero, V2_one, hz, ih,
      Matrix.map_zero (algebraMap ℤ ℚ) (map_zero _), zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.mul_smul, smul_smul, pow_succ', map_ofNat]

theorem N_sq : !![(0 : ℚ), 1; 0, 0] ^ 2 = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sq]

theorem logCoeff_entry (k : ℕ) (a b : Fin 2) :
    typicalLogCoeff ℚ (2 : ℤ) 2 k V2 a b =
      if k = 0 then (if a = b then 1 else 0)
      else if k = 1 ∧ a = 0 ∧ b = 1 then 2⁻¹ else 0 := by
  rw [logCoeff_eq]
  rcases k with _ | _ | k
  · fin_cases a <;> fin_cases b <;> simp
  · fin_cases a <;> fin_cases b <;> simp
  · have : !![(0 : ℚ), 1; 0, 0] ^ (k + 1 + 1) = 0 := by
      rw [show k + 1 + 1 = 2 + k by omega, pow_add, N_sq, zero_mul]
    rw [this]
    simp

theorem single_ne : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := by
  rw [Ne, Finsupp.single_eq_single_iff]
  simp

theorem log_two : Nat.log 2 2 = 1 := by
  simpa using Nat.log_pow (by norm_num : 1 < 2) 1

theorem log_zero :
    typicalLog ℚ (2 : ℤ) 2 V2 0 = X 0 + C (2⁻¹ : ℚ) * X 1 ^ 2 := by
  ext e
  rw [MvPowerSeries.coeff_apply]
  simp only [typicalLog, Fin.sum_univ_two, logCoeff_entry, map_add, coeff_X, coeff_C_mul,
    coeff_X_pow]
  by_cases h0 : e = Finsupp.single 0 1
  · subst h0
    simp [single_ne]
  by_cases h1 : e = Finsupp.single 1 2
  · subst h1
    simp [single_ne.symm, log_two]
  simp only [h0, h1, if_false, mul_zero, add_zero]
  generalize Nat.log 2 (e 0) = L0
  generalize Nat.log 2 (e 1) = L1
  split_ifs <;> simp_all

theorem log_one : typicalLog ℚ (2 : ℤ) 2 V2 1 = X 1 := by
  ext e
  rw [MvPowerSeries.coeff_apply]
  simp only [typicalLog, Fin.sum_univ_two, logCoeff_entry, coeff_X]
  by_cases h1 : e = Finsupp.single 1 1
  · subst h1
    simp [Finsupp.single_eq_single_iff]
  simp only [h1, if_false]
  generalize Nat.log 2 (e 0) = L0
  generalize Nat.log 2 (e 1) = L1
  split_ifs <;> subst_vars <;> simp_all [Finsupp.single_eq_single_iff]

theorem subst_log_zero {τ : Type} (a : Fin 2 → MvPowerSeries τ ℚ) (ha : HasSubst a) :
    (typicalLog ℚ (2 : ℤ) 2 V2 0).subst a = a 0 + C (2⁻¹ : ℚ) * a 1 ^ 2 := by
  rw [log_zero, subst_add ha, subst_mul ha, subst_pow ha, subst_X ha, subst_X ha, subst_C]

theorem subst_log_one {τ : Type} (a : Fin 2 → MvPowerSeries τ ℚ) (ha : HasSubst a) :
    (typicalLog ℚ (2 : ℤ) 2 V2 1).subst a = a 1 := by
  rw [log_one, subst_X ha]

theorem two_mul_C_half {τ : Type} : (2 : MvPowerSeries τ ℚ) * C (2⁻¹ : ℚ) = 1 := by
  rw [← map_ofNat C 2, ← map_mul]
  norm_num

/-- The coefficient `(a - a²)/2 = -a(a - 1)/2 ∈ ℤ` of `X_1²` in `[a](X)_0`. -/
def smulCoeff (a : ℤ) : ℤ := -(a * (a - 1) / 2)

theorem two_mul_smulCoeff (a : ℤ) : (2 : ℚ) * smulCoeff a = a - a ^ 2 := by
  have h : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self a))
  have h' : (2 : ℚ) * ((a * (a - 1) / 2 : ℤ) : ℚ) = a * (a - 1) := by exact_mod_cast h
  simp only [smulCoeff, Int.cast_neg]
  linear_combination -h'

/-- The law of `G_{2,∞}` over `ℤ` (`π = q = 2`): `F_0 = X_0 + Y_0 - X_1 Y_1`, `F_1 = X_1 + Y_1`. -/
def law : Fin 2 → MvPowerSeries (Fin 2 × Fin 2) ℤ :=
  ![X (0, 0) + X (1, 0) - X (0, 1) * X (1, 1), X (0, 1) + X (1, 1)]

/-- `[a](X)` of `G_{2,∞}` over `ℤ`: `([a]X)_0 = aX_0 + ((a - a²)/2) X_1²`, `([a]X)_1 = aX_1`. -/
def smul (a : ℤ) : Fin 2 → MvPowerSeries (Fin 2) ℤ :=
  ![C a * X 0 + C (smulCoeff a) * X 1 ^ 2, C a * X 1]

/-- `G_{2,∞}(X, Y)` over `A = ℤ ⊂ K = ℚ` with `π = q = 2` (Hazewinkel (29.8.2)): the
two-dimensional formal `ℤ`-module of infinite height, the specialisation of the universal
`ℤ`-typical module at `V_1 = N = [[0, 1], [0, 0]]`, `V_i = 0` for `i ≠ 1`. Its logarithm is
`(X_0 + X_1²/2, X_1)`, `π f_0 = w_1(X_1, X_0)`, so it is the length-two Witt vector group:
`F(X, Y) = (X_0 + Y_0 - X_1 Y_1, X_1 + Y_1)`, `[a](X) = (aX_0 + ((a - a²)/2) X_1², aX_1)`. -/
def dieudonneManinInfiniteTwo :
    TypicalSpecialization ℚ (2 : ℤ) 2 2 (infiniteHeightMatrices 2) where
  law := law
  smul := smul
  constantCoeff_law i := by
    fin_cases i <;> simp [law]
  constantCoeff_smul a i := by
    fin_cases i <;> simp [smul]
  log_law i := by
    have hl : HasSubst fun j ↦ MvPowerSeries.map (algebraMap ℤ ℚ) (law j) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by
        rw [constantCoeff_map]
        fin_cases j <;> simp [law]
    have hX (c : Fin 2) : HasSubst fun j : Fin 2 ↦
        (X (c, j) : MvPowerSeries (Fin 2 × Fin 2) ℚ) :=
      hasSubst_of_constantCoeff_zero fun j ↦ constantCoeff_X _
    have h2 := two_mul_C_half (τ := Fin 2 × Fin 2)
    fin_cases i
    · change (typicalLog ℚ (2 : ℤ) 2 V2 0).subst _ = (typicalLog ℚ (2 : ℤ) 2 V2 0).subst _ +
        (typicalLog ℚ (2 : ℤ) 2 V2 0).subst _
      rw [subst_log_zero _ hl, subst_log_zero _ (hX 0), subst_log_zero _ (hX 1)]
      simp only [law, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul,
        map_X]
      linear_combination (X (0, 1) * X (1, 1) : MvPowerSeries (Fin 2 × Fin 2) ℚ) * h2
    · change (typicalLog ℚ (2 : ℤ) 2 V2 1).subst _ = (typicalLog ℚ (2 : ℤ) 2 V2 1).subst _ +
        (typicalLog ℚ (2 : ℤ) 2 V2 1).subst _
      rw [subst_log_one _ hl, subst_log_one _ (hX 0), subst_log_one _ (hX 1)]
      simp [law]
  log_smul a i := by
    have hs : HasSubst fun j ↦ MvPowerSeries.map (algebraMap ℤ ℚ) (smul a j) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by
        rw [constantCoeff_map]
        fin_cases j <;> simp [smul]
    have h2 := two_mul_C_half (τ := Fin 2)
    have hc : (2 : MvPowerSeries (Fin 2) ℚ) * C (smulCoeff a : ℚ) = C (a : ℚ) - C (a : ℚ) ^ 2 := by
      rw [← map_ofNat C 2, ← map_mul, two_mul_smulCoeff, map_sub, map_pow]
    fin_cases i
    · change (typicalLog ℚ (2 : ℤ) 2 V2 0).subst _ = _ • typicalLog ℚ (2 : ℤ) 2 V2 0
      rw [subst_log_zero _ hs, log_zero, smul_eq_C_mul]
      simp only [smul, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_pow,
        map_X, eq_intCast, algebraMap_int_eq, map_intCast] at hc ⊢
      linear_combination (X 1 ^ 2 : MvPowerSeries (Fin 2) ℚ) *
        (-((smulCoeff a : ℤ) : MvPowerSeries (Fin 2) ℚ) * h2 + C (2⁻¹ : ℚ) * hc)
    · change (typicalLog ℚ (2 : ℤ) 2 V2 1).subst _ = _ • typicalLog ℚ (2 : ℤ) 2 V2 1
      rw [subst_log_one _ hs, log_one, smul_eq_C_mul]
      simp [smul]

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.DieudonneManin
