/-
Tests for the partition function of U(N) Chern–Simons theory on the 3-sphere and its matrix model.
-/
import Canon.ChernSimons.ThreeSphere
import Canon.ChernSimons.UnitaryMatrixModel
import Canon.Lemmas.ChernSimons.SinhGaussianContinuation
import Canon.Lemmas.ChernSimons.StieltjesWigert
import Canon.Lemmas.ChernSimons.PairProduct
import Canon.Lemmas.FurtherTheory.ChernSimons.StieltjesFamily
import Canon.Verlinde.Basic.Sanity

/-!
# Tests of the matrix model of the 3-sphere

* The partition function: the closing formula with its framing phase, small ranks, triviality at level `0`, level–rank symmetry in small
  cases, non-vanishing, the Weyl-sum form of `S₀₀`, and the relation with the `sl₂` value.
* The entry `S₀₀`: its link with the partition function, positivity, `U(1)`, triviality at
  level `0`, level–rank symmetry and the `sl₂` value.
* The two integrals: one and two eigenvalues, the general closed form with the measure
  `du / 2π`, non-convergence outside the right half plane, the substitution `x = exp u`, and the
  shift identity and moments of the log-normal weight.
* The two integrands: values for two and three eigenvalues, the limit of small separations,
  translations and reflections, permutation symmetry, positivity, and the deformations by
  `1 + θ sin (π m log x / g)`, which change neither moments nor partition functions.
-/

namespace ChernSimons

open Finset MeasureTheory
open scoped Real

/-! ### The partition function -/

/-- `U(1)` at level `k`: `exp (iπ/4) / √(k + 1)`. -/
theorem unitaryPartitionFunctionS3_one (k : ℕ) :
    unitaryPartitionFunctionS3 1 k =
      Complex.exp (Complex.I * π / 4) * ((1 / Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) := by
  simp [unitaryPartitionFunctionS3, Real.sqrt_eq_rpow, neg_div, Real.rpow_neg
    (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]

/-- The value for `U(2)`, whose phase is `exp (iπ) = -1`. -/
theorem unitaryPartitionFunctionS3_two (k : ℕ) :
    unitaryPartitionFunctionS3 2 k =
      ((-(2 * Real.sin (π / ((k : ℝ) + 2)) / ((k : ℝ) + 2)) : ℝ) : ℂ) := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  have he : Complex.exp (Complex.I * π * ((2 : ℕ) : ℂ) ^ 2 / 4) = -1 := by
    rw [show Complex.I * π * ((2 : ℕ) : ℂ) ^ 2 / 4 = π * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [unitaryPartitionFunctionS3, he, neg_one_mul, ← Complex.ofReal_neg, Complex.ofReal_inj]
  simp [Fin.prod_univ_two, h0, h1, Real.rpow_neg (show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity)]
  ring

/-- At level `0` the theory is trivial up to the phase: `U(2)`. -/
theorem unitaryPartitionFunctionS3_two_zero : unitaryPartitionFunctionS3 2 0 = -1 := by
  rw [unitaryPartitionFunctionS3_two]
  simp

/-- Level–rank symmetry of the moduli: `U(2)` at level `1` and `U(1)` at level `2`. -/
theorem unitaryPartitionFunctionS3_two_one :
    ‖unitaryPartitionFunctionS3 2 1‖ = ‖unitaryPartitionFunctionS3 1 2‖ := by
  have e1 : ‖Complex.exp (Complex.I * π / 4)‖ = 1 := by simp [Complex.norm_exp]
  rw [unitaryPartitionFunctionS3_two, unitaryPartitionFunctionS3_one, norm_mul, e1, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- The modulus for `U(3)`. -/
theorem norm_unitaryPartitionFunctionS3_three (k : ℕ) :
    ‖unitaryPartitionFunctionS3 3 k‖ = ((k : ℝ) + 3) ^ (-(3 : ℝ) / 2) *
      ((2 * Real.sin (π / ((k : ℝ) + 3))) ^ 2 * (2 * Real.sin (2 * π / ((k : ℝ) + 3)))) := by
  have h0 : (Ioi (0 : Fin 3)) = {1, 2} := by decide
  have h1 : (Ioi (1 : Fin 3)) = {2} := by decide
  have h2 : (Ioi (2 : Fin 3)) = ∅ := by decide
  simp [norm_unitaryPartitionFunctionS3, Fin.prod_univ_three, h0, h1, h2]
  left
  ring_nf

/-- At level `0` the theory is trivial up to the phase: `U(3)`, with phase `exp (9iπ/4)`. -/
theorem unitaryPartitionFunctionS3_three_zero :
    unitaryPartitionFunctionS3 3 0 = Complex.exp (Complex.I * π / 4) := by
  have hn : ‖unitaryPartitionFunctionS3 3 0‖ = 1 := by
    rw [norm_unitaryPartitionFunctionS3_three]
    have h2 : Real.sin (2 * π / 3) = Real.sin (π / 3) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub]
    rw [Nat.cast_zero, zero_add, h2, Real.sin_pi_div_three, Real.rpow_def_of_pos (by norm_num)]
    rw [show Real.log 3 * (-3 / 2) = -(3 * (Real.log 3 / 2)) by ring, Real.exp_neg,
      show (3 : ℝ) * (Real.log 3 / 2) = ((3 : ℕ) : ℝ) * (Real.log 3 / 2) by norm_num,
      Real.exp_nat_mul, Real.exp_half, Real.exp_log (by norm_num)]
    field_simp
  rw [unitaryPartitionFunctionS3_eq_phase_mul_norm, hn, Complex.ofReal_one, mul_one,
    show Complex.I * π * ((3 : ℕ) : ℂ) ^ 2 / 4 = Complex.I * π / 4 + 2 * π * Complex.I by
      push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The partition function does not vanish. -/
theorem unitaryPartitionFunctionS3_ne_zero (N k : ℕ) : unitaryPartitionFunctionS3 N k ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_unitaryPartitionFunctionS3]
  refine (mul_pos ?_ (prod_pos fun i _ => prod_pos fun j hj => ?_)).ne'
  · rcases Nat.eq_zero_or_pos (k + N) with h | h
    · obtain ⟨rfl, rfl⟩ : k = 0 ∧ N = 0 := by omega
      simp
    · exact Real.rpow_pos_of_pos (by exact_mod_cast h) _
  · have hij : (i : ℕ) < j := Fin.lt_def.1 (Finset.mem_Ioi.1 hj)
    have hjN := j.isLt
    have hK : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + N)
    have hd : (0 : ℝ) < (j : ℝ) - (i : ℝ) := sub_pos.2 (by exact_mod_cast hij)
    refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    rw [div_lt_iff₀ hK]
    refine mul_lt_mul_of_pos_left ?_ Real.pi_pos
    have h1 : (j : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : (j : ℕ) < k + N)
    have h2 : (0 : ℝ) ≤ (i : ℝ) := by positivity
    linarith

/-- The entry `S₀₀` as the norm of the alternating Weyl sum `det (exp (2πi ρ_a ρ_b / (k + N)))`,
`ρ` the centred exponents of `U(N)`. -/
theorem unitaryPartitionFunctionS3_eq_weylSum (N k : ℕ) :
    ‖unitaryPartitionFunctionS3 N k‖ = ((k + N : ℕ) : ℝ) ^ (-(N : ℝ) / 2) *
      ‖(Matrix.of fun a b : Fin N => Complex.exp (SinhGaussian.centred b *
        (2 * π * Complex.I * SinhGaussian.centred a / ((k + N : ℕ) : ℂ)))).det‖ := by
  rw [SinhGaussian.det_exp_centred_eq_prod, norm_prod, norm_unitaryPartitionFunctionS3]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hij : (i : ℕ) < j := Fin.lt_def.1 (Finset.mem_Ioi.1 hj)
  have hjN := j.isLt
  have e : (2 * π * Complex.I * SinhGaussian.centred j / ((k + N : ℕ) : ℂ) -
      2 * π * Complex.I * SinhGaussian.centred i / ((k + N : ℕ) : ℂ)) / 2 =
      ((π * ((j : ℝ) - (i : ℝ)) / ((k + N : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp only [SinhGaussian.centred]
    push_cast
    ring
  rw [e, Complex.sinh_mul_I, ← Complex.ofReal_sin, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, RCLike.norm_ofNat, abs_of_nonneg]
  have hK : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + N)
  have hd : (0 : ℝ) ≤ (j : ℝ) - (i : ℝ) := sub_nonneg.2 (by exact_mod_cast hij.le)
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [div_le_iff₀ hK]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  have h1 : (j : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : (j : ℕ) ≤ k + N)
  have h2 : (0 : ℝ) ≤ (i : ℝ) := by positivity
  linarith

/-- The `U(2)` value and the entry `S₀₀` of `sl₂` at the same level. -/
theorem unitaryPartitionFunctionS3_two_sq (k : ℕ) :
    unitaryPartitionFunctionS3 2 k ^ 2 = ((2 / ((k : ℝ) + 2) *
      Verlinde.projectorTrace (QuantumGroup.CartanDatum.typeA 1) k (fun _ => (0 : ℤ)) : ℝ) : ℂ) := by
  rw [Verlinde.projectorTrace_typeA1, unitaryPartitionFunctionS3_two, ← Complex.ofReal_pow,
    Complex.ofReal_inj]
  push_cast
  ring_nf

/-- It is the closing formula of Tierz: the phase `exp (iπN²/4)`, the power of `k + N` and the
product over `1 ≤ j < N` of the `(N - j)`-th powers. -/
theorem unitaryPartitionFunctionS3_eq_closingFormula (N k : ℕ) :
    unitaryPartitionFunctionS3 N k = Complex.exp (Complex.I * π * (N : ℂ) ^ 2 / 4) *
      ((((k + N : ℕ) : ℝ) ^ (-(N : ℝ) / 2) *
        ∏ j ∈ Finset.Icc 1 (N - 1),
          (2 * Real.sin (π * j / ((k + N : ℕ) : ℝ))) ^ (N - j) : ℝ) : ℂ) := by
  rw [← norm_unitaryPartitionFunctionS3_eq_prod_pow]
  exact unitaryPartitionFunctionS3_eq_phase_mul_norm N k

/-- Its modulus is that of the analytically continued value at the coupling `2πi / (k + N)`. -/
theorem unitaryPartitionFunctionS3_eq_norm_continuation (N k : ℕ) :
    ‖unitaryPartitionFunctionS3 N k‖ =
      ‖unitaryThreeSphereContinuation N (2 * π * Complex.I / ((k + N : ℕ) : ℂ))‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [norm_unitaryPartitionFunctionS3, unitaryThreeSphereContinuation]
  have hK : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + N)
  have h1 : 2 * π * Complex.I / ((k + N : ℕ) : ℂ) / (2 * π) =
      Complex.I / (((k + N : ℕ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_natCast]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [norm_unitaryPartitionFunctionS3_eq_prod_pow, unitaryThreeSphereContinuation, h1, norm_mul,
    norm_prod, show ((N : ℂ) / 2) = (((N : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hK, neg_div, Real.rpow_neg hK.le, one_div, Real.inv_rpow hK.le]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj2 : j < N := by have := (Finset.mem_Icc.mp hj).2; omega
  have e : (j : ℂ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / 2 =
      ((π * j / ((k + N : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.sinh_mul_I, ← Complex.ofReal_sin, norm_pow, norm_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_ofNat, abs_of_nonneg]
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [div_le_iff₀ hK]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  exact_mod_cast (by omega : j ≤ k + N)

/-! ### The entry `S₀₀` -/

/-- The partition function of Tierz is `S₀₀` times its framing phase. -/
theorem unitaryPartitionFunctionS3_eq_phase_mul_vacuumEntry (N k : ℕ) :
    unitaryPartitionFunctionS3 N k =
      Complex.exp (Complex.I * π * (N : ℂ) ^ 2 / 4) * (unitaryVacuumEntry N k : ℂ) :=
  rfl

/-- `S₀₀` is the modulus of that partition function, so it is positive. -/
theorem unitaryVacuumEntry_eq_norm (N k : ℕ) :
    unitaryVacuumEntry N k = ‖unitaryPartitionFunctionS3 N k‖ ∧ 0 < unitaryVacuumEntry N k := by
  have h : unitaryVacuumEntry N k = ‖unitaryPartitionFunctionS3 N k‖ := by
    rw [norm_unitaryPartitionFunctionS3]
    rfl
  exact ⟨h, h ▸ norm_pos_iff.2 (unitaryPartitionFunctionS3_ne_zero N k)⟩

/-- `U(1)` at level `k` has `k + 1` anyons of dimension `1`. -/
theorem unitaryVacuumEntry_one (k : ℕ) :
    unitaryVacuumEntry 1 k = 1 / Real.sqrt ((k : ℝ) + 1) := by
  simp [unitaryVacuumEntry, Real.sqrt_eq_rpow, neg_div, Real.rpow_neg
    (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]

/-- `U(2)` at level `0` is trivial. -/
theorem unitaryVacuumEntry_two_zero : unitaryVacuumEntry 2 0 = 1 := by
  rw [(unitaryVacuumEntry_eq_norm 2 0).1, unitaryPartitionFunctionS3_two_zero, norm_neg, norm_one]

/-- Level–rank symmetry: `U(2)` at level `1` has the entry of `U(1)` at level `2`. -/
theorem unitaryVacuumEntry_two_one : unitaryVacuumEntry 2 1 = unitaryVacuumEntry 1 2 := by
  rw [(unitaryVacuumEntry_eq_norm 2 1).1, (unitaryVacuumEntry_eq_norm 1 2).1,
    unitaryPartitionFunctionS3_two_one]

/-- For `U(2)` its square is `2 / (k + 2)` times that of `sl₂` at the same level. -/
theorem unitaryVacuumEntry_two_sq (k : ℕ) :
    unitaryVacuumEntry 2 k ^ 2 = 2 / ((k : ℝ) + 2) *
      Verlinde.projectorTrace (QuantumGroup.CartanDatum.typeA 1) k (fun _ => (0 : ℤ)) := by
  have h := unitaryPartitionFunctionS3_two_sq k
  rw [unitaryPartitionFunctionS3_two, ← Complex.ofReal_pow, Complex.ofReal_inj, neg_sq] at h
  rw [← h]
  congr 1
  rw [(unitaryVacuumEntry_eq_norm 2 k).1, unitaryPartitionFunctionS3_two, Complex.norm_real,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg]
  exact div_nonneg (mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self Real.pi_pos.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])))) (by positivity)

/-! ### The eigenvalue integral -/

/-- The integrand agrees with the one of the evaluation lemmas. -/
theorem sinhGaussianIntegrand_eq {N : ℕ} (g : ℂ) :
    (sinhGaussianIntegrand g : (Fin N → ℝ) → ℂ) = SinhGaussian.integrand g 0 := by
  funext v
  simp [sinhGaussianIntegrand, SinhGaussian.integrand]

/-- One eigenvalue: a Gaussian. -/
theorem sinhGaussianIntegrand_one (g : ℂ) (x : ℝ) :
    sinhGaussianIntegrand g ![x] = Complex.exp (-(x : ℂ) ^ 2 / (2 * g)) := by
  simp [sinhGaussianIntegrand]

/-- Two eigenvalues. -/
theorem sinhGaussianIntegrand_two (g : ℂ) (x y : ℝ) :
    sinhGaussianIntegrand g ![x, y] =
      Complex.exp (-((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (2 * g)) *
        (2 * Complex.sinh (((x : ℂ) - y) / 2)) ^ 2 := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  simp [sinhGaussianIntegrand, Fin.prod_univ_two, Fin.sum_univ_two, h0, h1]

/-- The integrand vanishes where two eigenvalues coincide. -/
theorem sinhGaussianIntegrand_eq_zero {N : ℕ} (g : ℂ) {v : Fin N → ℝ} {i j : Fin N} (hij : i < j)
    (h : v i = v j) : sinhGaussianIntegrand g v = 0 := by
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (prod_eq_zero (Finset.mem_Ioi.2 hij) ?_))
  simp [h]

/-- The values `(3/2)²` and `(3/2)² (15/4)² (3/2)²` of the hyperbolic factor: the pairs are counted
once, and the Gaussian weight is `exp (-1)` at these couplings. -/
theorem sinhGaussianIntegrand_value_two :
    sinhGaussianIntegrand ((Real.log 4) ^ 2 / 2 : ℝ) ![Real.log 4, 0] =
      (Real.exp (-1) * (9 / 4) : ℝ) := by
  have hs : Real.sinh (Real.log 4 / 2) = 3 / 4 := by
    rw [show Real.log 4 = 2 * Real.log 2 by rw [← Real.log_rpow two_pos]; norm_num,
      mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_log two_pos]
    norm_num
  have hl : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have e : (-((Real.log 4 : ℂ) ^ 2 + ((0 : ℝ) : ℂ) ^ 2) / (2 * (((Real.log 4) ^ 2 / 2 : ℝ) : ℂ))) =
      ((-1 : ℝ) : ℂ) := by
    have hl' : (Real.log 4 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    push_cast
    field_simp
    ring
  rw [sinhGaussianIntegrand_two, e, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
    show (((Real.log 4 - 0 : ℝ) : ℂ)) / 2 = ((Real.log 4 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sinh, hs]
  push_cast
  norm_num

/-- Three eigenvalues `log 4, 0, -log 4`. -/
theorem sinhGaussianIntegrand_value_three :
    sinhGaussianIntegrand ((Real.log 4) ^ 2 : ℝ) ![Real.log 4, 0, -Real.log 4] =
      (Real.exp (-1) * (18225 / 256) : ℝ) := by
  have hl2 : Real.log 4 = 2 * Real.log 2 := by rw [← Real.log_rpow two_pos]; norm_num
  have hs : Real.sinh (Real.log 4 / 2) = 3 / 4 := by
    rw [hl2, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_log two_pos]
    norm_num
  have hs' : Real.sinh (Real.log 4) = 15 / 8 := by
    rw [Real.sinh_log (by norm_num)]
    norm_num
  have hl : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have h0 : (Ioi (0 : Fin 3)) = {1, 2} := by decide
  have h1 : (Ioi (1 : Fin 3)) = {2} := by decide
  have h2 : (Ioi (2 : Fin 3)) = ∅ := by decide
  have e : -((Real.log 4 : ℂ) ^ 2 + ((0 : ℝ) : ℂ) ^ 2 + ((-Real.log 4 : ℝ) : ℂ) ^ 2) /
      (2 * ((Real.log 4 ^ 2 : ℝ) : ℂ)) = ((-1 : ℝ) : ℂ) := by
    have hl' : (Real.log 4 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    push_cast
    field_simp
    ring
  simp only [sinhGaussianIntegrand, Fin.sum_univ_three, Fin.prod_univ_three, h0, h1, h2,
    Finset.prod_pair (show (1 : Fin 3) ≠ 2 by decide), Finset.prod_singleton, Finset.prod_empty,
    mul_one, Matrix.cons_val]
  rw [e, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
    show (((Real.log 4 - 0 : ℝ) : ℂ)) / 2 = ((Real.log 4 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (((Real.log 4 - -Real.log 4 : ℝ) : ℂ)) / 2 = ((Real.log 4 : ℝ) : ℂ) by push_cast; ring,
    show (((0 - -Real.log 4 : ℝ) : ℂ)) / 2 = ((Real.log 4 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sinh, ← Complex.ofReal_sinh, hs, hs']
  push_cast
  norm_num

/-- The number of pairs `i < j`, twice. -/
theorem two_mul_sum_card_Ioi (N : ℕ) : ∑ i : Fin N, 2 * (Ioi i).card = N * (N - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h : ((∑ i : Fin N, 2 * (Ioi i).card : ℕ) : ℂ) = ((N * (N - 1) : ℕ) : ℂ) := by
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one,
      ← SinhGaussian.two_mul_card_pairs, Finset.mul_sum]
    push_cast
    rfl
  exact_mod_cast h

/-- Small separations: at the coupling `t² g` and the eigenvalues `t β` the integrand is
asymptotic to `t^(N(N-1))` times the Gaussian unitary ensemble `exp (-∑ βᵢ² / 2g) ∏ (βᵢ - βⱼ)²`,
the limit `g → 0` of Tierz. -/
theorem tendsto_sinhGaussianIntegrand_gaussianUnitary {N : ℕ} (g : ℂ) (β : Fin N → ℝ) :
    Filter.Tendsto
      (fun t : ℝ => sinhGaussianIntegrand ((t : ℂ) ^ 2 * g) (t • β) / (t : ℂ) ^ (N * (N - 1)))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (Complex.exp (-(∑ i, (β i : ℂ) ^ 2) / (2 * g)) *
        ∏ i, ∏ j ∈ Ioi i, ((β i : ℂ) - β j) ^ 2)) := by
  have hs : ∀ a : ℂ, Filter.Tendsto (fun t : ℝ => 2 * Complex.sinh ((t : ℂ) * a / 2) / (t : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds a) := fun a => by
    have hd : HasDerivAt (fun t : ℝ => 2 * Complex.sinh ((t : ℂ) * a / 2)) a 0 := by
      have h1 : HasDerivAt (fun z : ℂ => 2 * Complex.sinh (z * a / 2)) a ((0 : ℝ) : ℂ) := by
        have := ((((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const a).div_const 2).csinh).const_mul 2
        simpa [mul_div_cancel₀] using this
      exact h1.comp_ofReal
    refine hd.tendsto_slope_zero.congr' ?_
    filter_upwards with t
    simp [div_eq_inv_mul]
  refine (tendsto_const_nhds.mul (tendsto_finsetProd univ fun i _ =>
    tendsto_finsetProd (Ioi i) fun j _ => (hs ((β i : ℂ) - β j)).pow 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  simp only [sinhGaussianIntegrand, div_pow, Finset.prod_div_distrib, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, mul_pow, ← mul_sub, ← Finset.mul_sum, Finset.prod_const, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, two_mul_sum_card_Ioi, mul_div_assoc]
  congr 1
  congr 1
  field_simp

/-- Only the Gaussian feels a translation of all eigenvalues. -/
theorem sinhGaussianIntegrand_add_const {N : ℕ} (g : ℂ) (β : Fin N → ℝ) (c : ℝ) :
    sinhGaussianIntegrand g (fun i => β i + c) =
      Complex.exp (-(2 * c * ∑ i, (β i : ℂ) + N * (c : ℂ) ^ 2) / (2 * g)) *
        sinhGaussianIntegrand g β := by
  simp only [sinhGaussianIntegrand, Complex.ofReal_add, add_sub_add_right_eq_sub]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The integrand is invariant under `β ↦ -β`. -/
theorem sinhGaussianIntegrand_neg {N : ℕ} (g : ℂ) (β : Fin N → ℝ) :
    sinhGaussianIntegrand g (-β) = sinhGaussianIntegrand g β := by
  simp only [sinhGaussianIntegrand, Pi.neg_apply, Complex.ofReal_neg, neg_sq]
  congr 1
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [show (-(β i : ℂ) - -(β j : ℂ)) / 2 = -(((β i : ℂ) - β j) / 2) by ring, Complex.sinh_neg]
  ring

/-- The integrand is symmetric in the eigenvalues. -/
theorem sinhGaussianIntegrand_comp_perm {N : ℕ} (g : ℂ) (β : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    sinhGaussianIntegrand g (β ∘ σ) = sinhGaussianIntegrand g β := by
  have hdet : ∀ w : Fin N → ℝ, ∏ i, ∏ j ∈ Ioi i,
      (2 * Complex.sinh (((w i : ℂ) - (w j : ℂ)) / 2)) ^ 2 =
      (Matrix.of fun i k => Complex.exp (SinhGaussian.centred k * (w i : ℂ))).det ^ 2 := fun w => by
    rw [SinhGaussian.det_exp_centred_eq_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← neg_sub (w j : ℂ) (w i : ℂ), neg_div, Complex.sinh_neg]
    ring
  simp only [sinhGaussianIntegrand, hdet]
  rw [show (Matrix.of fun i k => Complex.exp (SinhGaussian.centred k * ((β ∘ σ) i : ℂ))) =
      (Matrix.of fun i k => Complex.exp (SinhGaussian.centred k * (β i : ℂ))).submatrix σ id from rfl,
    Matrix.det_permute, mul_pow]
  simp only [Function.comp_apply, Equiv.sum_comp σ fun i => (β i : ℂ) ^ 2]
  rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
  simp

/-- For a real coupling and distinct eigenvalues the integrand is a positive number. -/
theorem sinhGaussianIntegrand_pos {N : ℕ} (g : ℝ) {β : Fin N → ℝ} (hβ : Function.Injective β) :
    ∃ r : ℝ, 0 < r ∧ sinhGaussianIntegrand g β = r := by
  refine ⟨Real.exp (-(∑ i, β i ^ 2) / (2 * g)) *
    ∏ i, ∏ j ∈ Ioi i, (2 * Real.sinh ((β i - β j) / 2)) ^ 2, ?_, ?_⟩
  · refine mul_pos (Real.exp_pos _) (prod_pos fun i _ => prod_pos fun j hj => ?_)
    refine pow_two_pos_of_ne_zero (mul_ne_zero two_ne_zero ?_)
    rw [Ne, Real.sinh_eq_zero, div_eq_zero_iff, sub_eq_zero]
    simp [hβ.eq_iff, (Finset.mem_Ioi.1 hj).ne]
  · simp [sinhGaussianIntegrand]

/-- Tierz's family (gen): the factors `1 + θ sin (2π (uᵢ/g + N))` change the integrand and not
the integral. -/
theorem sinhGaussianIntegral_deformed (N : ℕ) {g : ℂ} (hg : 0 < g.re) (θ : ℂ) :
    ((2 * π : ℂ) ^ N)⁻¹ * ∫ u : Fin N → ℝ,
        (∏ i, (1 + θ * Complex.sin (2 * π * ((u i : ℂ) / g + N)))) * sinhGaussianIntegrand g u =
      sinhGaussianIntegral N g := by
  have e : ∀ x : ℝ, Complex.sin (2 * π * ((x : ℂ) / g + N)) =
      Complex.sin (π * ((2 : ℤ) : ℂ) * x / g) := fun x => by
    rw [← Complex.sin_add_int_mul_two_pi (π * ((2 : ℤ) : ℂ) * x / g) N]
    congr 1
    push_cast
    ring
  simp only [e, sinhGaussianIntegral, sinhGaussianIntegrand_eq]
  have h := FurtherTheory.StieltjesFamily.integral_deformed_integrand (N := N) hg 0 2 θ
  rw [Int.cast_zero] at h
  rw [h]

/-- The closed form of the integral, for the measure `du / 2π`. -/
theorem sinhGaussianIntegral_eq_closedForm (N : ℕ) {g : ℂ} (hg : 0 < g.re) :
    sinhGaussianIntegral N g = ((2 * π : ℂ) ^ N)⁻¹ * SinhGaussian.closedForm N g := by
  rw [sinhGaussianIntegral, sinhGaussianIntegrand_eq, SinhGaussian.integral_eq_closedForm hg]

/-- One eigenvalue: `√(2 π g) / 2π`. -/
theorem sinhGaussianIntegral_one {g : ℂ} (hg : 0 < g.re) :
    sinhGaussianIntegral 1 g = (2 * π : ℂ)⁻¹ * (2 * π * g) ^ (1 / 2 : ℂ) := by
  rw [sinhGaussianIntegral_eq_closedForm 1 hg]
  simp [SinhGaussian.closedForm]

/-- Two eigenvalues: `4 π g (exp g - 1) / (2π)²`. -/
theorem sinhGaussianIntegral_two {g : ℂ} (hg : 0 < g.re) :
    sinhGaussianIntegral 2 g = ((2 * π : ℂ) ^ 2)⁻¹ * (4 * π * g * (Complex.exp g - 1)) := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  have hsq : ((2 * π * g : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = 2 * π * g := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  rw [sinhGaussianIntegral_eq_closedForm 2 hg]
  congr 1
  rw [SinhGaussian.closedForm, hsq, Fin.prod_univ_two,
    h0, h1, prod_singleton, prod_empty, mul_one, Complex.two_sinh]
  norm_num
  rw [show g * (1 / 2) = g / 2 by ring, mul_sub, mul_assoc (2 * (2 * (π : ℂ) * g)),
    ← Complex.exp_add, mul_assoc (2 * (2 * (π : ℂ) * g)), ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, show g / 2 + g / 2 = g by ring]
  ring

/-- Outside the domain: at `g = 0` the integral over the line diverges and the value is `0`. -/
theorem sinhGaussianIntegral_zero : sinhGaussianIntegral 1 0 = 0 := by
  simp [sinhGaussianIntegral, sinhGaussianIntegrand, integral_const, Measure.real]

/-- A product over pairs of exponentials of the differences. -/
theorem prod_pairs_exp (N : ℕ) (g : ℝ) :
    ∏ i : Fin N, ∏ j ∈ Ioi i, Real.exp (g * ((j : ℝ) - (i : ℝ))) =
      Real.exp (g * (N * ((N : ℝ) ^ 2 - 1) / 6)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.prod_Ioi_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      add_sub_add_right_eq_sub, ih, Fin.prod_Ioi_zero, Fin.val_zero, Nat.cast_zero, sub_zero]
    have h : ∀ m : ℕ, ∑ j : Fin m, g * ((j : ℝ) + 1) = g * (m * ((m : ℝ) + 1) / 2) := fun m => by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, ihm, Nat.cast_add, Nat.cast_one]
        ring
    rw [← Real.exp_sum, h, ← Real.exp_add]
    congr 1
    ring

/-- It is Tierz's value of `Z_sinh`,
`(g / 2π)^(N/2) N! exp (g N (N² - 1) / 6) ∏ i<j (1 - q^(j - i))` with `q = exp (-g)`. -/
theorem sinhGaussianIntegral_eq_tierz (N : ℕ) {g : ℝ} (hg : 0 < g) :
    sinhGaussianIntegral N g =
      ((N.factorial * Real.sqrt (g / (2 * π)) ^ N * Real.exp (g * (N * ((N : ℝ) ^ 2 - 1) / 6)) *
        ∏ i : Fin N, ∏ j ∈ Ioi i, (1 - Real.exp (-g * ((j : ℝ) - (i : ℝ)))) : ℝ) : ℂ) := by
  have hs : ((2 * π * (g : ℂ)) ^ (1 / 2 : ℂ)) = ((2 * π * Real.sqrt (g / (2 * π)) : ℝ) : ℂ) := by
    rw [show (2 * π * (g : ℂ)) = ((2 * π * g : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, show 2 * π * g = (2 * π) ^ 2 * (g / (2 * π)) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hd : ∀ i j : Fin N, 2 * Real.sinh (g * ((j : ℝ) - (i : ℝ)) / 2) =
      Real.exp (g / 2 * ((j : ℝ) - (i : ℝ))) * (1 - Real.exp (-g * ((j : ℝ) - (i : ℝ)))) := by
    intro i j
    rw [Real.sinh_eq, mul_one_sub, ← Real.exp_add,
      show g / 2 * ((j : ℝ) - (i : ℝ)) + -g * ((j : ℝ) - (i : ℝ)) =
        -(g * ((j : ℝ) - (i : ℝ)) / 2) by ring,
      show g / 2 * ((j : ℝ) - (i : ℝ)) = g * ((j : ℝ) - (i : ℝ)) / 2 by ring]
    ring
  have hp : ∏ i : Fin N, ∏ j ∈ Ioi i, 2 * Complex.sinh ((g : ℂ) * ((j : ℂ) - (i : ℂ)) / 2) =
      ((Real.exp (g / 2 * (N * ((N : ℝ) ^ 2 - 1) / 6)) *
        ∏ i : Fin N, ∏ j ∈ Ioi i, (1 - Real.exp (-g * ((j : ℝ) - (i : ℝ)))) : ℝ) : ℂ) := by
    rw [← prod_pairs_exp, ← Finset.prod_mul_distrib]
    simp only [← Finset.prod_mul_distrib, ← hd]
    push_cast
    rfl
  rw [sinhGaussianIntegral_eq_closedForm N (by simpa using hg), SinhGaussian.closedForm, hs, hp]
  have he : Real.exp (g * (N * ((N : ℝ) ^ 2 - 1) / 6)) =
      Real.exp (g * (N * ((N : ℝ) ^ 2 - 1) / 12)) *
        Real.exp (g / 2 * (N * ((N : ℝ) ^ 2 - 1) / 6)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [he]
  have h2 : ((2 : ℂ) * π) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  push_cast
  field_simp
  rw [mul_pow]
  ring

/-! ### The Stieltjes–Wigert ensemble -/

/-- The density agrees with the one of the evaluation lemmas. -/
theorem stieltjesWigertIntegrand_eq {N : ℕ} (g : ℂ) :
    (stieltjesWigertIntegrand g : (Fin N → ℝ) → ℂ) = SinhGaussian.logNormal g := by
  funext x
  simp [stieltjesWigertIntegrand, SinhGaussian.logNormal]

/-- One point: the log-normal weight. -/
theorem stieltjesWigertIntegrand_one (g : ℂ) (x : ℝ) :
    stieltjesWigertIntegrand g ![x] = Complex.exp (-(Real.log x : ℂ) ^ 2 / (2 * g)) := by
  simp [stieltjesWigertIntegrand]

/-- Two points. -/
theorem stieltjesWigertIntegrand_two (g : ℂ) (x y : ℝ) :
    stieltjesWigertIntegrand g ![x, y] = ((x : ℂ) - y) ^ 2 *
      (Complex.exp (-(Real.log x : ℂ) ^ 2 / (2 * g)) *
        Complex.exp (-(Real.log y : ℂ) ^ 2 / (2 * g))) := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  simp [stieltjesWigertIntegrand, Fin.prod_univ_two, h0, h1]

/-- The substitution `xᵢ = exp uᵢ`: with the Jacobian the density becomes the eigenvalue integrand
times `exp (N ∑ uᵢ)`. -/
theorem stieltjesWigertIntegrand_exp {N : ℕ} (g : ℂ) (u : Fin N → ℝ) :
    (∏ i, Complex.exp (u i : ℂ)) * stieltjesWigertIntegrand g (fun i => Real.exp (u i)) =
      Complex.exp ((N : ℂ) * ∑ i, (u i : ℂ)) * sinhGaussianIntegrand g u := by
  have h := SinhGaussian.jacobian_smul_logNormal g u
  rw [SinhGaussian.det_expMapDeriv, abs_of_pos (prod_pos fun i _ => Real.exp_pos _),
    Complex.real_smul, ← stieltjesWigertIntegrand_eq, SinhGaussian.integrand,
    Complex.exp_add] at h
  simp only [Complex.ofReal_prod, Complex.ofReal_exp] at h
  show _ * stieltjesWigertIntegrand g (SinhGaussian.expMap u) = _
  rw [h, sinhGaussianIntegrand]
  ring

/-- The shift identity `ω(exp (-α g) x) = exp (-α² g / 2) x^α ω(x)` of the log-normal weight. -/
theorem stieltjesWigertIntegrand_shift {g x : ℝ} (hg : g ≠ 0) (hx : 0 < x) (α : ℝ) :
    stieltjesWigertIntegrand (g : ℂ) ![Real.exp (-α * g) * x] =
      (Real.exp (-α ^ 2 * g / 2) * x ^ α : ℝ) * stieltjesWigertIntegrand (g : ℂ) ![x] := by
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  rw [stieltjesWigertIntegrand_one, stieltjesWigertIntegrand_one,
    Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp, Real.rpow_def_of_pos hx,
    ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The moments of the log-normal weight: `∫ xⁿ ω(x) dx = √(2 π g) exp ((n + 1)² g / 2)`. -/
theorem integral_pow_mul_stieltjesWigertIntegrand (n : ℕ) {g : ℂ} (hg : 0 < g.re) :
    ∫ x in Set.univ.pi fun _ : Fin 1 => Set.Ioi (0 : ℝ),
        (x 0 : ℂ) ^ n * stieltjesWigertIntegrand g x =
      Complex.exp (((n : ℂ) + 1) ^ 2 * g / 2) * (2 * π * g) ^ (1 / 2 : ℂ) := by
  have hset : (Set.univ.pi fun _ : Fin 1 => Set.Ioi (0 : ℝ)) =
      Set.range (SinhGaussian.expMap (N := 1)) := by
    rw [SinhGaussian.range_expMap]
    ext
    simp
  rw [hset, ← Set.image_univ, integral_image_eq_integral_abs_det_fderiv_smul
    volume MeasurableSet.univ (fun u _ => (SinhGaussian.hasFDerivAt_expMap u).hasFDerivWithinAt)
    SinhGaussian.expMap_injective.injOn, setIntegral_univ]
  have h : ∀ u : Fin 1 → ℝ, |(SinhGaussian.expMapDeriv u).det| •
      ((SinhGaussian.expMap u 0 : ℂ) ^ n *
        stieltjesWigertIntegrand g (SinhGaussian.expMap u)) =
      SinhGaussian.integrand g ((n : ℂ) + 1) u := fun u => by
    rw [← mul_smul_comm, stieltjesWigertIntegrand_eq, SinhGaussian.jacobian_smul_logNormal]
    simp only [SinhGaussian.integrand, SinhGaussian.expMap, Complex.ofReal_exp,
      ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add, Fin.sum_univ_one, Nat.cast_one]
    congr 2
    ring
  simp only [h]
  rw [SinhGaussian.integral_eq hg]
  simp [SinhGaussian.closedForm, mul_comm, mul_left_comm, mul_assoc]

/-- The functional equation `ω(q x) = √q x ω(x)`, `q = exp (-g)`, of the log-normal weight. -/
theorem stieltjesWigertIntegrand_functional_equation {g x : ℝ} (hg : g ≠ 0) (hx : 0 < x) :
    stieltjesWigertIntegrand (g : ℂ) ![Real.exp (-g) * x] =
      (Real.exp (-g / 2) * x : ℝ) * stieltjesWigertIntegrand (g : ℂ) ![x] := by
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  rw [stieltjesWigertIntegrand_one, stieltjesWigertIntegrand_one,
    Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp,
    show Real.exp (-g / 2) * x = Real.exp (-g / 2 + Real.log x) by
      rw [Real.exp_add, Real.exp_log hx],
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The ensemble and the eigenvalue integral. -/
theorem stieltjesWigertPartitionFunction_eq (N : ℕ) {g : ℂ} (hg : 0 < g.re) :
    stieltjesWigertPartitionFunction N g = (((2 * π * g) ^ (1 / 2 : ℂ)) ^ N)⁻¹ *
      (Complex.exp ((N : ℂ) ^ 3 * g / 2) * SinhGaussian.closedForm N g) := by
  rw [stieltjesWigertPartitionFunction, stieltjesWigertIntegrand_eq,
    ← SinhGaussian.integral_eq_closedForm hg, ← SinhGaussian.integral_logNormal hg]
  congr 3
  ext x
  simp

/-- Two and three points: `(x - y)²` once for each pair, and the weight `exp (-1)` at `x = e` or
`x = e⁻¹` for the coupling `1/2`. -/
theorem stieltjesWigertIntegrand_value_two :
    stieltjesWigertIntegrand ((1 / 2 : ℝ) : ℂ) ![Real.exp 1, 1] =
      ((Real.exp 1 - 1) ^ 2 * Real.exp (-1) : ℝ) := by
  rw [stieltjesWigertIntegrand_two, Real.log_exp, Real.log_one]
  push_cast
  norm_num

/-- Three points. -/
theorem stieltjesWigertIntegrand_value_three :
    stieltjesWigertIntegrand ((1 / 2 : ℝ) : ℂ) ![Real.exp 1, 1, Real.exp (-1)] =
      (((Real.exp 1 - 1) * (Real.exp 1 - Real.exp (-1)) * (1 - Real.exp (-1))) ^ 2 *
        Real.exp (-2) : ℝ) := by
  have h0 : (Ioi (0 : Fin 3)) = {1, 2} := by decide
  have h1 : (Ioi (1 : Fin 3)) = {2} := by decide
  have h2 : (Ioi (2 : Fin 3)) = ∅ := by decide
  simp [stieltjesWigertIntegrand, Fin.prod_univ_three, h0, h1, h2,
    Finset.prod_pair (show (1 : Fin 3) ≠ 2 by decide), mul_pow, ← Complex.exp_add]
  norm_num

/-- The functional equation of the ensemble: `f (q x) = q^(N(N-1)) ∏ (√q xᵢ) f (x)`, `q = exp (-g)`. -/
theorem stieltjesWigertIntegrand_scale {N : ℕ} {g : ℝ} (hg : g ≠ 0) {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) :
    stieltjesWigertIntegrand (g : ℂ) (fun i => Real.exp (-g) * x i) =
      ((Real.exp (-g) ^ (N * (N - 1)) * ∏ i, Real.exp (-g / 2) * x i : ℝ) : ℂ) *
        stieltjesWigertIntegrand (g : ℂ) x := by
  have hw : ∀ i, Complex.exp (-(Real.log (Real.exp (-g) * x i) : ℂ) ^ 2 / (2 * (g : ℂ))) =
      ((Real.exp (-g / 2) * x i : ℝ) : ℂ) *
        Complex.exp (-(Real.log (x i) : ℂ) ^ 2 / (2 * (g : ℂ))) := fun i => by
    have h := stieltjesWigertIntegrand_functional_equation hg (hx i)
    rwa [stieltjesWigertIntegrand_one, stieltjesWigertIntegrand_one] at h
  simp only [stieltjesWigertIntegrand, hw, Finset.prod_mul_distrib, Complex.ofReal_mul,
    ← mul_sub, mul_pow, Finset.prod_const, ← pow_mul, Complex.ofReal_pow, Complex.ofReal_prod]
  rw [Finset.prod_pow_eq_pow_sum, two_mul_sum_card_Ioi]
  ring

/-- The density is symmetric in the points. -/
theorem stieltjesWigertIntegrand_comp_perm {N : ℕ} (g : ℂ) (x : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    stieltjesWigertIntegrand g (x ∘ σ) = stieltjesWigertIntegrand g x := by
  have hdet : ∀ w : Fin N → ℝ, ∏ i, ∏ j ∈ Ioi i, ((w i : ℂ) - (w j : ℂ)) ^ 2 =
      (Matrix.vandermonde fun i => (w i : ℂ)).det ^ 2 := fun w => by
    rw [Matrix.det_vandermonde, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => sub_sq_comm _ _
  simp only [stieltjesWigertIntegrand, hdet]
  rw [show (Matrix.vandermonde fun i => ((x ∘ σ) i : ℂ)) =
      (Matrix.vandermonde fun i => (x i : ℂ)).submatrix σ id from rfl,
    Matrix.det_permute, mul_pow]
  simp only [Function.comp_apply,
    Equiv.prod_comp σ fun i => Complex.exp (-(Real.log (x i) : ℂ) ^ 2 / (2 * g))]
  rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
  simp

/-- For a real coupling and distinct points the density is a positive number. -/
theorem stieltjesWigertIntegrand_pos {N : ℕ} (g : ℝ) {x : Fin N → ℝ}
    (hx : Function.Injective x) :
    ∃ r : ℝ, 0 < r ∧ stieltjesWigertIntegrand g x = r := by
  refine ⟨(∏ i, ∏ j ∈ Ioi i, (x i - x j) ^ 2) *
    ∏ i, Real.exp (-Real.log (x i) ^ 2 / (2 * g)), ?_, ?_⟩
  · refine mul_pos (prod_pos fun i _ => prod_pos fun j hj => ?_)
      (prod_pos fun i _ => Real.exp_pos _)
    exact pow_two_pos_of_ne_zero (sub_ne_zero.2 (hx.ne (Finset.mem_Ioi.1 hj).ne))
  · simp [stieltjesWigertIntegrand]

/-- The change of variables `x = exp u` with an extra factor in the integrand. -/
theorem integral_pos_mul_stieltjesWigertIntegrand {N : ℕ} (g : ℂ) (F : (Fin N → ℝ) → ℂ) :
    ∫ x in Set.univ.pi fun _ : Fin N => Set.Ioi (0 : ℝ), F x * stieltjesWigertIntegrand g x =
      ∫ u : Fin N → ℝ, F (fun i => Real.exp (u i)) * SinhGaussian.integrand g (N : ℂ) u := by
  have hset : (Set.univ.pi fun _ : Fin N => Set.Ioi (0 : ℝ)) =
      Set.range (SinhGaussian.expMap (N := N)) := by
    rw [SinhGaussian.range_expMap]
    ext
    simp
  rw [hset, ← Set.image_univ, integral_image_eq_integral_abs_det_fderiv_smul
    volume MeasurableSet.univ (fun u _ => (SinhGaussian.hasFDerivAt_expMap u).hasFDerivWithinAt)
    SinhGaussian.expMap_injective.injOn, setIntegral_univ]
  simp only [stieltjesWigertIntegrand_eq, mul_smul_comm,
    ← SinhGaussian.jacobian_smul_logNormal]
  rfl

/-- The factors `1 + θ sin (π m log xᵢ / g)`, `m` an integer, do not change the partition
function: infinitely many ensembles with one value of `Z_sw`. -/
theorem stieltjesWigertPartitionFunction_deformed (N : ℕ) {g : ℂ} (hg : 0 < g.re) (m : ℤ)
    (θ : ℂ) :
    (((2 * π * g) ^ (1 / 2 : ℂ)) ^ N)⁻¹ *
        ∫ x in Set.univ.pi fun _ : Fin N => Set.Ioi (0 : ℝ),
          (∏ i, (1 + θ * Complex.sin (π * m * (Real.log (x i) : ℂ) / g))) *
            stieltjesWigertIntegrand g x =
      stieltjesWigertPartitionFunction N g := by
  have h1 := integral_pos_mul_stieltjesWigertIntegrand (N := N) g fun _ => 1
  have h := FurtherTheory.StieltjesFamily.integral_deformed_integrand (N := N) hg N m θ
  simp only [one_mul, Int.cast_natCast] at h1 h
  rw [stieltjesWigertPartitionFunction, h1, ← h, integral_pos_mul_stieltjesWigertIntegrand]
  simp only [Real.log_exp]

/-- Stieltjes' example `f_θ (x) = exp (-log² x) (1 + θ sin (2π log x))`: its moments
`√π exp ((n + 1)² / 4)` do not depend on `θ`. -/
theorem integral_pow_mul_stieltjesFamily (n : ℕ) (θ : ℂ) :
    ∫ x in Set.univ.pi fun _ : Fin 1 => Set.Ioi (0 : ℝ),
        (x 0 : ℂ) ^ n * (1 + θ * Complex.sin (2 * π * (Real.log (x 0) : ℂ))) *
          stieltjesWigertIntegrand (1 / 2) x =
      Complex.exp (((n : ℂ) + 1) ^ 2 / 4) * (π : ℂ) ^ (1 / 2 : ℂ) := by
  have hg : 0 < (1 / 2 : ℂ).re := by norm_num
  have key : ∀ (t : ℂ) (u : Fin 1 → ℝ),
      (((fun i => Real.exp (u i)) 0 : ℝ) : ℂ) ^ n *
          (1 + t * Complex.sin (2 * π * (Real.log ((fun i => Real.exp (u i)) 0) : ℂ))) *
          SinhGaussian.integrand (1 / 2) (1 : ℕ) u =
        (∏ i, (1 + t * Complex.sin (π * ((1 : ℤ) : ℂ) * u i / (1 / 2)))) *
          SinhGaussian.integrand (1 / 2) ((n + 1 : ℤ) : ℂ) u := fun t u => by
    simp only [SinhGaussian.integrand, Fin.prod_univ_one, Fin.sum_univ_one, Real.log_exp,
      Complex.ofReal_exp, ← Complex.exp_nat_mul]
    rw [show (π : ℂ) * ((1 : ℤ) : ℂ) * (u 0 : ℂ) / (1 / 2) = 2 * π * (u 0 : ℂ) by push_cast; ring]
    generalize 1 + t * Complex.sin (2 * π * (u 0 : ℂ)) = A
    rw [mul_comm (Complex.exp ((n : ℂ) * (u 0 : ℂ))) A]
    simp only [← mul_assoc]
    congr 1
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [integral_pos_mul_stieltjesWigertIntegrand]
  simp only [key, FurtherTheory.StieltjesFamily.integral_deformed_integrand hg,
    SinhGaussian.integral_eq hg]
  simp [SinhGaussian.closedForm, mul_comm]
  congr 1
  ring

/-- The mass factor `(2πg)^(1/2)` does not vanish for `0 < Re g`. -/
theorem massFactor_ne_zero {g : ℂ} (hg : 0 < g.re) : (2 * π * g) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (by simp [Real.pi_ne_zero, show g ≠ 0 from fun h => by simp [h] at hg])

/-- One point: the source's `q^(-1/2) = exp (g / 2)`, the mass of the normalised weight. -/
theorem stieltjesWigertPartitionFunction_one {g : ℂ} (hg : 0 < g.re) :
    stieltjesWigertPartitionFunction 1 g = Complex.exp (g / 2) := by
  have h0 := massFactor_ne_zero hg
  rw [stieltjesWigertPartitionFunction_eq 1 hg]
  simp [SinhGaussian.closedForm]
  field_simp

/-- Two points: the source's `2! q^(-5) (1 - q)`, with `q = exp (-g)`. -/
theorem stieltjesWigertPartitionFunction_two {g : ℂ} (hg : 0 < g.re) :
    stieltjesWigertPartitionFunction 2 g =
      2 * Complex.exp (5 * g) * (1 - Complex.exp (-g)) := by
  have hsq : ((2 * π * g : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = 2 * π * g := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  have hg0 : (2 * π * g : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, show g ≠ 0 from fun h => by simp [h] at hg]
  have h2 : (2 * π : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero])
  have hc : SinhGaussian.closedForm 2 g = 4 * π * g * (Complex.exp g - 1) :=
    mul_left_cancel₀ (inv_ne_zero h2)
      ((sinhGaussianIntegral_eq_closedForm 2 hg).symm.trans (sinhGaussianIntegral_two hg))
  have e : Complex.exp ((5 : ℂ) * g) = Complex.exp ((2 : ℂ) ^ 3 * g / 2) * Complex.exp g := by
    rw [← Complex.exp_add]
    ring_nf
  rw [stieltjesWigertPartitionFunction_eq 2 hg, hsq, hc, e, Complex.exp_neg]
  have hne := Complex.exp_ne_zero g
  have hg1 : g ≠ 0 := fun h => by simp [h] at hg
  field_simp
  push_cast
  ring_nf

/-- It is Tierz's closed value of `Z_sw`,
`N! q^(-N(2N-1)(2N+1)/6) ∏ i<j (1 - q^(j - i))` with `q = exp (-g)`. -/
theorem stieltjesWigertPartitionFunction_eq_tierz (N : ℕ) {g : ℝ} (hg : 0 < g) :
    stieltjesWigertPartitionFunction N g =
      ((N.factorial * Real.exp (g * (N * (2 * (N : ℝ) - 1) * (2 * N + 1) / 6)) *
        ∏ i : Fin N, ∏ j ∈ Ioi i, (1 - Real.exp (-g * ((j : ℝ) - (i : ℝ)))) : ℝ) : ℂ) := by
  have h := sinhGaussianIntegral_eq_tierz N hg
  rw [sinhGaussianIntegral_eq_closedForm N (by simpa using hg)] at h
  have hsq : Real.sqrt (2 * π * g) = 2 * π * Real.sqrt (g / (2 * π)) := by
    rw [show 2 * π * g = (2 * π) ^ 2 * (g / (2 * π)) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hexp : Real.exp (g * (N * (2 * (N : ℝ) - 1) * (2 * N + 1) / 6)) =
      Real.exp ((N : ℝ) ^ 3 * g / 2) * Real.exp (g * (N * ((N : ℝ) ^ 2 - 1) / 6)) := by
    rw [← Real.exp_add]
    ring_nf
  have hs : (Real.sqrt (g / (2 * π)) : ℂ) ^ N ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne')
  have h2 : ((2 : ℂ) * π) ^ N ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0))
  have hroot : (2 * π * (g : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * π * g) : ℝ) : ℂ) := by
    rw [show (2 * π * (g : ℂ)) = ((2 * π * g : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow]
  rw [stieltjesWigertPartitionFunction_eq N (by simpa using hg), hroot, hsq, hexp]
  rw [inv_mul_eq_iff_eq_mul₀ h2] at h
  rw [h]
  push_cast
  rw [mul_pow]
  field_simp

end ChernSimons
