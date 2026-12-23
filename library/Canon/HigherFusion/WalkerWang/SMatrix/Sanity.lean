/-
Tests for the S-matrix.
-/
import Canon.HigherFusion.WalkerWang.SMatrix
import Canon.FusionTheory.Basic.Sanity
import Canon.Lemmas.FusionTheory.Duality
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.FibonacciTwist
import Canon.Lemmas.FusionTheory.PointedBraiding
import Canon.Lemmas.FusionTheory.Spin
import Canon.Lemmas.FusionTheory.WalkerWang.Plaquette
import Canon.Lemmas.FusionTheory.WalkerWang.VisitUnitary
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.CurveSteps
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the S-matrix

* In every theory the entry at two vacua is `1/D` and the row of the vacuum holds `d a / D`.
* The entry at `a` and the dual of `b` is that of Kitaev's (223) at `a` and `b`.
* It is symmetric and does not change when both labels are replaced by their duals (Kitaev's
  (224)).
* For the anyons of `ℤ/3` with the exchange phase `ω^(ab)`, `ω = exp (2πi/3)`, it is
  `ω^(2ab)/√3`: at two generators `ω²/√3`, and at a generator and its dual, which is not itself,
  the conjugate `ω/√3`.
* For the Fibonacci anyons, whose particle has dimension `φ`, the entry at two particles is
  `-1/√(1 + φ²)`: each channel is weighed by its own dimension.
* For the semions it is `(1/√2) (1, 1; 1, -1)`, and it is invertible; for the bosons of `ℤˣ` with
  trivial braiding all entries agree, so it is not.
-/

namespace HigherFusion.WalkerWang.SMatrixTest

open FusionTheory LatticeConjectures LatticeConjectures.SignModel

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The row of the vacuum holds the dimensions divided by `D`. -/
theorem normalizedSMatrix_one_left (B : T.Braiding) (a : M) :
    normalizedSMatrix B T.one a =
      (T.qdim a : ℂ) / ((Real.sqrt (∑ s, T.qdim s * T.qdim s) : ℝ) : ℂ) := by
  unfold normalizedSMatrix
  conv_lhs =>
    arg 2
    rw [Fintype.sum_eq_single a fun c hc => by
      have : IsEmpty (T.V T.one a c) := ⟨fun x => hc (T.vacuum_left _ _ x).symm⟩
      simp]
  have h1 : Fintype.card (T.V T.one a a) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨T.unitR a, T.unitR_unique a⟩
  rw [h1, B.topologicalSpin_one, Nat.cast_one, one_mul, one_mul,
    mul_div_assoc, div_self, mul_one, mul_comm, div_eq_mul_inv]
  exact fun h => by
    have hn := B.norm_topologicalSpin a
    simp [h] at hn

/-- The entry at `a` and the dual of `b` is Kitaev's (223) at `a` and `b`: the fusion is that of
`a` with the dual of `b`, the spins are those of `a` and `b`. -/
theorem normalizedSMatrix_dual_right (B : T.Braiding) (a b : M) :
    normalizedSMatrix B a (T.dual b) =
      1 / ((Real.sqrt (∑ s, T.qdim s * T.qdim s) : ℝ) : ℂ) *
        ∑ c, (Fintype.card (T.V a (T.dual b) c) : ℂ) *
          (T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b)) * T.qdim c := by
  rw [normalizedSMatrix, B.topologicalSpin_dual, one_div]
  exact congrArg _ (Finset.sum_congr rfl fun c _ => by ring)

/-- It is symmetric. -/
theorem normalizedSMatrix_comm (B : T.Braiding) (a b : M) :
    normalizedSMatrix B a b = normalizedSMatrix B b a := by
  simp only [normalizedSMatrix, B.card_V_comm a b]
  exact congrArg _ (Finset.sum_congr rfl fun c _ => by rw [mul_comm (T.topologicalSpin B a)])

/-- It does not change when both labels are replaced by their duals. -/
theorem normalizedSMatrix_dual_dual (B : T.Braiding) (a b : M) :
    normalizedSMatrix B (T.dual a) (T.dual b) = normalizedSMatrix B a b := by
  simp only [normalizedSMatrix, B.topologicalSpin_dual]
  refine congrArg _ (Fintype.sum_equiv
    ⟨T.dual, T.dual, T.dual_dual, T.dual_dual⟩ _ _ fun c => ?_)
  rw [Equiv.coe_fn_mk]
  simp only [T.qdim_dual, B.topologicalSpin_dual]
  rw [show Fintype.card (T.V a b (T.dual c)) = Fintype.card (T.V (T.dual a) (T.dual b) c) by
    rw [T.card_V_dual_left a b, B.card_V_comm, FusionTheory.BasicTest.card_V_rotate, T.dual_dual]]

/-- The entry at two vacua is `1/D`. -/
theorem normalizedSMatrix_one_one (B : T.Braiding) :
    normalizedSMatrix B T.one T.one = 1 / ((Real.sqrt (∑ s, T.qdim s * T.qdim s) : ℝ) : ℂ) := by
  rw [normalizedSMatrix_one_left, FusionTheory.BasicTest.qdim_one, Complex.ofReal_one]

/-- The cube root of unity `exp (2πi/3)`. -/
noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega_primitive : IsPrimitiveRoot omega 3 := by
  simpa [omega] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- The exchange phase `ω^(ab)` of the anyons of `ℤ/3`. -/
noncomputable def cyclicPhase (a b : Multiplicative (ZMod 3)) : ℂ :=
  omega ^ ((Multiplicative.toAdd a).val * (Multiplicative.toAdd b).val)

/-- These anyons. -/
noncomputable def cyclicBraiding : (pointed (Multiplicative (ZMod 3))).Braiding :=
  pointedBraiding cyclicPhase
    (fun a b => by
      rw [cyclicPhase, star_pow, Complex.star_def, ← Complex.inv_eq_conj
        (omega_primitive.norm'_eq_one (by norm_num)), inv_pow, mul_inv_cancel₀]
      exact pow_ne_zero _ (omega_primitive.ne_zero (by norm_num)))
    (fun x y z => by
      rw [cyclicPhase, cyclicPhase, cyclicPhase, ← pow_add, ← mul_add, toAdd_mul, ZMod.val_add,
        pow_mul, pow_mul,
        pow_eq_pow_mod _ (show (omega ^ (Multiplicative.toAdd x).val) ^ 3 = 1 by
          rw [← pow_mul, mul_comm, pow_mul, omega_primitive.pow_eq_one, one_pow])])
    (fun x y z => by
      rw [cyclicPhase, cyclicPhase, cyclicPhase, ← pow_add, ← add_mul, toAdd_mul, ZMod.val_add,
        mul_comm _ (Multiplicative.toAdd x).val, mul_comm _ (Multiplicative.toAdd x).val,
        pow_mul, pow_mul,
        pow_eq_pow_mod _ (show (omega ^ (Multiplicative.toAdd x).val) ^ 3 = 1 by
          rw [← pow_mul, mul_comm, pow_mul, omega_primitive.pow_eq_one, one_pow])])

/-- The spins of these anyons are `ω^(a²)`, their dimensions one. -/
theorem cyclic_spin (a : Multiplicative (ZMod 3)) :
    (pointed (Multiplicative (ZMod 3))).qdim a = 1 ∧
      (pointed (Multiplicative (ZMod 3))).topologicalSpin cyclicBraiding a = cyclicPhase a a := by
  have hd : ∀ b, (pointed (Multiplicative (ZMod 3))).qdim b = 1 := fun b => by
    change ‖(1 : ℂ)‖⁻¹ = 1
    simp
  refine ⟨hd a, ?_⟩
  rw [topologicalSpin, hd, Complex.ofReal_one, inv_one, one_mul,
    Fintype.sum_eq_single (a * a) fun c hc => ?_, hd, Complex.ofReal_one, one_mul, Matrix.trace,
    sum_V_pointed rfl]
  · rfl
  · have : IsEmpty ((pointed (Multiplicative (ZMod 3))).V a a c) := ⟨fun g => hc g.down.symm⟩
    simp [Matrix.trace]

/-- Their S-matrix: `ω²/√3` at two generators and the conjugate at a generator and its dual. -/
theorem normalizedSMatrix_cyclic :
    normalizedSMatrix cyclicBraiding (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
        omega ^ 2 / ((Real.sqrt 3 : ℝ) : ℂ) ∧
      normalizedSMatrix cyclicBraiding (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2) =
        omega / ((Real.sqrt 3 : ℝ) : ℂ) ∧ omega ^ 2 ≠ omega := by
  have hw := omega_primitive
  have h0 : omega ≠ 0 := hw.ne_zero (by norm_num)
  have h3 : omega ^ 3 = 1 := hw.pow_eq_one
  have hD : (∑ s, (pointed (Multiplicative (ZMod 3))).qdim s *
      (pointed (Multiplicative (ZMod 3))).qdim s) = (3 : ℝ) := by
    simp [(cyclic_spin _).1]
  have hS : ∀ a b, normalizedSMatrix cyclicBraiding a b = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ *
      (cyclicPhase (a * b) (a * b) / (cyclicPhase a a * cyclicPhase b b)) := fun a b => by
    rw [normalizedSMatrix, hD, Fintype.sum_eq_single (a * b) fun c hc => by
      simp [card_V_pointed, Ne.symm hc]]
    simp [card_V_pointed, (cyclic_spin _).1, (cyclic_spin _).2]
  refine ⟨?_, ?_, fun h => hw.pow_ne_one_of_pos_of_lt one_ne_zero (by norm_num)
    (mul_right_cancel₀ h0 (by rw [pow_one, ← sq, h, one_mul]))⟩
  · rw [hS, show cyclicPhase (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) = omega ^ 4 from rfl,
      show cyclicPhase (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = omega ^ 1 from rfl]
    field_simp
  · rw [hS, show cyclicPhase (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 2)
      (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 2) = omega ^ 0 from rfl,
      show cyclicPhase (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = omega ^ 1 from rfl,
      show cyclicPhase (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 2) = omega ^ 4 from rfl]
    field_simp
    linear_combination (-(omega ^ 3) - 1) * h3

/-- The spins of the Fibonacci anyons with the exchanges `fibR`. -/
theorem fibonacci_spin (B : fibonacci.Braiding)
    (hR : ∀ a b c i j, B.R a b c i j = Anyon.fibR a b c) :
    fibonacci.topologicalSpin B false = 1 ∧
      fibonacci.topologicalSpin B true = Complex.exp (Real.pi * Complex.I / 5) ^ 4 := by
  refine ⟨B.topologicalSpin_one, ?_⟩
  have h0 := Anyon.fib_goldenRatio_ne_zero
  have hφ := Anyon.fib_goldenRatio_sq
  have hω := Anyon.fib_cexp_sq
  have r1 : Anyon.fibR true true true = Complex.exp (Real.pi * Complex.I / 5) ^ 3 := by
    rw [Anyon.fibR, if_pos (by decide), if_pos (by decide), if_neg (by decide),
      Anyon.fib_cexp_three]
  have r0 : Anyon.fibR true true false = -Complex.exp (Real.pi * Complex.I / 5) := by
    rw [Anyon.fibR, if_pos (by decide), if_pos (by decide), if_pos rfl, Anyon.fib_cexp_neg_four]
  simp only [topologicalSpin, Fintype.sum_bool, qdim_fibonacci, if_true,
    if_neg Bool.false_ne_true, Complex.ofReal_one, one_mul, Matrix.trace, Matrix.diag_apply,
    FibExample.sum_V, dif_pos (Anyon.fibN_ττ _), hR, r0, r1]
  generalize Complex.exp (Real.pi * Complex.I / 5) = ω at hω ⊢
  generalize ((Real.goldenRatio : ℝ) : ℂ) = g at hφ h0 hω ⊢
  grind

/-- At two particles of the Fibonacci theory it is `-1/√(1 + φ²)`. -/
theorem normalizedSMatrix_fibonacci :
    ∃ B : fibonacci.Braiding, (∀ a b c i j, B.R a b c i j = Anyon.fibR a b c) ∧
      normalizedSMatrix B true true =
        -1 / ((Real.sqrt (1 + Real.goldenRatio ^ 2) : ℝ) : ℂ) := by
  refine ⟨FibExample.braiding, FibExample.braiding_R, ?_⟩
  obtain ⟨h0, h1⟩ := fibonacci_spin FibExample.braiding FibExample.braiding_R
  have hD : (∑ s, fibonacci.qdim s * fibonacci.qdim s) = 1 + Real.goldenRatio ^ 2 := by
    simp only [Fintype.sum_bool, qdim_fibonacci, if_true, Bool.false_eq_true, if_false, mul_one]
    ring
  rw [normalizedSMatrix, hD, Fintype.sum_bool, h0, h1]
  simp only [FibExample.card_V, Anyon.fibN_ττ, if_true, qdim_fibonacci, Nat.cast_one,
    if_neg Bool.false_ne_true, Complex.ofReal_one, one_mul, mul_one]
  have hφ := Anyon.fib_goldenRatio_sq
  have hω := Anyon.fib_cexp_sq
  have hne := Complex.exp_ne_zero (Real.pi * Complex.I / 5)
  generalize Complex.exp (Real.pi * Complex.I / 5) = ω at hω hne ⊢
  generalize ((Real.goldenRatio : ℝ) : ℂ) = g at hφ hω ⊢
  field_simp
  grind

/-- The semion S-matrix, and that of two bosons with trivial braiding. -/
theorem normalizedSMatrix_sign (a b : ℤˣ) :
    normalizedSMatrix (signBraiding true) a b =
        (if a = -1 ∧ b = -1 then -1 else 1) / ((Real.sqrt 2 : ℝ) : ℂ) ∧
      normalizedSMatrix (signBraiding false) a b = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
  have h2 : (∑ s : ℤˣ, (signTheory true).qdim s * (signTheory true).qdim s) = 2 := by
    simp [qdim_signTheory]
  have h2' : (∑ s : ℤˣ, (signTheory false).qdim s * (signTheory false).qdim s) = 2 := by
    simp [qdim_signTheory]
  constructor
  · rw [normalizedSMatrix, h2, Fintype.sum_eq_single (a * b) fun c hc => by
      simp [card_V_sign, Ne.symm hc]]
    simp only [card_V_sign, qdim_signTheory, topologicalSpin_signBraiding]
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [signPhase, semionPhase, div_eq_mul_inv, mul_comm]
  · rw [normalizedSMatrix, h2', Fintype.sum_eq_single (a * b) fun c hc => by
      simp [card_V_sign, Ne.symm hc]]
    simp [card_V_sign, qdim_signTheory, topologicalSpin_signBraiding, signPhase]

/-- The semion S-matrix is invertible. -/
theorem normalizedSMatrix_semion_det :
    (Matrix.of (normalizedSMatrix (signBraiding true))).det ≠ 0 := by
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [← Matrix.det_reindex_self (Equiv.ofBijective (fun a : ℤˣ => if a = 1 then (0 : Fin 2) else 1)
    (by decide)), Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  rw [show (Equiv.ofBijective (fun a : ℤˣ => if a = 1 then (0 : Fin 2) else 1) (by decide)).symm 0
      = (1 : ℤˣ) from (Equiv.symm_apply_eq _).2 rfl,
    show (Equiv.ofBijective (fun a : ℤˣ => if a = 1 then (0 : Fin 2) else 1) (by decide)).symm 1
      = (-1 : ℤˣ) from (Equiv.symm_apply_eq _).2 rfl]
  simp only [(normalizedSMatrix_sign _ _).1]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  field_simp
  norm_num

/-- That of the two bosons is not. -/
theorem normalizedSMatrix_boson_det :
    (Matrix.of (normalizedSMatrix (signBraiding false))).det = 0 :=
  Matrix.det_zero_of_row_eq (show (1 : ℤˣ) ≠ -1 by decide) <| by
    funext b
    simp [(normalizedSMatrix_sign _ _).2]

end HigherFusion.WalkerWang.SMatrixTest
