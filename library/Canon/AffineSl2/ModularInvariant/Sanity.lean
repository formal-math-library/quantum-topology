import Canon.AffineSl2.ModularInvariant
import Canon.Lemmas.AffineSl2.SineMatrixFive
import Canon.Lemmas.ModularInvariant.SlTwo.InvarianceExceptional
import Canon.Lemmas.ModularInvariant.SlTwo.SineMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for the modular invariants of affine `sl₂`

* `S` has the tabulated entries at the levels 1, 2 and 4, is symmetric, squares to one at every
  level and changes by a sign under `b ↦ k - b`; `T` has the phases of `h - c/24`, and at level 1
  the cube of `S T` is the square of `S`.
* At level 4 the matrix of type D is an invariant. Each of the four laws rejects a matrix that the
  other three accept.
* The exceptional matrices have their tabulated entries and totals, commute with `T` and with
  `S`, and are modular invariants at their levels; one block of the matrix of type `E₆` alone
  commutes with `T` but not with `S`.
-/

namespace AffineSl2

open scoped Matrix Real

noncomputable section

/-- `S` is symmetric. -/
theorem sMatrix_comm (k : ℕ) (a b : Fin (k + 1)) : sMatrix k a b = sMatrix k b a := by
  simp only [sMatrix, Matrix.of_apply, mul_comm ((a : ℕ) + 1 : ℝ)]

/-- Replacing `b` by `k - b` multiplies the entry at `(a, b)` of `S` by `(-1) ^ a`. -/
theorem sMatrix_rev (k : ℕ) (a b : Fin (k + 1)) :
    sMatrix k a b.rev = (-1) ^ (a : ℕ) * sMatrix k a b := by
  have hn : (k : ℝ) + 2 ≠ 0 := by positivity
  have hb : ((b.rev : ℕ) : ℝ) = k - (b : ℕ) := by
    rw [Fin.val_rev, Nat.cast_sub b.isLt]
    push_cast
    ring
  have h : π * (((a : ℕ) + 1) * (((b.rev : ℕ) : ℝ) + 1)) / (k + 2) =
      ((a : ℕ) + 1 : ℕ) * π - π * (((a : ℕ) + 1) * ((b : ℕ) + 1)) / (k + 2) := by
    rw [hb]
    field_simp
    push_cast
    ring
  simp only [sMatrix, Matrix.of_apply, h, Real.sin_nat_mul_pi_sub]
  push_cast
  ring

/-- The sum of `cos (π m c / n)` over `c < n`, for an integer `m` that `2n` does not divide. -/
theorem sum_cos_mul_pi_div {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : ¬ (2 * n : ℤ) ∣ m) :
    ∑ c ∈ Finset.range n, Real.cos (π * m * c / n) = (1 - (-1 : ℝ) ^ m) / 2 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set z : ℂ := Complex.exp (((π * m / n : ℝ) : ℂ) * Complex.I) with hz
  have hz1 : z ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h
    refine hm ⟨j, ?_⟩
    have h' := congrArg Complex.im hj
    simp [mul_comm] at h'
    have hn'' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp at h'
    have : (m : ℝ) = 2 * n * j := by
      have hπ := Real.pi_pos
      nlinarith [h']
    exact_mod_cast this
  have hzn : z ^ n = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
    rw [hz, ← Complex.exp_nat_mul]
    rw [show (n : ℂ) * (((π * m / n : ℝ) : ℂ) * Complex.I) = (m : ℂ) * (π * Complex.I) by
      push_cast; field_simp]
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    push_cast
    rfl
  have hsum : ∑ c ∈ Finset.range n, Real.cos (π * m * c / n) =
      (∑ c ∈ Finset.range n, z ^ c).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hz, ← Complex.exp_nat_mul, ← mul_assoc,
      show (c : ℂ) * ((π * m / n : ℝ) : ℂ) = ((π * m * c / n : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hnorm : z.re * z.re + z.im * z.im = 1 := by
    rw [hz, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← sq, ← sq,
      Real.cos_sq_add_sin_sq]
  have hre : z.re ≠ 1 := fun h => hz1 (Complex.ext h (by
    have : z.im * z.im = 0 := by rw [h] at hnorm; linarith
    simpa using this))
  have hns : Complex.normSq (z - 1) = 2 - 2 * z.re := by
    simp [Complex.normSq_apply]
    linarith
  have hne : (2 : ℝ) - 2 * z.re ≠ 0 := fun h => hre (by linarith)
  rw [hsum, geom_sum_eq hz1, hzn, Complex.div_re, hns]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im]
  field_simp
  ring

/-- `S` squares to the identity: it is orthogonal. -/
theorem sMatrix_mul_self (k : ℕ) : sMatrix k * sMatrix k = 1 := by
  ext a b
  set n : ℕ := k + 2 with hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set A : ℤ := (a : ℕ) + 1 with hA
  set B : ℤ := (b : ℕ) + 1 with hB
  let f : ℕ → ℝ := fun c => Real.sin (π * (A * c) / n) * Real.sin (π * (B * c) / n)
  have hprod : ∀ c : ℕ, f c =
      (Real.cos (π * ((A - B : ℤ) : ℝ) * c / n) - Real.cos (π * ((A + B : ℤ) : ℝ) * c / n)) / 2 :=
    fun c => by
      rw [show π * ((A - B : ℤ) : ℝ) * c / n = π * (A * c) / n - π * (B * c) / n by
          push_cast; ring,
        show π * ((A + B : ℤ) : ℝ) * c / n = π * (A * c) / n + π * (B * c) / n by push_cast; ring,
        Real.cos_sub, Real.cos_add]
      simp only [f]
      ring
  have hfull : ∑ c ∈ Finset.range n, f c = if a = b then (n : ℝ) / 2 else 0 := by
    simp only [hprod, ← Finset.sum_div, Finset.sum_sub_distrib]
    have ha := a.isLt
    have hb := b.isLt
    have hplus : ¬ (2 * n : ℤ) ∣ A + B := fun ⟨j, hj⟩ => by
      rcases lt_trichotomy j 0 with h | h | h <;> [nlinarith; (subst h; omega); nlinarith]
    rw [sum_cos_mul_pi_div (by omega) hplus]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, show A - B = 0 by omega, show A + B = 2 * A by omega, zpow_mul]
      simp
    · have hminus : ¬ (2 * n : ℤ) ∣ A - B := fun ⟨j, hj⟩ => by
        rcases lt_trichotomy j 0 with h | h | h
        · nlinarith
        · subst h
          exact hab (Fin.ext (by omega))
        · nlinarith
      rw [sum_cos_mul_pi_div (by omega) hminus, if_neg hab,
        show A + B = (A - B) + 2 * B by ring, zpow_add₀ (by norm_num), zpow_mul]
      simp
  have hshift : ∑ c : Fin (k + 1), f ((c : ℕ) + 1) = if a = b then (n : ℝ) / 2 else 0 := by
    rw [← hfull, show n = k + 1 + 1 from rfl, Finset.sum_range_succ',
      Fin.sum_univ_eq_sum_range fun c => f (c + 1)]
    simp [f]
  have hentry : ∀ c : Fin (k + 1), sMatrix k a c * sMatrix k c b =
      (((2 : ℝ) / n * f ((c : ℕ) + 1) : ℝ) : ℂ) := by
    intro c
    simp only [sMatrix, Matrix.of_apply, ← Complex.ofReal_mul]
    congr 1
    have hs : Real.sqrt (2 / n) * Real.sqrt (2 / n) = 2 / n :=
      Real.mul_self_sqrt (by positivity)
    have e : ((k : ℝ) + 2) = n := by simp [hn]
    rw [e]
    simp only [f, hA, hB]
    push_cast
    rw [show ((c : ℕ) + 1 : ℝ) * ((b : ℕ) + 1) = ((b : ℕ) + 1) * ((c : ℕ) + 1) by ring]
    linear_combination (Real.sin (π * (((a : ℕ) + 1) * ((c : ℕ) + 1)) / n) *
      Real.sin (π * (((b : ℕ) + 1) * ((c : ℕ) + 1)) / n)) * hs
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun c _ => hentry c, ← Complex.ofReal_sum,
    ← Finset.mul_sum, hshift, Matrix.one_apply]
  split_ifs <;> simp

/-- At level 1, `S` is `(√2)⁻¹` times the matrix with rows `1, 1` and `1, -1`. -/
theorem sMatrix_level_one :
    sMatrix 1 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • !![1, 1; 1, -1] := by
  have key : Real.sqrt (2 / 3) * (Real.sqrt 3 / 2) = Real.sqrt 2 / 2 := by
    rw [← mul_div_assoc, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have h1 : Real.sin (π / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have h2 : Real.sin (π * 2 / 3) = Real.sqrt 3 / 2 := by
    rw [show π * 2 / 3 = π - π / 3 by ring, Real.sin_pi_sub, h1]
  have h4 : Real.sin (π * 4 / 3) = -(Real.sqrt 3 / 2) := by
    rw [show π * 4 / 3 = π / 3 + π by ring, Real.sin_add_pi, h1]
  have e : ∀ a b : Fin 2, sMatrix 1 a b =
      ((Real.sqrt (2 / 3) * Real.sin (π * ((((a : ℕ) + 1) * ((b : ℕ) + 1) : ℕ)) / 3) : ℝ) : ℂ) :=
    fun a b => by norm_num [sMatrix]
  ext a b
  fin_cases a <;> fin_cases b <;> rw [e] <;> simp only [Matrix.smul_apply] <;>
    norm_num [h1, h2, h4, key, -Real.sqrt_div', -Real.sqrt_div]

/-- At level 2, `S` is the matrix of the Ising model. -/
theorem sMatrix_level_two : sMatrix 2 = (1 / 2 : ℂ) •
    !![1, (Real.sqrt 2 : ℂ), 1; (Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ);
      1, -(Real.sqrt 2 : ℂ), 1] := by
  have hs : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [show (1 : ℝ) / 2 = 2 / 4 by norm_num, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : Real.sin (π / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have h2 : Real.sin (π * 2 / 4) = 1 := by
    rw [show π * 2 / 4 = π / 2 by ring, Real.sin_pi_div_two]
  have h3 : Real.sin (π * 3 / 4) = Real.sqrt 2 / 2 := by
    rw [show π * 3 / 4 = π - π / 4 by ring, Real.sin_pi_sub, h1]
  have h4 : Real.sin (π * 4 / 4) = 0 := by
    rw [show π * 4 / 4 = π by ring, Real.sin_pi]
  have h6 : Real.sin (π * 6 / 4) = -1 := by
    rw [show π * 6 / 4 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have h9 : Real.sin (π * 9 / 4) = Real.sqrt 2 / 2 := by
    rw [show π * 9 / 4 = π / 4 + 2 * π by ring, Real.sin_add_two_pi, h1]
  have e : ∀ a b : Fin 3, sMatrix 2 a b =
      ((Real.sqrt 2 / 2 * Real.sin (π * ((((a : ℕ) + 1) * ((b : ℕ) + 1) : ℕ)) / 4) : ℝ) : ℂ) :=
    fun a b => by
      simp only [sMatrix, Matrix.of_apply]
      congr 1
      norm_num only
      rw [hs]
      push_cast
      rfl
  ext a b
  fin_cases a <;> fin_cases b <;> rw [e] <;> norm_num [h1, h2, h3, h4, h6, h9] <;>
    (rw [← Complex.ofReal_inj] at hsq; push_cast at hsq;
      first | (linear_combination (0 : ℂ) * hsq) | (linear_combination hsq / 4))

/-- At level 4, `S` is `(√3)⁻¹` times a matrix with entries `±1/2`, `±√3/2`, `±1` and `0`. -/
theorem sMatrix_level_four : sMatrix 4 = ((Real.sqrt 3)⁻¹ : ℂ) •
    !![1 / 2, (Real.sqrt 3 : ℂ) / 2, 1, (Real.sqrt 3 : ℂ) / 2, 1 / 2;
      (Real.sqrt 3 : ℂ) / 2, (Real.sqrt 3 : ℂ) / 2, 0, -((Real.sqrt 3 : ℂ) / 2),
        -((Real.sqrt 3 : ℂ) / 2);
      1, 0, -1, 0, 1;
      (Real.sqrt 3 : ℂ) / 2, -((Real.sqrt 3 : ℂ) / 2), 0, (Real.sqrt 3 : ℂ) / 2,
        -((Real.sqrt 3 : ℂ) / 2);
      1 / 2, -((Real.sqrt 3 : ℂ) / 2), 1, -((Real.sqrt 3 : ℂ) / 2), 1 / 2] :=
  (show sMatrix 4 = Matrix.of sineEntry by
    ext a b; simp [sMatrix, sineEntry]).trans of_sineEntry

/-- At level 0 the only entry of `S` is `1`. -/
theorem sMatrix_level_zero : sMatrix 0 0 0 = 1 := by
  norm_num [sMatrix]

/-- At level 4 the phase of `T` at the label 2 is `i`. -/
theorem tMatrix_level_four_two : tMatrix 4 2 2 = Complex.I := by
  simp only [tMatrix, Matrix.diagonal_apply_eq]
  refine Eq.trans (congrArg Complex.exp ?_) Complex.exp_pi_div_two_mul_I
  norm_num
  ring

/-- `T` is diagonal, and its phase at `a` is the vacuum phase `exp (-2πi c/24)`, `c = 3k/(k+2)`,
times `exp (2πi h)`, `h = a(a+2)/(4(k+2))`. -/
theorem tMatrix_eq_phases (k : ℕ) :
    tMatrix k = Matrix.diagonal fun a : Fin (k + 1) =>
      Complex.exp (-(2 * π * Complex.I * (3 * k / (k + 2) / 24))) *
        Complex.exp (2 * π * Complex.I * ((a : ℕ) * ((a : ℕ) + 2) / (4 * (k + 2)))) := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  refine congrArg Matrix.diagonal (funext fun a => ?_)
  rw [← Complex.exp_add]
  congr 1
  field_simp
  ring

/-- At level 1, `T` has the phases `exp (-πi/12)` and `exp (5πi/12)`. -/
theorem tMatrix_level_one : tMatrix 1 = Matrix.diagonal
    ![Complex.exp (-(π * Complex.I / 12)), Complex.exp (5 * π * Complex.I / 12)] := by
  refine congrArg Matrix.diagonal (funext fun a => ?_)
  fin_cases a <;> simp <;> congr 1 <;> ring

/-- At level 1, `(S T) ^ 3 = S ^ 2`. -/
theorem sMatrix_mul_tMatrix_cube_level_one :
    (sMatrix 1 * tMatrix 1) ^ 3 = sMatrix 1 ^ 2 := by
  set u : ℂ := Complex.exp (-(π * Complex.I / 12))
  have hu : Complex.exp (5 * π * Complex.I / 12) = Complex.I * u := by
    rw [show 5 * π * Complex.I / 12 = π / 2 * Complex.I + -(π * Complex.I / 12) by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have hu3 : u ^ 3 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    rw [← Complex.exp_nat_mul]
    rw [show ((3 : ℕ) : ℂ) * -(π * Complex.I / 12) = ((-(π / 4) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
    ring
  set s : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hss : s * s = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  set M : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 1, -Complex.I] with hM
  have hst : sMatrix 1 * tMatrix 1 = (s * u) • M := by
    rw [sMatrix_level_one, tMatrix_level_one, hu, hM]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [u, s, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hcube : M ^ 3 = (2 * (1 + Complex.I)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq, hM]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  rw [hst, smul_pow, hcube, smul_smul, sq (sMatrix 1), sMatrix_mul_self]
  have hscalar : (s * u) ^ 3 * (2 * (1 + Complex.I)) = 1 := by
    rw [mul_pow, hu3]
    linear_combination (2 * (1 - Complex.I ^ 2) * (s * s + 1 / 2)) * hss -
      (1 / 2 : ℂ) * Complex.I_sq
  rw [hscalar, one_smul]

/-- The matrix of type `D₄` at level 4. -/
theorem dSeriesMatrix_level_four : dSeriesMatrix 4 =
    !![1, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 2, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [dSeriesMatrix, Nat.even_iff]

/-- At level 2 the matrix of type D is the identity. -/
theorem dSeriesMatrix_level_two : dSeriesMatrix 2 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [dSeriesMatrix, Nat.even_iff]

/-- At level 6 the matrix of type D is the permutation that exchanges `1` and `5`. -/
theorem dSeriesMatrix_level_six :
    dSeriesMatrix 6 1 5 = 1 ∧ dSeriesMatrix 6 5 1 = 1 ∧ dSeriesMatrix 6 1 1 = 0 ∧
      dSeriesMatrix 6 3 3 = 1 ∧ dSeriesMatrix 6 2 4 = 0 ∧ dSeriesMatrix 6 2 2 = 1 ∧
      dSeriesMatrix 6 0 6 = 0 := by
  norm_num [dSeriesMatrix, Nat.even_iff, Fin.ext_iff]

/-- At level 8 the fixed point `4` has multiplicity `2`, and odd labels do not occur. -/
theorem dSeriesMatrix_level_eight :
    dSeriesMatrix 8 4 4 = 2 ∧ dSeriesMatrix 8 2 6 = 1 ∧ dSeriesMatrix 8 2 2 = 1 ∧
      dSeriesMatrix 8 3 3 = 0 ∧ dSeriesMatrix 8 3 5 = 0 ∧ dSeriesMatrix 8 2 4 = 0 := by
  norm_num [dSeriesMatrix, Nat.even_iff, Fin.ext_iff]

/-- Equal residues of `(a + 1)²` modulo `4(k + 2)` give equal phases of `T`. -/
theorem tMatrix_eq_of_sq_mod {k : ℕ} {a b : Fin (k + 1)}
    (h : ((a : ℕ) + 1) ^ 2 % (4 * (k + 2)) = ((b : ℕ) + 1) ^ 2 % (4 * (k + 2))) :
    tMatrix k a a = tMatrix k b b := by
  simp only [tMatrix, Matrix.diagonal_apply_eq]
  have ha' := Nat.div_add_mod (((a : ℕ) + 1) ^ 2) (4 * (k + 2))
  have hb' := Nat.div_add_mod (((b : ℕ) + 1) ^ 2) (4 * (k + 2))
  rw [h] at ha'
  generalize ((a : ℕ) + 1) ^ 2 / (4 * (k + 2)) = p at ha'
  generalize ((b : ℕ) + 1) ^ 2 / (4 * (k + 2)) = q at hb'
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨(p : ℤ) - (q : ℤ), ?_⟩
  have hn : (k : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (k + 1).succ_ne_zero
  have ha := congrArg (Nat.cast (R := ℂ)) ha'
  have hb := congrArg (Nat.cast (R := ℂ)) hb'
  push_cast at ha hb ⊢
  field_simp
  linear_combination 8 * (hb - ha)

/-- A matrix that vanishes where the phases of `T` differ commutes with `T`. -/
theorem commute_tMatrix_of_apply {k : ℕ} {Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (h : ∀ a b, Z a b ≠ 0 → tMatrix k a a = tMatrix k b b) :
    Z * tMatrix k = tMatrix k * Z := by
  ext a b
  by_cases hz : Z a b = 0
  · simp [tMatrix, hz]
  · have := h a b hz
    simp only [tMatrix, Matrix.diagonal_apply_eq, Matrix.mul_diagonal, Matrix.diagonal_mul] at *
    rw [this, mul_comm]

/-- The matrix of type `D₄` commutes with `S` at level 4. -/
theorem dSeriesMatrix_level_four_mul_sMatrix :
    dSeriesMatrix 4 * sMatrix 4 = sMatrix 4 * dSeriesMatrix 4 := by
  rw [dSeriesMatrix_level_four, sMatrix_level_four]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> ring

/-- The matrix of type `D₄` commutes with `T` at level 4. -/
theorem dSeriesMatrix_level_four_mul_tMatrix :
    dSeriesMatrix 4 * tMatrix 4 = tMatrix 4 * dSeriesMatrix 4 := by
  refine commute_tMatrix_of_apply fun a b hab => ?_
  rw [dSeriesMatrix_level_four] at hab
  fin_cases a <;> fin_cases b <;>
    first | exact tMatrix_eq_of_sq_mod (by decide) | simp at hab

/-- The matrix of type `D₄` is a modular invariant at level 4. -/
theorem isModularInvariant_dSeriesMatrix_level_four :
    IsModularInvariant 4 (dSeriesMatrix 4) where
  exists_natCast a b := by
    simp only [dSeriesMatrix, Matrix.of_apply]
    split_ifs <;> first
      | (refine ⟨0, ?_⟩; norm_num; done) | (refine ⟨1, ?_⟩; norm_num; done)
      | (refine ⟨2, ?_⟩; norm_num)
  vacuum := by simp [dSeriesMatrix_level_four]
  mul_sMatrix := dSeriesMatrix_level_four_mul_sMatrix
  mul_tMatrix := dSeriesMatrix_level_four_mul_tMatrix

/-- A matrix with a negative entry that keeps the other three laws is no modular invariant. -/
theorem not_isModularInvariant_negative :
    let Z := 2 • dSeriesMatrix 4 - 1
    Z 0 0 = 1 ∧ Z * sMatrix 4 = sMatrix 4 * Z ∧ Z * tMatrix 4 = tMatrix 4 * Z ∧
      ¬ IsModularInvariant 4 Z := by
  intro Z
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · norm_num [Z, dSeriesMatrix_level_four]
  · simp only [Z, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      dSeriesMatrix_level_four_mul_sMatrix]
  · simp only [Z, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      dSeriesMatrix_level_four_mul_tMatrix]
  · obtain ⟨m, hm⟩ := h.exists_natCast 1 1
    have h1 : Z 1 1 = -1 := by norm_num [Z, dSeriesMatrix_level_four]
    rw [h1] at hm
    have := congrArg Complex.re hm
    simp at this
    have := m.cast_nonneg (α := ℝ)
    linarith

/-- Twice the identity keeps three laws and has two vacua. -/
theorem not_isModularInvariant_two_smul_one :
    let Z : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • 1
    (∀ a b, ∃ m : ℕ, Z a b = m) ∧ Z * sMatrix 2 = sMatrix 2 * Z ∧
      Z * tMatrix 2 = tMatrix 2 * Z ∧ ¬ IsModularInvariant 2 Z := by
  intro Z
  refine ⟨fun a b => ?_, by simp [Z], by simp [Z], fun h => ?_⟩
  · by_cases hab : a = b
    · exact ⟨2, by simp [Z, hab]⟩
    · exact ⟨0, by simp [Z, hab]⟩
  · simpa [Z] using h.vacuum

/-- The projection on the vacuum keeps three laws and does not commute with `S`. -/
theorem not_isModularInvariant_vacuum_projection :
    let Z : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    (∀ a b, ∃ m : ℕ, Z a b = m) ∧ Z 0 0 = 1 ∧ Z * tMatrix 2 = tMatrix 2 * Z ∧
      ¬ IsModularInvariant 2 Z := by
  intro Z
  refine ⟨fun a b => ?_, by simp [Z], ?_, fun h => ?_⟩
  · fin_cases a <;> fin_cases b <;>
      first | (refine ⟨1, ?_⟩; simp [Z]; done) | (refine ⟨0, ?_⟩; simp [Z])
  · refine commute_tMatrix_of_apply fun a b hab => ?_
    fin_cases a <;> fin_cases b <;> first | rfl | simp [Z] at hab
  · have h01 := congrFun (congrFun h.mul_sMatrix 0) 1
    rw [sMatrix_level_two] at h01
    simp [Z, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- A matrix that commutes with `S` and pairs labels with different phases is no modular
invariant. -/
theorem not_isModularInvariant_phases :
    let Z : Matrix (Fin 5) (Fin 5) ℂ :=
      !![1, 0, 1, 0, 1; 0, 0, 0, 0, 0; 1, 0, 0, 0, 1; 0, 0, 0, 0, 0; 1, 0, 1, 0, 1]
    (∀ a b, ∃ m : ℕ, Z a b = m) ∧ Z 0 0 = 1 ∧ Z * sMatrix 4 = sMatrix 4 * Z ∧
      ¬ IsModularInvariant 4 Z := by
  intro Z
  refine ⟨fun a b => ?_, by simp [Z], ?_, fun h => ?_⟩
  · fin_cases a <;> fin_cases b <;>
      first | (refine ⟨1, ?_⟩; simp [Z]; done) | (refine ⟨0, ?_⟩; simp [Z])
  · rw [sMatrix_level_four]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_five] <;> ring
  · have h02 := congrFun (congrFun h.mul_tMatrix 0) 2
    have hz : Z 0 2 = 1 := rfl
    simp [tMatrix, hz] at h02
    norm_num at h02
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h02
    have him := congrArg Complex.im hj
    simp at him
    have hj3 : (3 * j : ℤ) = 1 := by
      have : (3 * j : ℝ) = 1 := by
        field_simp at him
        linarith [him]
      exact_mod_cast this
    omega

/-- A negative entry is rejected. -/
theorem not_isModularInvariant_two_smul_sub_one :
    ¬ IsModularInvariant 4 ((2 : ℕ) • doubleBlock - 1) := by
  have h := not_isModularInvariant_negative.2.2.2
  rwa [dSeriesMatrix_level_four] at h

/-- Two vacua are rejected. -/
theorem not_isModularInvariant_two_vacua :
    ¬ IsModularInvariant 2 ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :=
  not_isModularInvariant_two_smul_one.2.2.2

/-- The projection on the vacuum is rejected. -/
theorem not_isModularInvariant_projection :
    ¬ IsModularInvariant 2 !![1, 0, 0; 0, 0, 0; 0, 0, 0] :=
  not_isModularInvariant_vacuum_projection.2.2.2

/-- A pairing of labels with different phases is rejected. -/
theorem not_isModularInvariant_crossBlock : ¬ IsModularInvariant 4 crossBlock :=
  not_isModularInvariant_phases.2.2.2

/-- At the odd level 1 the formula of type D gives no modular invariant. -/
theorem not_isModularInvariant_dSeriesMatrix_level_one :
    ¬ IsModularInvariant 1 (dSeriesMatrix 1) := by
  intro h
  have h00 := congrFun (congrFun h.mul_sMatrix 1) 1
  rw [sMatrix_level_one] at h00
  norm_num [dSeriesMatrix, Nat.even_iff, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- The indicator of a set of labels adds up to its number of elements. -/
theorem sum_labelVector {k : ℕ} {J : Finset ℕ} (hJ : J ⊆ Finset.range (k + 1)) :
    ∑ a, labelVector k J a = J.card := by
  simp only [labelVector]
  rw [Fin.sum_univ_eq_sum_range fun a => if a ∈ J then (1 : ℂ) else 0, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hJ]
  simp

/-- The product of the indicators of two sets of labels with matching phases commutes with `T`. -/
theorem commute_vecMulVec_tMatrix {k : ℕ} {J K : Finset ℕ}
    (h : ∀ a ∈ J, ∀ b ∈ K, (a + 1) ^ 2 % (4 * (k + 2)) = (b + 1) ^ 2 % (4 * (k + 2))) :
    Commute (Matrix.vecMulVec (labelVector k J) (labelVector k K)) (tMatrix k) := by
  refine commute_tMatrix_of_apply fun a b hab => ?_
  simp only [Matrix.vecMulVec_apply, labelVector, ne_eq, mul_eq_zero, ite_eq_right_iff,
    one_ne_zero, imp_false, not_or, not_not] at hab
  exact tMatrix_eq_of_sq_mod (h _ hab.1 _ hab.2)

/-- The exceptional matrix of type `E₆` commutes with `T`. -/
theorem exceptionalE6_mul_tMatrix : exceptionalE6 * tMatrix 10 = tMatrix 10 * exceptionalE6 :=
  (((commute_vecMulVec_tMatrix (by decide)).add_left (commute_vecMulVec_tMatrix (by decide))
    ).add_left (commute_vecMulVec_tMatrix (by decide))).eq

/-- The exceptional matrix of type `E₇` commutes with `T`. -/
theorem exceptionalE7_mul_tMatrix : exceptionalE7 * tMatrix 16 = tMatrix 16 * exceptionalE7 :=
  ((((((commute_vecMulVec_tMatrix (by decide)).add_left (commute_vecMulVec_tMatrix (by decide))
    ).add_left (commute_vecMulVec_tMatrix (by decide))).add_left
      (commute_vecMulVec_tMatrix (by decide))).add_left
        (commute_vecMulVec_tMatrix (by decide))).add_left
          (commute_vecMulVec_tMatrix (by decide))).eq

/-- The exceptional matrix of type `E₈` commutes with `T`. -/
theorem exceptionalE8_mul_tMatrix : exceptionalE8 * tMatrix 28 = tMatrix 28 * exceptionalE8 :=
  ((commute_vecMulVec_tMatrix (by decide)).add_left
    (commute_vecMulVec_tMatrix (by decide))).eq

/-- The exceptional matrix of type `E₆` is a modular invariant at level `10`. -/
theorem exceptionalE6_isModularInvariant : IsModularInvariant 10 exceptionalE6 := by
  have h : exceptionalE6 =
      ModularInvariant.SlTwo.toMatrix 10 ModularInvariant.SlTwo.candE6 := by
    ext a b
    simp only [ModularInvariant.SlTwo.toMatrix, ModularInvariant.SlTwo.candE6, exceptionalE6,
      labelVector, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      ModularInvariant.SlTwo.ite_mem_mul_ite_mem, Int.cast_add]
    simp [Finset.image_insert, Finset.image_singleton]
  have hz := ModularInvariant.SlTwo.isInvariant_candE6
  refine ⟨fun a b => ?_, ?_, ?_, exceptionalE6_mul_tMatrix⟩
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hz.nonneg (a + 1) (b + 1))
    exact ⟨m, by simp [h, ModularInvariant.SlTwo.toMatrix, hm]⟩
  · simp [h, ModularInvariant.SlTwo.toMatrix, hz.vacuum]
  · rw [h]
    exact (ModularInvariant.SlTwo.toMatrix_commute_sine hz _).eq

/-- The exceptional matrix of type `E₇` is a modular invariant at level `16`. -/
theorem exceptionalE7_isModularInvariant : IsModularInvariant 16 exceptionalE7 := by
  have h : exceptionalE7 =
      ModularInvariant.SlTwo.toMatrix 16 ModularInvariant.SlTwo.candE7 := by
    ext a b
    simp only [ModularInvariant.SlTwo.toMatrix, ModularInvariant.SlTwo.candE7, exceptionalE7,
      labelVector, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      ModularInvariant.SlTwo.ite_mem_mul_ite_mem, Int.cast_add]
    simp [Finset.image_insert, Finset.image_singleton]
  have hz := ModularInvariant.SlTwo.isInvariant_candE7
  refine ⟨fun a b => ?_, ?_, ?_, exceptionalE7_mul_tMatrix⟩
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hz.nonneg (a + 1) (b + 1))
    exact ⟨m, by simp [h, ModularInvariant.SlTwo.toMatrix, hm]⟩
  · simp [h, ModularInvariant.SlTwo.toMatrix, hz.vacuum]
  · rw [h]
    exact (ModularInvariant.SlTwo.toMatrix_commute_sine hz _).eq

/-- The exceptional matrix of type `E₈` is a modular invariant at level `28`. -/
theorem exceptionalE8_isModularInvariant : IsModularInvariant 28 exceptionalE8 := by
  have h : exceptionalE8 =
      ModularInvariant.SlTwo.toMatrix 28 ModularInvariant.SlTwo.candE8 := by
    ext a b
    simp only [ModularInvariant.SlTwo.toMatrix, ModularInvariant.SlTwo.candE8, exceptionalE8,
      labelVector, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      ModularInvariant.SlTwo.ite_mem_mul_ite_mem, Int.cast_add]
    simp [Finset.image_insert, Finset.image_singleton]
  have hz := ModularInvariant.SlTwo.isInvariant_candE8
  refine ⟨fun a b => ?_, ?_, ?_, exceptionalE8_mul_tMatrix⟩
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hz.nonneg (a + 1) (b + 1))
    exact ⟨m, by simp [h, ModularInvariant.SlTwo.toMatrix, hm]⟩
  · simp [h, ModularInvariant.SlTwo.toMatrix, hz.vacuum]
  · rw [h]
    exact (ModularInvariant.SlTwo.toMatrix_commute_sine hz _).eq

/-- The exceptional matrix of type `E₆` commutes with `S`. -/
theorem exceptionalE6_mul_sMatrix : exceptionalE6 * sMatrix 10 = sMatrix 10 * exceptionalE6 :=
  exceptionalE6_isModularInvariant.mul_sMatrix

/-- The exceptional matrix of type `E₇` commutes with `S`. -/
theorem exceptionalE7_mul_sMatrix : exceptionalE7 * sMatrix 16 = sMatrix 16 * exceptionalE7 :=
  exceptionalE7_isModularInvariant.mul_sMatrix

/-- The exceptional matrix of type `E₈` commutes with `S`. -/
theorem exceptionalE8_mul_sMatrix : exceptionalE8 * sMatrix 28 = sMatrix 28 * exceptionalE8 :=
  exceptionalE8_isModularInvariant.mul_sMatrix

/-- The square of the block `{0, 6}` alone commutes with `T` and not with `S` at level `10`. -/
theorem not_commute_sMatrix_vacuumBlock :
    let Z := Matrix.vecMulVec (labelVector 10 {0, 6}) (labelVector 10 {0, 6})
    Commute Z (tMatrix 10) ∧ ¬ Commute Z (sMatrix 10) := by
  intro Z
  refine ⟨commute_vecMulVec_tMatrix (by decide), fun h => ?_⟩
  have h03 := congrFun (congrFun h.eq 0) 3
  have hs : Real.sin (π * 28 / 12) = Real.sqrt 3 / 2 := by
    rw [show π * 28 / 12 = π / 3 + 2 * π by ring, Real.sin_add_two_pi, Real.sin_pi_div_three]
  have ht : Real.sin (π * 4 / 12) = Real.sqrt 3 / 2 := by
    rw [show π * 4 / 12 = π / 3 by ring, Real.sin_pi_div_three]
  simp only [Z, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply, labelVector,
    Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sMatrix, Matrix.of_apply] at h03
  norm_num [hs, ht] at h03

/-- Entries of the matrix of type `E₆`. -/
theorem exceptionalE6_values :
    exceptionalE6 0 0 = 1 ∧ exceptionalE6 0 6 = 1 ∧ exceptionalE6 3 7 = 1 ∧
      exceptionalE6 4 10 = 1 ∧ exceptionalE6 10 10 = 1 ∧ exceptionalE6 0 10 = 0 ∧
      exceptionalE6 3 4 = 0 ∧ exceptionalE6 1 1 = 0 := by
  norm_num [exceptionalE6, labelVector, Matrix.vecMulVec_apply]

/-- The entries of the matrix of type `E₆` add up to `12`. -/
theorem exceptionalE6_total : ∑ a, ∑ b, exceptionalE6 a b = 12 := by
  simp only [exceptionalE6, Matrix.add_apply, Matrix.vecMulVec_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_labelVector (J := {0, 6}) (by decide),
    sum_labelVector (J := {3, 7}) (by decide),
    sum_labelVector (J := {4, 10}) (by decide)]
  norm_num

/-- Entries of the matrix of type `E₇`. -/
theorem exceptionalE7_values :
    exceptionalE7 0 16 = 1 ∧ exceptionalE7 4 12 = 1 ∧ exceptionalE7 6 10 = 1 ∧
      exceptionalE7 8 8 = 1 ∧ exceptionalE7 2 8 = 1 ∧ exceptionalE7 8 14 = 1 ∧
      exceptionalE7 2 2 = 0 ∧ exceptionalE7 2 14 = 0 ∧ exceptionalE7 0 8 = 0 := by
  norm_num [exceptionalE7, labelVector, Matrix.vecMulVec_apply]

/-- The entries of the matrix of type `E₇` add up to `17`. -/
theorem exceptionalE7_total : ∑ a, ∑ b, exceptionalE7 a b = 17 := by
  simp only [exceptionalE7, Matrix.add_apply, Matrix.vecMulVec_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_labelVector (J := {0, 16}) (by decide),
    sum_labelVector (J := {4, 12}) (by decide),
    sum_labelVector (J := {6, 10}) (by decide),
    sum_labelVector (J := {8}) (by decide),
    sum_labelVector (J := {2, 14}) (by decide)]
  norm_num

/-- Entries of the matrix of type `E₈`. -/
theorem exceptionalE8_values :
    exceptionalE8 0 0 = 1 ∧ exceptionalE8 0 10 = 1 ∧ exceptionalE8 18 28 = 1 ∧
      exceptionalE8 6 12 = 1 ∧ exceptionalE8 16 22 = 1 ∧ exceptionalE8 0 6 = 0 ∧
      exceptionalE8 1 1 = 0 := by
  norm_num [exceptionalE8, labelVector, Matrix.vecMulVec_apply]

/-- The entries of the matrix of type `E₈` add up to `32`. -/
theorem exceptionalE8_total : ∑ a, ∑ b, exceptionalE8 a b = 32 := by
  simp only [exceptionalE8, Matrix.add_apply, Matrix.vecMulVec_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_labelVector (J := {0, 10, 18, 28}) (by decide),
    sum_labelVector (J := {6, 12, 16, 22}) (by decide)]
  norm_num

end

end AffineSl2
