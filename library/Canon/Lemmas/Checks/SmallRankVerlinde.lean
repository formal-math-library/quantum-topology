/-
The fusion rules of small rank and the modular data of their categories.
-/
import Canon.FusionRules.SmallRank
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The modular data of the fusion rules of small rank

Rowell, Stong and Wang list with each table of fusion rules the S-matrix and the twists of a modular
category with these rules.  The table is recovered from the S-matrix by the Verlinde formula, and
together with the twists it gives the S-matrix back.

## Main definition and results

* `Checks.SmallRank.IsModularDatum`: the Verlinde formula and the balancing equation.
* `Checks.SmallRank.isModularDatum_a15Half`, `Checks.SmallRank.isModularDatum_a17Half`,
  `Checks.SmallRank.isModularDatum_fibFib`: the tables have the listed matrices and twists.
-/

open FusionRules Matrix Complex

noncomputable section

namespace Checks.SmallRank

/-- The matrix `S` and the twists `θ` are those of a modular category with the fusion rules `N`, in
which every label is self-dual and `S` is real. -/
structure IsModularDatum {n : ℕ} (N : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (θ : Fin (n + 1) → ℂ) : Prop where
  verlinde : ∀ i j l, (N i j l : ℝ) = ∑ m, S i m * S j m * S l m / S 0 m
  balancing : ∀ i j, θ i * θ j * S i j = ∑ k, N i j k * θ k * S 0 k

/-- The columns of the S-matrix are characters of the fusion rules: this and the orthogonality of
the rows give the Verlinde formula. -/
theorem isModularDatum {n : ℕ} {N : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {θ : Fin (n + 1) → ℂ} {D : ℝ} (hD : D ≠ 0)
    (h0 : ∀ m, S 0 m ≠ 0) (hS : ∀ i j, ∑ m, S i m * S j m = if i = j then D ^ 2 else 0)
    (hN : ∀ i j m, S i m * S j m = S 0 m * ∑ k, N i j k * S k m)
    (hθ : ∀ i j, θ i * θ j * S i j = ∑ k, N i j k * θ k * S 0 k) :
    IsModularDatum N (D⁻¹ • S) θ := by
  refine ⟨fun i j l => ?_, fun i j => ?_⟩
  · have h1 : ∀ m, (D⁻¹ • S) i m * (D⁻¹ • S) j m * (D⁻¹ • S) l m / (D⁻¹ • S) 0 m =
        ∑ k, (D ^ 2)⁻¹ * (N i j k * (S k m * S l m)) := fun m => by
      have h2 : ∑ k, (N i j k : ℝ) * (S k m * S l m) = (∑ k, N i j k * S k m) * S l m := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h3 := h0 m
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, h2]
      field_simp
      linear_combination S l m * hN i j m
    rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hS]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    field_simp
  · have h1 : ∀ i j, ((D⁻¹ • S) i j : ℂ) = (D : ℂ)⁻¹ * S i j := fun i j => by
      simp
    rw [h1, mul_left_comm, hθ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [h1]; ring

/-- Twice the cosine of `π / 7` is a root of `d³ - d² - 2d + 1`. -/
theorem two_cos_pi_div_seven : (2 * Real.cos (Real.pi / 7)) ^ 3 =
    (2 * Real.cos (Real.pi / 7)) ^ 2 + 2 * (2 * Real.cos (Real.pi / 7)) - 1 := by
  set c := Real.cos (Real.pi / 7) with hc
  have h3 : Real.cos (3 * (Real.pi / 7)) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul _
  have h4 : Real.cos (4 * (Real.pi / 7)) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
    rw [show (4 : ℝ) * (Real.pi / 7) = 2 * (2 * (Real.pi / 7)) by ring, Real.cos_two_mul,
      Real.cos_two_mul]
  have h34 : Real.cos (4 * (Real.pi / 7)) = -Real.cos (3 * (Real.pi / 7)) := by
    rw [← Real.cos_pi_sub]
    congr 1
    ring
  have hpos : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hfac : (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by
    rw [h3, h4] at h34
    linear_combination h34
  linear_combination (mul_eq_zero.1 hfac).resolve_left (by linarith)

/-- Twice the cosine of `π / 9` is a root of `d³ - 3 d - 1`. -/
theorem two_cos_pi_div_nine :
    (2 * Real.cos (Real.pi / 9)) ^ 3 = 3 * (2 * Real.cos (Real.pi / 9)) + 1 := by
  have h := Real.cos_three_mul (Real.pi / 9)
  rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three] at h
  linear_combination (-2) * h

/-- Twice the cosine of an angle below `π / 3` exceeds one. -/
theorem one_lt_two_cos {x : ℝ} (h0 : 0 ≤ x) (h : x < Real.pi / 3) : 1 < 2 * Real.cos x := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h
  rw [Real.cos_pi_div_three] at this
  linarith

/-- Twice the cosine of `π / n` in terms of a root of unity of the odd order `n = 2 k + 1`. -/
theorem two_cos_eq (k : ℕ) {n : ℝ} (hn : n = 2 * k + 1) : ((2 * Real.cos (Real.pi / n) : ℝ) : ℂ) =
    -(exp (2 * Real.pi * I / n) ^ k + exp (2 * Real.pi * I / n) ^ (k + 1)) := by
  have h0 : (n : ℂ) ≠ 0 := by
    rw [hn]
    exact_mod_cast (2 * k).succ_ne_zero
  have hn' : (n : ℂ) = 2 * k + 1 := by
    rw [hn]
    push_cast
    ring
  have e1 : exp (2 * Real.pi * I / n) ^ k = -exp (-(Real.pi / n) * I) := by
    rw [← exp_nat_mul, ← exp_add_pi_mul_I]
    congr 1
    field_simp
    linear_combination -hn'
  have e2 : exp (2 * Real.pi * I / n) ^ (k + 1) = -exp (Real.pi / n * I) := by
    rw [← exp_nat_mul, ← exp_add_pi_mul_I]
    congr 1
    push_cast
    field_simp
    linear_combination -hn'
  rw [e1, e2]
  push_cast
  rw [Complex.two_cos]
  ring

/-- The powers of a primitive root of unity add up to zero. -/
theorem sum_pow_exp {n : ℕ} (hn : 1 < n) :
    ∑ i ∈ Finset.range n, exp (2 * Real.pi * I / n) ^ i = 0 :=
  (Complex.isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero hn

/-- **The category `(A₁, 5)_{1/2}`.**  The table `a15Half` has the S-matrix and the twists of the
modular category of this name. -/
theorem isModularDatum_a15Half : let d := 2 * Real.cos (Real.pi / 7)
    IsModularDatum a15Half ((Real.sqrt 7 / (2 * Real.sin (Real.pi / 7)))⁻¹ •
        !![1, d, d ^ 2 - 1; d, -d ^ 2 + 1, 1; d ^ 2 - 1, 1, -d])
      ![1, exp (2 * Real.pi * I / 7), exp (10 * Real.pi * I / 7)] := by
  intro d
  have hd : d ^ 3 = d ^ 2 + 2 * d - 1 := two_cos_pi_div_seven
  have hs : 0 < Real.sin (Real.pi / 7) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have hD : (Real.sqrt 7 / (2 * Real.sin (Real.pi / 7))) ^ 2 = 2 * d ^ 2 + d + 1 := by
    have h1 : (2 * Real.sin (Real.pi / 7)) ^ 2 = 4 - d ^ 2 := by
      simp only [d]
      linear_combination 4 * Real.sin_sq_add_cos_sq (Real.pi / 7)
    rw [div_pow, Real.sq_sqrt (by norm_num), div_eq_iff (by positivity), h1]
    linear_combination (2 * d + 3) * hd
  have h1 : 1 < d := one_lt_two_cos (by positivity) (by linarith [Real.pi_pos])
  refine isModularDatum (by positivity) (fun m => ?_) (fun i j => ?_) (fun i j m => ?_)
    fun i j => ?_
  · fin_cases m <;> simp <;> nlinarith
  · rw [hD]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> grind
  · fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_three, a15Half] <;> grind
  · have h2 := two_cos_eq 3 (n := 7) (by norm_num)
    have h6 := sum_pow_exp (n := 7) (by norm_num)
    have h5 : exp (10 * Real.pi * I / 7) = exp (2 * Real.pi * I / 7) ^ 5 := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h5]
    change (d : ℂ) = _ at h2
    push_cast at h2 h6
    generalize exp (2 * Real.pi * I / 7) = ζ at *
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h6
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, a15Half, h2] <;> grind

/-- **The category `(A₁, 7)_{1/2}`.**  The table `a17Half` has the S-matrix and the twists of the
modular category of this name. -/
theorem isModularDatum_a17Half : let d := 2 * Real.cos (Real.pi / 9)
    IsModularDatum a17Half ((3 / (2 * Real.sin (Real.pi / 9)))⁻¹ •
        !![1, d, d ^ 2 - 1, d + 1; d, -d - 1, d ^ 2 - 1, -1;
          d ^ 2 - 1, d ^ 2 - 1, 0, -d ^ 2 + 1; d + 1, -1, -d ^ 2 + 1, d])
      ![1, exp (2 * Real.pi * I / 3), exp (4 * Real.pi * I / 9), exp (4 * Real.pi * I / 3)] := by
  intro d
  have hd : d ^ 3 = 3 * d + 1 := two_cos_pi_div_nine
  have hs : 0 < Real.sin (Real.pi / 9) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have hD : (3 / (2 * Real.sin (Real.pi / 9))) ^ 2 = 3 * d ^ 2 + 3 * d + 3 := by
    have h1 : (2 * Real.sin (Real.pi / 9)) ^ 2 = 4 - d ^ 2 := by
      simp only [d]
      linear_combination 4 * Real.sin_sq_add_cos_sq (Real.pi / 9)
    rw [div_pow, div_eq_iff (by positivity), h1]
    linear_combination (3 * d + 3) * hd
  have h1 : 1 < d := one_lt_two_cos (by positivity) (by linarith [Real.pi_pos])
  refine isModularDatum (by positivity) (fun m => ?_) (fun i j => ?_) (fun i j m => ?_)
    fun i j => ?_
  · fin_cases m <;> simp <;> nlinarith
  · rw [hD]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> grind
  · fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_four, a17Half] <;> grind
  · have h2 := two_cos_eq 4 (n := 9) (by norm_num)
    have h6 := sum_pow_exp (n := 3) (by norm_num)
    have h3 : exp (2 * Real.pi * I / 3) = exp (2 * Real.pi * I / 9) ^ 3 := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    have h4 : exp (4 * Real.pi * I / 9) = exp (2 * Real.pi * I / 9) ^ 2 := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    have h5 : exp (4 * Real.pi * I / 3) = exp (2 * Real.pi * I / 9) ^ 6 := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    change (d : ℂ) = _ at h2
    push_cast at h2 h6
    rw [h3] at h6
    rw [h3, h4, h5]
    generalize exp (2 * Real.pi * I / 9) = ζ at *
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h6
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, a17Half, h2] <;> grind

/-- The twists of the Fibonacci category and of its complex conjugate. -/
theorem sq_eq_of_twist {a : ℂ}
    (ha : a = exp (4 * Real.pi * I / 5) ∨ a = exp (-(4 * Real.pi * I / 5))) :
    a ^ 2 = -(Real.goldenRatio * a + 1) := by
  have h1 : 2 * Real.cos (4 * Real.pi / 5) = -Real.goldenRatio := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five, Real.goldenRatio]
    ring
  have h2 : exp (4 * Real.pi * I / 5) + exp (-(4 * Real.pi * I / 5)) = -Real.goldenRatio := by
    rw [← ofReal_neg, ← h1]
    push_cast
    rw [Complex.two_cos]
    congr 2 <;> ring
  have h3 : exp (4 * Real.pi * I / 5) * exp (-(4 * Real.pi * I / 5)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rcases ha with rfl | rfl
  · linear_combination exp (4 * Real.pi * I / 5) * h2 - h3
  · linear_combination exp (-(4 * Real.pi * I / 5)) * h2 - h3

/-- **The product of two Fibonacci categories.**  The table `fibFib` has the S-matrix of the product
and the twists of the products of the Fibonacci category and its complex conjugate. -/
theorem isModularDatum_fibFib {a b : ℂ}
    (ha : a = exp (4 * Real.pi * I / 5) ∨ a = exp (-(4 * Real.pi * I / 5)))
    (hb : b = exp (4 * Real.pi * I / 5) ∨ b = exp (-(4 * Real.pi * I / 5))) :
    let φ := Real.goldenRatio
    IsModularDatum fibFib ((2 + φ)⁻¹ • !![1, φ, φ, φ ^ 2; φ, -1, φ ^ 2, -φ; φ, φ ^ 2, -1, -φ;
      φ ^ 2, -φ, -φ, 1]) ![1, a, b, a * b] := by
  intro φ
  have hφ : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have h0 : 0 < φ := Real.goldenRatio_pos
  have ha' := sq_eq_of_twist ha
  have hb' := sq_eq_of_twist hb
  refine isModularDatum (by positivity) (fun m => ?_) (fun i j => ?_) (fun i j m => ?_)
    fun i j => ?_
  · fin_cases m <;> simp <;> positivity
  · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> grind
  · fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_four, fibFib] <;> grind
  · have hφ' : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast hφ
    change a ^ 2 = -(φ * a + 1) at ha'
    change b ^ 2 = -(φ * b + 1) at hb'
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, fibFib] <;> grind

end Checks.SmallRank
