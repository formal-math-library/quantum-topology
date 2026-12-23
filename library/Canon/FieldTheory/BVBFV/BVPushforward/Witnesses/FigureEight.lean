/-
The two-loop term of a formal Gaussian integral, and its value for the figure-eight knot.
-/
import Canon.Lemmas.Links3.Algebra.FormalGaussian
import Canon.Published3.Algebra.FormalGaussianIntegral
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The two-loop invariant of an ideal triangulation

The perturbative invariants of an ideally triangulated knot complement are formal Gaussian integrals
for a complex quadratic form.  The first one is a sum over the connected graphs with two loops.  For
the figure-eight knot, with two tetrahedra of the shape `w = exp (π i / 3)`, it is `11 i / (72 √3)`.

## Main results

* `formalGaussianIntegral_twoLoopIntegrand`: the sum over graphs.
* `formalGaussianIntegral_figureEight`: the two-loop invariant of the figure-eight knot.
-/

open MvPolynomial

noncomputable section

namespace Supplements.FigureEight

section Graphs

variable {F : Type*} [Field F] [CharZero F] {ι : Type*} [Fintype ι] {P : Matrix ι ι F}

open Published3 (formalGaussianIntegral)

/-- **Wick's recursion** for the moments of two variables. -/
theorem formalGaussianIntegral_X_pow (hP : P.IsSymm) (i j : ι) (m n : ℕ) :
    formalGaussianIntegral P (X i ^ (m + 1) * X j ^ n) =
      m * P i i * formalGaussianIntegral P (X i ^ (m - 1) * X j ^ n) +
        n * P i j * formalGaussianIntegral P (X i ^ m * X j ^ (n - 1)) := by
  classical
  have hd (i k : ι) (m : ℕ) : pderiv k (X i ^ m : MvPolynomial ι F) =
      if k = i then (m : F) • X i ^ (m - 1) else 0 := by
    rw [pderiv_pow, pderiv_X, Pi.single_apply]
    split_ifs <;> simp_all [Algebra.smul_def]
  have h (k : ι) : P i k • pderiv k (X i ^ m * X j ^ n : MvPolynomial ι F) =
      (if k = i then (m * P i k) • (X i ^ (m - 1) * X j ^ n) else 0) +
        if k = j then (n * P i k) • (X i ^ m * X j ^ (n - 1)) else 0 := by
    rw [Derivation.leibniz, hd, hd]
    split_ifs <;> simp [Algebra.smul_def] <;> ring
  rw [pow_succ', mul_assoc]
  refine (Published3.Links.FormalGaussian.gaussianAverage_X_mul _ hP i _).trans ?_
  refine (congrArg (formalGaussianIntegral P) (Finset.sum_congr rfl fun k _ => h k)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The moments of two variables that occur at two loops. -/
theorem formalGaussianIntegral_moments (hP : P.IsSymm) (i j : ι) :
    formalGaussianIntegral P (X i * X j) = P i j ∧
      formalGaussianIntegral P (X i * X j ^ 3) = 3 * P i j * P j j ∧
      formalGaussianIntegral P (X i ^ 3 * X j ^ 3) =
        9 * P i i * P i j * P j j + 6 * P i j ^ 3 := by
  have h00 : formalGaussianIntegral P (X i ^ 0 * X j ^ 0) = 1 := by
    rw [pow_zero, pow_zero, one_mul]
    exact (Published3.Links.FormalGaussian.gaussianAverage_eq_sum _ (N := 1) (by simp)).trans
      (by simp)
  rw [pow_zero, pow_zero, mul_one] at h00
  have h (i j : ι) := formalGaussianIntegral_X_pow hP i j
  have h11 (i j : ι) : formalGaussianIntegral P (X i * X j) = P i j := by
    simpa [h00] using h i j 0 1
  have h2 (i : ι) : formalGaussianIntegral P (X i ^ 2) = P i i := by simpa [h00] using h i i 1 0
  have h13 (i j : ι) : formalGaussianIntegral P (X i * X j ^ 3) = 3 * P i j * P j j := by
    simpa [h2] using h i j 0 3
  have h22 : formalGaussianIntegral P (X i ^ 2 * X j ^ 2) = P i i * P j j + 2 * P i j ^ 2 := by
    have := h i j 1 2
    simp [h2, h11] at this
    linear_combination this
  refine ⟨h11 i j, h13 i j, ?_⟩
  have := h i j 2 3
  simp [h13, h22] at this
  linear_combination this

/-- The coefficient of `ħ` in an integrand with vertices of the valences `1` to `4` at each
variable: linear and cubic ones twice, quadratic, quartic and constant ones once. -/
def twoLoopIntegrand (Γ : ℕ → ι → F) (c : F) : MvPolynomial ι F :=
  C (1 / 2) * (∑ i, (C (Γ 1 i) * X i + C (Γ 3 i / 6) * X i ^ 3)) ^ 2 +
    ∑ i, (C (Γ 2 i / 2) * X i ^ 2 + C (Γ 4 i / 24) * X i ^ 4) + C c

/-- **The sum over the graphs with two loops.** -/
theorem formalGaussianIntegral_twoLoopIntegrand (hP : P.IsSymm) (Γ : ℕ → ι → F) (c : F) :
    formalGaussianIntegral P (twoLoopIntegrand Γ c) =
      ∑ i, ∑ j, (Γ 1 i * P i j * Γ 1 j / 2 + Γ 1 i * P i j * Γ 3 j * P j j / 2 +
        P i i * Γ 3 i * P i j * Γ 3 j * P j j / 8 + Γ 3 i * P i j ^ 3 * Γ 3 j / 12) +
      ∑ i, (Γ 2 i * P i i / 2 + Γ 4 i * P i i ^ 2 / 8) + c := by
  set G := formalGaussianIntegral P with hG
  have hC (a : F) (p : MvPolynomial ι F) : G (C a * p) = a * G p := by
    rw [C_mul', map_smul, smul_eq_mul]
  have h1 : G 1 = 1 :=
    (Published3.Links.FormalGaussian.gaussianAverage_eq_sum _ (N := 1) (by simp)).trans (by simp)
  have hm := formalGaussianIntegral_moments hP
  have h2 (i : ι) : G (X i ^ 2) = P i i := by rw [pow_two]; exact (hm i i).1
  have h4 (i : ι) : G (X i ^ 4) = 3 * P i i ^ 2 := by
    rw [pow_succ']
    exact ((hm i i).2.1).trans (by ring)
  have hij (i j : ι) : G ((C (Γ 1 i) * X i + C (Γ 3 i / 6) * X i ^ 3) *
      (C (Γ 1 j) * X j + C (Γ 3 j / 6) * X j ^ 3)) = Γ 1 i * Γ 1 j * P i j +
        (Γ 1 i * Γ 3 j * P i j * P j j + Γ 1 j * Γ 3 i * P j i * P i i) / 2 +
          Γ 3 i * Γ 3 j / 36 * (9 * P i i * P i j * P j j + 6 * P i j ^ 3) := by
    have h : (C (Γ 1 i) * X i + C (Γ 3 i / 6) * X i ^ 3) *
        (C (Γ 1 j) * X j + C (Γ 3 j / 6) * X j ^ 3) = C (Γ 1 i * Γ 1 j) * (X i * X j) +
          C (Γ 1 i * (Γ 3 j / 6)) * (X i * X j ^ 3) + C (Γ 1 j * (Γ 3 i / 6)) * (X j * X i ^ 3) +
            C (Γ 3 i / 6 * (Γ 3 j / 6)) * (X i ^ 3 * X j ^ 3) := by
      simp only [map_mul]
      ring
    rw [h, map_add, map_add, map_add, hC, hC, hC, hC, (hm i j).1, (hm i j).2.1, (hm j i).2.1,
      (hm i j).2.2]
    ring
  rw [twoLoopIntegrand, map_add, map_add, hC, pow_two, Finset.sum_mul_sum]
  simp only [map_sum, hij, map_add, hC, h2, h4]
  rw [← mul_one (C c), hC, h1, mul_one]
  have hs : ∑ i, ∑ j, Γ 1 j * Γ 3 i * P j i * P i i = ∑ i, ∑ j, Γ 1 i * Γ 3 j * P i j * P j j :=
    Finset.sum_comm
  have hs' : ∑ i, ∑ j, (Γ 1 i * Γ 1 j * P i j +
      (Γ 1 i * Γ 3 j * P i j * P j j + Γ 1 j * Γ 3 i * P j i * P i i) / 2 +
        Γ 3 i * Γ 3 j / 36 * (9 * P i i * P i j * P j j + 6 * P i j ^ 3)) =
      ∑ i, ∑ j, (Γ 1 i * Γ 1 j * P i j + Γ 1 i * Γ 3 j * P i j * P j j +
        Γ 3 i * Γ 3 j / 36 * (9 * P i i * P i j * P j j + 6 * P i j ^ 3)) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, hs]
    ring
  rw [hs', Finset.mul_sum]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

end Graphs

/-- The shape `w = exp (π i / 3)` of the two tetrahedra. -/
def shape : ℂ := 1 / 2 + √3 / 2 * Complex.I

/-- The shape solves `w² = w - 1`. -/
theorem shape_sq : shape ^ 2 = shape - 1 := by
  have h3 : (√3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [shape]
  linear_combination (Complex.I ^ 2 / 4) * h3 + 3 / 4 * Complex.I_sq

/-- The vertices of valence `k`, the same at both tetrahedra. -/
def vertex (k : ℕ) (_ : Fin 2) : ℂ :=
  if k = 1 then (shape - 1) / 2 else if k = 2 then -1 / 2 else if k = 3 then 1 else 2 * shape - 1

/-- **The two-loop invariant** of the figure-eight knot is `11 i / (72 √3)`. -/
theorem formalGaussianIntegral_figureEight :
    Published3.formalGaussianIntegral !![shape - 1, -1; -1, shape - 1]⁻¹
      (twoLoopIntegrand vertex (1 / 8 - shape / 6)) = 11 * Complex.I / (72 * √3) := by
  have hw := shape_sq
  have hv : 11 * Complex.I / (72 * √3) = 11 * (2 * shape - 1) / 216 := by
    have h3 : (√3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have hs3 : (√3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [shape]
    field_simp
    linear_combination (-72 * Complex.I) * hs3
  have hinv : !![shape - 1, -1; -1, shape - 1]⁻¹ =
      !![(1 - 2 * shape) / 3, (shape - 2) / 3; (shape - 2) / 3, (1 - 2 * shape) / 3] := by
    refine Matrix.inv_eq_right_inv ?_
    have e1 : (shape - 1) * ((1 - 2 * shape) / 3) + -1 * ((shape - 2) / 3) = 1 := by
      linear_combination (-2 / 3 : ℂ) * hw
    have e2 : (shape - 1) * ((shape - 2) / 3) + -1 * ((1 - 2 * shape) / 3) = 0 := by
      linear_combination (1 / 3 : ℂ) * hw
    rw [Matrix.mul_fin_two, e1, e2, add_comm, e2, add_comm, e1, Matrix.one_fin_two]
  rw [hv, hinv, formalGaussianIntegral_twoLoopIntegrand
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
  simp only [Fin.sum_univ_two, vertex]
  generalize shape = w at hw
  simp
  grind

end Supplements.FigureEight
