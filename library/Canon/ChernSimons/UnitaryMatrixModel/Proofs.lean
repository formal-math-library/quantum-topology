/-
Proof of the eigenvalue integral form of the U(N) partition function of the 3-sphere.
-/
import Canon.ChernSimons.UnitaryMatrixModel.Statements
import Canon.Lemmas.ChernSimons.SinhGaussianContinuation
import Canon.Lemmas.ChernSimons.StieltjesWigert

/-!
# The 3-sphere matrix model: proof

The integrands are those of `Canon/Lemmas/ChernSimons`, where the integral is evaluated in closed
form and continued to the slit plane.
-/

open MeasureTheory
open scoped Real

namespace ChernSimons

/-- The eigenvalue integral, the Stieltjes–Wigert ensemble and `Z_{N,k}(S³)`.

Route: `SinhGaussian.integral_eq` expands the Weyl denominator as two alternating sums and does
the Gaussian integrals, in place of two cited results: the partition function of an ensemble by
orthogonal polynomials, and the leading coefficients of those of Stieltjes and Wigert;
`SinhGaussian.integral_logNormal` is the substitution `x = exp β`; `SinhGaussian.eqOn_slitPlane`
is the identity theorem for the continuation. `SinhGaussian.closedForm_coupling` finds the product
of sines as its value at `2πi / (k + N)`, in place of the cited matrix model of Chern–Simons theory.
Catalogue: qt-thm-w-u-n-chernsimons-partition-function-of-s-3-as-a-s -/
theorem unitaryPartitionFunctionS3_eq_sinhGaussianIntegral_proved (N k : ℕ) (hN : 1 ≤ N) :
    (∀ g : ℂ, 0 < g.re →
      Integrable (fun β : Fin N → ℝ => sinhGaussianIntegrand g β) ∧
      IntegrableOn (fun x : Fin N → ℝ => stieltjesWigertIntegrand g x)
        (Set.univ.pi fun _ : Fin N => Set.Ioi (0 : ℝ)) ∧
      (2 * π : ℂ) ^ N * sinhGaussianIntegral N g =
        Complex.exp (-(N : ℂ) ^ 3 * g / 2) *
          (((2 * π * g) ^ (1 / 2 : ℂ)) ^ N * stieltjesWigertPartitionFunction N g)) ∧
    DifferentiableOn ℂ (fun g => (2 * π : ℂ) ^ N * sinhGaussianIntegral N g)
      {g : ℂ | 0 < g.re} ∧
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F Complex.slitPlane ∧
      Set.EqOn F (fun g => (2 * π : ℂ) ^ N * sinhGaussianIntegral N g) {g : ℂ | 0 < g.re} ∧
      (∀ G : ℂ → ℂ, DifferentiableOn ℂ G Complex.slitPlane →
        Set.EqOn G (fun g => (2 * π : ℂ) ^ N * sinhGaussianIntegral N g) {g : ℂ | 0 < g.re} →
        Set.EqOn G F Complex.slitPlane) ∧
      (unitaryVacuumEntry N k : ℂ) =
        Complex.exp (-(2 * π * Complex.I / (k + N : ℂ)) * (N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12) *
          F (2 * π * Complex.I / (k + N : ℂ)) /
          ((N.factorial : ℂ) * (2 * π : ℂ) ^ N *
            Complex.exp (Complex.I * π * (N : ℂ) ^ 2 / 4)) := by
  have hI : ∀ g : ℂ, (sinhGaussianIntegrand g : (Fin N → ℝ) → ℂ) = SinhGaussian.integrand g 0 :=
    fun g => funext fun v => by simp [sinhGaussianIntegrand, SinhGaussian.integrand]
  have hW : ∀ g : ℂ, (stieltjesWigertIntegrand g : (Fin N → ℝ) → ℂ) = SinhGaussian.logNormal g :=
    fun g => funext fun x => by simp [stieltjesWigertIntegrand, SinhGaussian.logNormal]
  have hS : (Set.univ.pi fun _ : Fin N => Set.Ioi (0 : ℝ)) = {x | ∀ i, 0 < x i} := by
    ext x
    simp
  have h2π : (2 * π : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero])
  have hint : (fun g => (2 * π : ℂ) ^ N * sinhGaussianIntegral N g) =
      fun g => ∫ v : Fin N → ℝ, SinhGaussian.integrand g 0 v :=
    funext fun g => by rw [sinhGaussianIntegral, hI, mul_inv_cancel_left₀ h2π]
  refine ⟨fun g hg => ⟨?_, ?_, ?_⟩, ?_, SinhGaussian.closedForm N,
    SinhGaussian.differentiableOn_closedForm N, ?_, ?_, ?_⟩
  · exact hI g ▸ SinhGaussian.integrable_integrand hg 0
  · rw [show (fun x : Fin N → ℝ => stieltjesWigertIntegrand g x) = SinhGaussian.logNormal g from
      hW g, hS]
    exact SinhGaussian.integrableOn_logNormal hg
  · have hroot : ((2 * π * g : ℂ) ^ (1 / 2 : ℂ)) ^ N ≠ 0 := pow_ne_zero _ (by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
      exact Or.inl (by simp [Real.pi_ne_zero, show g ≠ 0 from fun h => by simp [h] at hg]))
    rw [sinhGaussianIntegral, stieltjesWigertPartitionFunction, mul_inv_cancel_left₀ h2π,
      mul_inv_cancel_left₀ hroot, hI, hW, hS, SinhGaussian.integral_logNormal hg,
      ← mul_assoc, ← Complex.exp_add, neg_mul, neg_div, neg_add_cancel, Complex.exp_zero, one_mul]
  · exact hint ▸ SinhGaussian.differentiableOn_integral N
  · intro g hg
    rw [hint]
    exact (SinhGaussian.integral_eq_closedForm hg).symm
  · intro G hG hGI
    exact SinhGaussian.eqOn_slitPlane hG fun g hg => by rw [hGI hg]; exact congrFun hint g
  · rw [show (unitaryVacuumEntry N k : ℂ) =
        Complex.exp (-(Complex.I * π * (N : ℂ) ^ 2 / 4)) * unitaryPartitionFunctionS3 N k by
      rw [unitaryPartitionFunctionS3, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, one_mul]
      rfl]
    have hK : (0 : ℝ) < (k : ℝ) + N := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      positivity
    have e : (k + N : ℂ) = (((k : ℝ) + N : ℝ) : ℂ) := by push_cast; ring
    rw [e, SinhGaussian.closedForm_coupling N hK]
    rw [eq_div_iff (by
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 N.factorial_ne_zero)
        (pow_ne_zero _ (by simp [Real.pi_ne_zero]))) (Complex.exp_ne_zero _))]
    have he : Complex.exp (-(2 * π * Complex.I / (((k : ℝ) + N : ℝ) : ℂ)) * (N : ℂ) *
        ((N : ℂ) ^ 2 - 1) / 12) * Complex.exp (2 * π * Complex.I / (((k : ℝ) + N : ℝ) : ℂ) *
          ((N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      ring_nf
    have hZ : Complex.exp (-(Complex.I * π * (N : ℂ) ^ 2 / 4)) * unitaryPartitionFunctionS3 N k =
        (((k : ℝ) + N : ℝ) : ℂ) ^ (-((N : ℂ) / 2)) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
          ((2 * Real.sin (π * ((j : ℝ) - (i : ℝ)) / ((k : ℝ) + N)) : ℝ) : ℂ) := by
      rw [unitaryPartitionFunctionS3, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, one_mul, Nat.cast_add, Complex.ofReal_mul,
        Complex.ofReal_cpow hK.le]
      push_cast
      rw [neg_div]
    rw [hZ]
    linear_combination (-((((k : ℝ) + N : ℝ) : ℂ) ^ (-((N : ℂ) / 2)) *
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
        ((2 * Real.sin (π * ((j : ℝ) - (i : ℝ)) / ((k : ℝ) + N)) : ℝ) : ℂ)) *
      ((N.factorial : ℂ) * (2 * π : ℂ) ^ N *
        Complex.exp (Complex.I * π * (N : ℂ) ^ 2 / 4)))) * he

end ChernSimons
