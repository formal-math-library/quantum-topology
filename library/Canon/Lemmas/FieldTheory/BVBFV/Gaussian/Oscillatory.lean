/-
The oscillatory Gaussian integral in several variables.
-/
import Canon.Lemmas.Inertia.Diagonal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The oscillatory Gaussian integral

For a non-degenerate real symmetric matrix `S` the integral of `exp (i xᵀSx / 2ħ)` does not
converge absolutely.  With the damping factor `exp (-ε |x|²)` it does, and as `ε` tends to zero its
value tends to that of the stationary phase formula: `(2πħ)^(n/2)` times the phase
`exp (iπσ/4)`, where `σ` is the signature of `S`, divided by the square root of `|det S|`.

## Main results

* `BVBFV.tendsto_integral_exp_quadratic`
-/

noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology

namespace BVBFV

/-- The limit of the damped Gaussian integral in one variable. -/
theorem tendsto_cpow_damped {a ħ : ℝ} (ha : a ≠ 0) (hħ : 0 < ħ) :
    Tendsto (fun ε : ℝ => (Real.pi / (ε - Complex.I * a / (2 * ħ)) : ℂ) ^ ((1 : ℂ) / 2)) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
        Complex.exp (Complex.I * Real.pi / 4 * ((SignType.sign a : ℤ) : ℂ)) *
          ((Real.sqrt |a|)⁻¹ : ℝ))) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hc : (Real.pi / (((0 : ℝ) : ℂ) - Complex.I * a / (2 * ħ)) : ℂ) =
      ((2 * Real.pi * ħ / a : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have hr : 2 * Real.pi * ħ / a ≠ 0 := by positivity
  have hv : (((2 * Real.pi * ħ / a : ℝ) : ℂ) * Complex.I) ^ ((1 : ℂ) / 2) =
      ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
        Complex.exp (Complex.I * Real.pi / 4 * ((SignType.sign a : ℤ) : ℂ)) *
          ((Real.sqrt |a|)⁻¹ : ℝ) := by
    have hpos : 0 < 2 * Real.pi * ħ / |a| := by positivity
    have hr0 : ((2 * Real.pi * ħ / |a| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hs : ((|a|⁻¹ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = ((Real.sqrt |a|)⁻¹ : ℝ) := by
      rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_inv]
    have hroot (z : ℂ) (hz : z ≠ 0) :
        (((2 * Real.pi * ħ / |a| : ℝ) : ℂ) * z) ^ ((1 : ℂ) / 2) =
          ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.exp (Complex.log z * (1 / 2)) *
            ((Real.sqrt |a|)⁻¹ : ℝ) := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.log_ofReal_mul hpos hz,
        Complex.ofReal_log hpos.le, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hr0,
        div_eq_mul_inv (2 * Real.pi * ħ), Complex.ofReal_mul (2 * Real.pi * ħ),
        Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), hs]
      ring
    rcases lt_or_gt_of_ne ha with h | h
    · rw [show ((2 * Real.pi * ħ / a : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * ħ / |a| : ℝ) : ℂ) * -Complex.I by
          rw [abs_of_neg h]
          push_cast
          ring, hroot _ (neg_ne_zero.2 Complex.I_ne_zero), Complex.log_neg_I, sign_neg h]
      congr 3
      simp only [SignType.coe_neg, SignType.coe_one, Int.cast_neg, Int.cast_one]
      ring
    · rw [show 2 * Real.pi * ħ / a = 2 * Real.pi * ħ / |a| by rw [abs_of_pos h],
        hroot _ Complex.I_ne_zero, Complex.log_I, sign_pos h]
      congr 3
      simp only [SignType.coe_one, Int.cast_one]
      ring
  rw [← hv, ← hc]
  refine Tendsto.mono_left (ContinuousAt.tendsto (f := fun ε : ℝ =>
    (Real.pi / (ε - Complex.I * a / (2 * ħ)) : ℂ) ^ ((1 : ℂ) / 2)) ?_) nhdsWithin_le_nhds
  refine (continuousAt_cpow_const ?_).comp
    (f := fun ε : ℝ => (Real.pi / (ε - Complex.I * a / (2 * ħ)) : ℂ)) ?_
  · rw [hc]
    exact Or.inr (by simpa using hr)
  · refine continuousAt_const.div (by fun_prop) ?_
    simp [ha, hħ.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The damped Gaussian integral in several variables, as a product over the eigenvalues. -/
theorem integral_exp_quadratic_damped {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (ħ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ x : ι → ℝ, Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ S *ᵥ x : ℝ) - ε * (x ⬝ᵥ x : ℝ)) =
      ∏ i, (Real.pi / (ε - Complex.I * hS.eigenvalues i / (2 * ħ)) : ℂ) ^ ((1 : ℂ) / 2) := by
  obtain ⟨V, hVV, hSV⟩ : ∃ V : Matrix ι ι ℝ, Vᵀ * V = 1 ∧ Vᵀ * S * V = diagonal hS.eigenvalues := by
    refine ⟨hS.eigenvectorUnitary, ?_, ?_⟩
    · simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hS.eigenvectorUnitary
    · simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
        hS.conjStarAlgAut_star_eigenvectorUnitary
  have hdet : |V.det| = 1 := by
    have h := congrArg Matrix.det hVV
    rw [det_mul, det_transpose, det_one, ← sq, ← sq_abs] at h
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h
  have hmap : Measure.map (fun y => V *ᵥ y) volume = (volume : Measure (ι → ℝ)) := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := V)
      (by rw [← abs_pos, hdet]; exact one_pos)
    rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul] at h
    exact h
  have hdot (y w : ι → ℝ) : V *ᵥ y ⬝ᵥ w = y ⬝ᵥ Vᵀ *ᵥ w := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hquad (y : ι → ℝ) : V *ᵥ y ⬝ᵥ S *ᵥ V *ᵥ y = ∑ i, hS.eigenvalues i * y i ^ 2 := by
    rw [hdot, mulVec_mulVec, mulVec_mulVec, hSV]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnorm (y : ι → ℝ) : V *ᵥ y ⬝ᵥ V *ᵥ y = ∑ i, y i ^ 2 := by
    rw [hdot, mulVec_mulVec, hVV, one_mulVec]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc : Continuous fun x : ι → ℝ =>
      Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ S *ᵥ x : ℝ) - ε * (x ⬝ᵥ x : ℝ)) := by
    fun_prop
  have h := integral_map (φ := fun y => V *ᵥ y) (μ := volume) (by fun_prop)
    hc.aestronglyMeasurable
  rw [hmap] at h
  have hexp (y : ι → ℝ) : Complex.exp (Complex.I / (2 * ħ) * (V *ᵥ y ⬝ᵥ S *ᵥ V *ᵥ y : ℝ) -
      ε * (V *ᵥ y ⬝ᵥ V *ᵥ y : ℝ)) =
        ∏ i, Complex.exp (-(ε - Complex.I * hS.eigenvalues i / (2 * ħ)) * (y i : ℂ) ^ 2) := by
    rw [hquad, hnorm, ← Complex.exp_sum]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  rw [h]
  simp_rw [hexp]
  rw [integral_fintype_prod_volume_eq_prod fun i (t : ℝ) =>
    Complex.exp (-(ε - Complex.I * hS.eigenvalues i / (2 * ħ)) * (t : ℂ) ^ 2)]
  refine Finset.prod_congr rfl fun i _ => integral_gaussian_complex ?_
  simpa [Complex.div_re] using hε

/-- **The oscillatory Gaussian integral in several variables.**  Let `S` be a non-degenerate real
symmetric matrix of size `n` and signature `σ`.  The integral of `exp (i xᵀSx / 2ħ - ε |x|²)` tends
to `(2πħ)^(n/2) exp (iπσ/4) / √|det S|` as `ε` tends to zero from above. -/
theorem tendsto_integral_exp_quadratic {S : Matrix ι ι ℝ} (hS : S.IsSymm) (hdet : S.det ≠ 0) {ħ : ℝ}
    (hħ : 0 < ħ) :
    Tendsto (fun ε : ℝ => ∫ x : ι → ℝ,
        Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ S *ᵥ x : ℝ) - ε * (x ⬝ᵥ x : ℝ))) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((Fintype.card ι : ℂ) / 2) *
        Complex.exp (Complex.I * Real.pi / 4 * (S.signature : ℂ)) *
          ((Real.sqrt |S.det|)⁻¹ : ℝ))) := by
  have hH : S.IsHermitian := isHermitian_iff_isSymm.2 hS
  have hprod : S.det = ∏ i, hH.eigenvalues i := by simpa using hH.det_eq_prod_eigenvalues
  have hne (i : ι) : hH.eigenvalues i ≠ 0 := fun h =>
    hdet (hprod.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))
  have hsig : S.signature = ∑ i, (SignType.sign (hH.eigenvalues i) : ℤ) := by
    rw [← signature_diagonal, signature, signature, posInertia, posInertia, negInertia, negInertia,
      hH.charpoly_eq, charpoly_diagonal]
    rfl
  have hlim := tendsto_finsetProd Finset.univ fun i _ => tendsto_cpow_damped (hne i) hħ
  have hval : (∏ i, ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
        Complex.exp (Complex.I * Real.pi / 4 * ((SignType.sign (hH.eigenvalues i) : ℤ) : ℂ)) *
          ((Real.sqrt |hH.eigenvalues i|)⁻¹ : ℝ)) =
      ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((Fintype.card ι : ℂ) / 2) *
        Complex.exp (Complex.I * Real.pi / 4 * (S.signature : ℂ)) *
          ((Real.sqrt |S.det|)⁻¹ : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Complex.cpow_nat_mul, ← Complex.exp_sum, ← Finset.mul_sum, hsig, hprod, Finset.abs_prod,
      Real.sqrt_prod _ fun i _ => abs_nonneg _, ← Finset.prod_inv_distrib]
    push_cast
    congr 3
    ring
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_exp_quadratic_damped hH ħ hε).symm

end BVBFV

end
