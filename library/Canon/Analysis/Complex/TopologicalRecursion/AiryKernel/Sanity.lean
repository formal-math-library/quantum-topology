import Canon.Analysis.Complex.TopologicalRecursion.AiryKernel
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.ZPow

noncomputable section

open Filter Topology Manifold MeasureTheory Complex
open scoped ContDiff Real

namespace Complex

/-- `e^{iπ/3} = 1/2 + (√3/2) i`. -/
theorem exp_pi_div_three_mul_I :
    exp (π / 3 * I) = ((1 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * I := by
  rw [show (π / 3 * I : ℂ) = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]

/-- `e^{-iπ/3} = 1/2 - (√3/2) i`. -/
theorem exp_neg_pi_div_three_mul_I :
    exp (-(π / 3 * I)) = ((1 / 2 : ℝ) : ℂ) - ((√3 / 2 : ℝ) : ℂ) * I := by
  rw [show (-(π / 3 * I) : ℂ) = ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast; ring

/-- `(e^{iπ/3})³ = -1`. -/
theorem exp_pi_div_three_mul_I_pow_three : exp (π / 3 * I) ^ 3 = -1 := by
  rw [← exp_nat_mul, show ((3 : ℕ) : ℂ) * (π / 3 * I) = π * I by push_cast; ring, exp_pi_mul_I]

/-- `(e^{-iπ/3})³ = -1`. -/
theorem exp_neg_pi_div_three_mul_I_pow_three : exp (-(π / 3 * I)) ^ 3 = -1 := by
  rw [← exp_nat_mul, show ((3 : ℕ) : ℂ) * -(π / 3 * I) = -(π * I) by push_cast; ring, exp_neg,
    exp_pi_mul_I, inv_neg, inv_one]

/-- On a ray `t = s w` with `w³ = -1`, `|w| = 1`, `Re w = 1/2`, the Airy integrand at real `x`
has modulus `exp(-s³/3 - x s/2)`. -/
theorem norm_airy_ray (w : ℂ) (h1 : ‖w‖ = 1) (h3 : w ^ 3 = -1) (hre : w.re = 1 / 2) (x s : ℝ) :
    ‖w * exp ((s * w) ^ 3 / 3 - x * (s * w))‖ = Real.exp (-(s ^ 3) / 3 - x * s / 2) := by
  have h : ((s : ℂ) * w) ^ 3 / 3 - x * (s * w) =
      ((-(s ^ 3) / 3 : ℝ) : ℂ) - ((x * s : ℝ) : ℂ) * w := by
    rw [mul_pow, h3]; push_cast; ring
  rw [norm_mul, h1, one_mul, norm_exp, h, sub_re, ofReal_re, re_ofReal_mul, hre]
  ring_nf

/-- `Ai(0) = 3^{1/3} Γ(4/3) √3 / (2π)`, i.e. the classical value `3^{-2/3} / Γ(2/3)`. -/
theorem airyAi_zero :
    airyAi 0 = (((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3 + 1) * √3 / (2 * π) : ℝ) : ℂ) := by
  have hint : ∀ s ∈ Set.Ioi (0 : ℝ),
      exp (π / 3 * I) * exp ((s * exp (π / 3 * I)) ^ 3 / 3 - 0 * (s * exp (π / 3 * I))) -
        exp (-(π / 3 * I)) * exp ((s * exp (-(π / 3 * I))) ^ 3 / 3 - 0 * (s * exp (-(π / 3 * I))))
        = ((√3 : ℝ) : ℂ) * I * ((Real.exp (-(1 / 3) * s ^ (3 : ℝ)) : ℝ) : ℂ) := by
    intro s _
    rw [mul_pow, mul_pow, exp_pi_div_three_mul_I_pow_three, exp_neg_pi_div_three_mul_I_pow_three,
      Real.rpow_ofNat, ofReal_exp, exp_pi_div_three_mul_I, exp_neg_pi_div_three_mul_I]
    push_cast; ring_nf
  rw [airyAi, setIntegral_congr_fun measurableSet_Ioi hint, integral_const_mul,
    integral_complex_ofReal, _root_.integral_exp_neg_mul_rpow (by norm_num) (by norm_num),
    show (-1 / 3 : ℝ) = -(1 / 3) by ring, one_div, Real.inv_rpow (by norm_num),
    Real.rpow_neg (by norm_num), inv_inv, ← one_div]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- Decay on the positive axis: `‖Ai(x)‖ ≤ 2 / (π x)` for real `x > 0` (fails for `Ai(-x)`). -/
theorem norm_airyAi_le {x : ℝ} (hx : 0 < x) : ‖airyAi x‖ ≤ 2 / (π * x) := by
  have hb : 0 < x / 2 := by positivity
  have hre₁ : (exp (π / 3 * I)).re = 1 / 2 := by
    rw [exp_pi_div_three_mul_I]; simp
  have hre₂ : (exp (-(π / 3 * I))).re = 1 / 2 := by
    rw [exp_neg_pi_div_three_mul_I]; simp
  have hn₁ : ‖exp (π / 3 * I)‖ = 1 := by
    rw [norm_exp]; simp
  have hn₂ : ‖exp (-(π / 3 * I))‖ = 1 := by
    rw [norm_exp]; simp
  have hg : Integrable (fun s : ℝ => 2 * Real.exp (-(x / 2) * s)) (volume.restrict (Set.Ioi 0)) :=
    (exp_neg_integrableOn_Ioi 0 hb).const_mul 2
  have h2π : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by simp [abs_of_pos Real.pi_pos]
  rw [airyAi, norm_mul, h2π]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hg ?_) (by positivity)).trans ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : (0 : ℝ) < s) => ?_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_airy_ray _ hn₁ exp_pi_div_three_mul_I_pow_three hre₁,
      norm_airy_ray _ hn₂ exp_neg_pi_div_three_mul_I_pow_three hre₂]
    have : Real.exp (-(s ^ 3) / 3 - x * s / 2) ≤ Real.exp (-(x / 2) * s) :=
      Real.exp_le_exp.mpr (by nlinarith [pow_pos hs 3])
    linarith
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]
    apply le_of_eq
    field_simp

end Complex

namespace RandomMatrix

/-- The Airy kernel is symmetric, `K(x, x') = K(x', x)` (fails for
`Ai(x)Ai'(x') + Ai'(x)Ai(x')`). -/
theorem airyKernel_symm (x x' : ℂ) : airyKernel x x' = airyKernel x' x := by
  by_cases h : x = x'
  · subst h; rfl
  · rw [airyKernel_of_ne h, airyKernel_of_ne (Ne.symm h),
      div_eq_div_iff (sub_ne_zero.mpr h) (sub_ne_zero.mpr (Ne.symm h))]
    ring

/-- The diagonal value is the limit of the off-diagonal quotient: wherever `Ai` and `Ai'` are
differentiable, `K(x, x') → K(x, x)` as `x' → x`, `x' ≠ x`. -/
theorem tendsto_airyKernel (x : ℂ) (h₁ : DifferentiableAt ℂ Complex.airyAi x)
    (h₂ : DifferentiableAt ℂ (deriv Complex.airyAi) x) :
    Tendsto (airyKernel x) (𝓝[≠] x) (𝓝 (airyKernel x x)) := by
  have hN : HasDerivAt (fun y => Complex.airyAi x * deriv Complex.airyAi y -
      deriv Complex.airyAi x * Complex.airyAi y)
      (Complex.airyAi x * deriv (deriv Complex.airyAi) x -
        deriv Complex.airyAi x * deriv Complex.airyAi x) x :=
    (h₂.hasDerivAt.const_mul _).sub (h₁.hasDerivAt.const_mul _)
  have ht := (hasDerivAt_iff_tendsto_slope.mp hN).neg
  rw [airyKernel_self]
  refine (ht.congr' ?_).trans (le_of_eq (by congr 1; ring))
  filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x)
  rw [airyKernel_of_ne (Ne.symm hy), slope_def_field]
  have h₃ : y - x ≠ 0 := sub_ne_zero.mpr hy
  have h₄ : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  field_simp
  ring

end RandomMatrix

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {ι : Type*} [Fintype ι] (S : SpectralCurve X ι) (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ)

/-- `W_1^{(0)} = 0`, for an index `n` that is `0` only propositionally. -/
theorem correlator_zero_of_eq_zero (n : ℕ) (hn : n = 0) (w : Fin (n + 1) → X) :
    S.correlator κ 0 n w = 0 := by
  subst hn; simp only [SpectralCurve.correlator]

/-- `W_2^{(0)} = B_κ`, for an index `n` that is `1` only propositionally. -/
theorem correlator_zero_of_eq_one_airy (n : ℕ) (hn : n = 1) (w : Fin (n + 1) → X) :
    S.correlator κ 0 n w = S.modifiedBergman κ (w 0) (w (Fin.succ ⟨0, by omega⟩)) := by
  subst hn; rw [SpectralCurve.correlator]; rfl

/-- Degenerate: `U_0^{(0)}(q, q') = W_1^{(0)}(q) W_1^{(0)}(q') = 0` (no `W^{(-1)}` term). -/
theorem auxiliaryU_zero_zero (q q' : X) (p : Fin 0 → X) : S.auxiliaryU κ 0 0 q q' p = 0 := by
  rw [SpectralCurve.auxiliaryU, if_pos rfl, add_zero]
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun J _ => ?_
  rw [show (m : ℕ) = 0 from Nat.lt_one_iff.mp m.isLt,
    correlator_zero_of_eq_zero S κ J.card
      (Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty J)), zero_mul]

/-- `U_0^{(1)}(q, q') = B_κ(q, q')`: the products all contain `W_1^{(0)} = 0`, the last term is
`W_2^{(0)}(q, q')`. -/
theorem auxiliaryU_one_zero (q q' : X) (p : Fin 0 → X) :
    S.auxiliaryU κ 1 0 q q' p = S.modifiedBergman κ q q' := by
  rw [SpectralCurve.auxiliaryU, if_neg one_ne_zero, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self]
  rw [Finset.sum_eq_zero fun J _ => by rw [correlator_zero_of_eq_zero S κ J.card
      (Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty J)), zero_mul],
    Finset.sum_eq_zero fun J _ => by
      rw [correlator_zero_of_eq_zero S κ Jᶜ.card
        (Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty Jᶜ)), mul_zero],
    zero_add, zero_add, correlator_zero_of_eq_one_airy S κ _ rfl]
  rfl

/-- Characterisation: the recursion of Definition 4.2 reads
`W_{k+1}^{(g)}(p₀, p_K) = Σ_i Res_{q→a_i} dE_{i,q}(p₀)/ω_i(q) U_k^{(g)}(q, q̄, p_K)` for every
`(g, k) ≠ (0, 0), (0, 1)`. -/
theorem correlator_eq_sum_residue_auxiliaryU (g k : ℕ) (p : Fin (k + 1) → X)
    (h₀ : ¬(g = 0 ∧ k = 0)) (h₁ : ¬(g = 0 ∧ k = 1)) :
    S.correlator κ g k p = ∑ i, residue (fun z =>
      S.arrowPropagator κ i z (p 0) * (2 * z) ^ 2 / S.vertex i z *
        S.auxiliaryU κ g k ((S.branchChart i).chart.symm z) ((S.branchChart i).chart.symm (-z))
          (Fin.tail p)) 0 := by
  rw [SpectralCurve.correlator.eq_3 S κ g k p (fun _ hg hk _ => h₀ ⟨hg, hk⟩)
    (fun _ hg hk _ => h₁ ⟨hg, hk⟩)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; funext z; congr 1
  rw [SpectralCurve.auxiliaryU]
  simp only [dite_eq_ite]
  congr 1
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun J _ => ?_
  split_ifs with h
  · rcases h with ⟨hm, hJ⟩ | ⟨hm, hJ⟩
    · rw [hm, correlator_zero_of_eq_zero S κ _ hJ, zero_mul]
    · rw [hm, Nat.sub_self, correlator_zero_of_eq_zero S κ _
        (by rw [Finset.card_compl, Fintype.card_fin, hJ, Nat.sub_self]), mul_zero]
  · rfl

end TopologicalRecursion

namespace RandomMatrix.AiryKernelSanity

open Polynomial

/-- `(c • 1)⁻¹ = c⁻¹ • 1` for square matrices over `ℂ` (both sides `0` for `c = 0`). -/
theorem inv_smul_one_fin {n : ℕ} (c : ℂ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = c⁻¹ • 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact Matrix.inv_eq_left_inv (by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, one_mul])

/-- The `1 × 1` test matrix `Λ = (2)`. -/
def lamTwo : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1

/-- `Λ = (2)` is Hermitian. -/
theorem lamTwo_isHermitian : lamTwo.IsHermitian := by
  rw [Matrix.IsHermitian, lamTwo, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  congr 1
  simp

/-- The saddle point `Λ = (2)` is non-degenerate. -/
theorem lamTwo_nondegenerate (A : Matrix (Fin 1) (Fin 1) ℂ) (h : lamTwo * A + A * lamTwo = 0) :
    A = 0 := by
  rw [lamTwo, smul_one_mul, mul_smul_one, ← add_smul, smul_eq_zero] at h
  exact h.resolve_left (by norm_num)

/-- Agreement with Eq. (2-18): `t_k = (1/N) Tr Λ^{-k}`, the negative power taken as Mathlib's
integer power of a matrix (`Λ^{-k} = (Λᵏ)⁻¹ = (Λ⁻¹)ᵏ`).
Catalogue: qt-def-kontsevich-times-2. -/
theorem kontsevichTimes_eq_trace_zpow_neg {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    kontsevichTimes Λ k = (1 / N : ℂ) * (Λ ^ (-(k : ℤ))).trace := by
  rw [kontsevichTimes, Matrix.zpow_neg_natCast, ← Matrix.inv_pow', one_div]

/-- For `Λ = (2)`, `t_1 = 1/2`. -/
theorem kontsevichShift_lamTwo : kontsevichShift lamTwo = 1 / 2 := by
  rw [kontsevichShift, lamTwo, inv_smul_one_fin, Matrix.trace_smul, Matrix.trace_one]
  norm_num

/-- For `Λ = (2)`, `Λ̂ = Λ² + t_1 = 9/2`. -/
theorem kontsevichModel_source_lamTwo :
    (kontsevichModel lamTwo lamTwo_isHermitian lamTwo_nondegenerate).source =
      algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (9 / 2) := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [ComplementaryLemmas.CubicMatrixModel.source, kontsevichModel]
  rw [kontsevichShift_lamTwo, lamTwo, smul_pow, one_pow, ← add_smul]
  norm_num

/-- For `Λ = (2)`, `S = minpoly Λ̂ = y - 9/2`, of degree `s = 1`. -/
theorem minpoly_kontsevichModel_source_lamTwo :
    minpoly ℂ (kontsevichModel lamTwo lamTwo_isHermitian lamTwo_nondegenerate).source =
      X - C (9 / 2) := by
  rw [kontsevichModel_source_lamTwo, minpoly.eq_X_sub_C]

/-- For `Λ = (2)`, `(S(y) - S(Λ̂))/(y - Λ̂) = 1`. -/
theorem sourceQuotient_kontsevichModel_lamTwo (y : ℂ) :
    (kontsevichModel lamTwo lamTwo_isHermitian lamTwo_nondegenerate).sourceQuotient y = 1 := by
  rw [ComplementaryLemmas.CubicMatrixModel.sourceQuotient, minpoly_kontsevichModel_source_lamTwo, divDiff,
    natDegree_X_sub_C]
  simp [Finset.sum_range_succ]

/-- The genus-zero moment `S_2 = λ + 1/(4λ²) = 33/16` for `Λ = (2)`, a constant (degree `< 1`).
Catalogue: qt-con-classical-spectral-curve-of-the-kontsevitch-integral. -/
def kontsevichS₂LamTwo :
    degreeLT ℂ (minpoly ℂ
      (kontsevichModel lamTwo lamTwo_isHermitian lamTwo_nondegenerate).source).natDegree :=
  ⟨C (33 / 16), mem_degreeLT.2 (by
    rw [minpoly_kontsevichModel_source_lamTwo, natDegree_X_sub_C, Nat.cast_one]
    exact degree_C_lt)⟩

/-- Agreement with Eqs. (2-19)/(10-71)-(10-72) on the non-degenerate instance `N = 1`,
`Λ = (2)`: with `S_2 = 33/16` the classical curve
`E(x, y) = (x² - y)(y - 9/2) - x - 33/16` vanishes on the parametrisation
`x(z) = z + 1/(4(z - 2))`, `y(z) = z² + t_1` for every `z ≠ 2`, so `x` and `y` are expressed
in the parameter `z`, `Λ` and the time `t_1` as in the source.
Catalogue: qt-con-classical-spectral-curve-of-the-kontsevitch-integral. -/
theorem kontsevichSpectralPolynomial_parametrization_lamTwo (z : ℂ) (hz : z ≠ 2) :
    kontsevichSpectralPolynomial lamTwo lamTwo_isHermitian lamTwo_nondegenerate kontsevichS₂LamTwo
      (kontsevichParametrization lamTwo z).1 (kontsevichParametrization lamTwo z).2 = 0 := by
  have hz' : z - 2 ≠ 0 := sub_ne_zero.2 hz
  have hx : (kontsevichParametrization lamTwo z).1 = z + (4 * (z - 2))⁻¹ := by
    simp only [kontsevichParametrization, lamTwo, ← sub_smul, inv_smul_one_fin,
      smul_mul_smul_comm, mul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_one]
    field_simp
    ring
  have hy : (kontsevichParametrization lamTwo z).2 = z ^ 2 + 1 / 2 := by
    simp only [kontsevichParametrization, kontsevichShift_lamTwo]
    push_cast
    ring
  have hS : ((kontsevichS₂LamTwo : degreeLT ℂ _) : ℂ[X]) = C (33 / 16) := rfl
  rw [kontsevichSpectralPolynomial, hS, hx, hy, minpoly_kontsevichModel_source_lamTwo,
    sourceQuotient_kontsevichModel_lamTwo]
  simp only [eval_sub, eval_X, eval_C, Matrix.trace_one, Fintype.card_fin, Nat.cast_one]
  field_simp
  ring

end RandomMatrix.AiryKernelSanity
