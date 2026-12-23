/-
The expansion of oscillatory integrals with a quadratic phase.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Oscillatory
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Stationary phase with a quadratic phase

For a non-degenerate real symmetric matrix `S` and a Schwartz function `g` the integral of
`exp (i xᵀSx / 2ħ) g(x)` is the oscillatory Gaussian integral times the value at the origin of
`exp (iħ/2 ∑ S⁻¹ r s ∂ r ∂ s) g`, as an asymptotic series for `ħ → 0`.  The error of the sum of the
first `n` terms is at most a constant times `ħ ^ n`.

The proof is by Parseval's formula: the Fourier transform of an oscillating Gaussian is one again,
with the inverse matrix, and its exponential series is expanded under the integral.

## Main definitions

* `quadraticDerivative P g`: the operator `∑ P r s ∂ r ∂ s`.

## Main results

* `integral_gaussian_mul`: Parseval's formula for a Gaussian.
* `norm_integral_exp_quadratic_mul_sub_le`: the expansion of the oscillatory integral.
-/

open MeasureTheory Filter Matrix Topology
open scoped FourierTransform SchwartzMap LineDeriv

noncomputable section

namespace Supplements.StationaryPhase

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ι : Type*} [Fintype ι]

/-- **The Fourier transform of a Gaussian** that is diagonal in an orthonormal basis. -/
theorem fourier_gaussian_orthonormalBasis (e : OrthonormalBasis ι ℝ V) {c : ι → ℂ}
    (hc : ∀ i, 0 < (c i).re) (ξ : V) :
    𝓕 (fun x : V => Complex.exp (-∑ i, c i * (inner ℝ (e i) x : ℂ) ^ 2)) ξ =
      (∏ i, (Real.pi / c i) ^ (1 / 2 : ℂ)) *
        Complex.exp (-Real.pi ^ 2 * ∑ i, (inner ℝ (e i) ξ : ℂ) ^ 2 / c i) := by
  have h1 := GaussianFourier.integral_cexp_neg_sum_mul_add hc
    fun i => -2 * Real.pi * Complex.I * (inner ℝ (e i) ξ : ℂ)
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum] at h1
  rw [Real.fourier_eq', ← e.repr.symm.measurePreserving.integral_comp
    e.repr.symm.toHomeomorph.measurableEmbedding, ← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have h2 (y : ι → ℝ) (i : ι) : inner ℝ (e i) (e.repr.symm (WithLp.toLp 2 y)) = y i := by
    rw [← e.repr_apply_apply, e.repr.apply_symm_apply]
  have h3 (y : ι → ℝ) : inner ℝ (e.repr.symm (WithLp.toLp 2 y)) ξ = ∑ i, y i * inner ℝ (e i) ξ := by
    rw [← e.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, h2]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) (h1.trans ?_)
  · dsimp only
    rw [smul_eq_mul, ← Complex.exp_add, h3]
    simp only [h2]
    push_cast
    rw [add_comm, Finset.mul_sum, Finset.sum_mul]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => by ring))
  · rw [Finset.mul_sum]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    have h4 : c i ≠ 0 := fun h => by simpa [h] using hc i
    field_simp
    rw [Complex.I_sq]
    ring

/-- A Gaussian that is diagonal in an orthonormal basis is integrable. -/
theorem integrable_gaussian_orthonormalBasis (e : OrthonormalBasis ι ℝ V) {c : ι → ℂ}
    (hc : ∀ i, 0 < (c i).re) :
    Integrable fun x : V => Complex.exp (-∑ i, c i * (inner ℝ (e i) x : ℂ) ^ 2) := by
  rw [← e.repr.symm.measurePreserving.integrable_comp_emb
    e.repr.symm.toHomeomorph.measurableEmbedding,
    ← (PiLp.volume_preserving_toLp ι).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have h2 (y : ι → ℝ) (i : ι) : inner ℝ (e i) (e.repr.symm (WithLp.toLp 2 y)) = y i := by
    rw [← e.repr_apply_apply, e.repr.apply_symm_apply]
  refine (GaussianFourier.integrable_cexp_neg_sum_mul_add hc 0).congr
    (Eventually.of_forall fun y => ?_)
  simp [h2]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Gaussians with nonnegative real part are bounded by one. -/
theorem norm_exp_neg_sum_le (e : OrthonormalBasis ι ℝ V) {c : ι → ℂ}
    (hc : ∀ i, 0 ≤ (c i).re) (x : V) :
    ‖Complex.exp (-∑ i, c i * (inner ℝ (e i) x : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, Complex.re_sum, neg_nonpos]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  exact mul_nonneg (hc i) (sq_nonneg _)

/-- **Parseval's formula for a decaying Gaussian.** -/
theorem integral_gaussian_mul_of_pos (e : OrthonormalBasis ι ℝ V) {c : ι → ℂ}
    (hc : ∀ i, 0 < (c i).re) (g : 𝓢(V, ℂ)) :
    ∫ x, Complex.exp (-∑ i, c i * (inner ℝ (e i) x : ℂ) ^ 2) * g x =
      (∏ i, (Real.pi / c i) ^ (1 / 2 : ℂ)) * ∫ ξ, Complex.exp
        (-∑ i, Real.pi ^ 2 / c i * (inner ℝ (e i) ξ : ℂ) ^ 2) * 𝓕⁻ g ξ := by
  have h1 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner (integrable_gaussian_orthonormalBasis e hc)
      ((𝓕⁻ g : 𝓢(V, ℂ)).integrable (μ := volume))
  rw [← integral_const_mul]
  refine Eq.trans ?_ (h1.symm.trans (integral_congr_ae (Eventually.of_forall fun ξ => ?_)))
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_eq_mul, flip_innerₗ]
    exact congrArg _ (DFunLike.congr_fun
      (FourierTransform.fourier_fourierInv_eq (F := 𝓢(V, ℂ)) g) x).symm
  · dsimp only
    rw [smul_eq_mul, ← mul_assoc]
    refine congrArg (· * _) ((fourier_gaussian_orthonormalBasis e hc ξ).trans ?_)
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => by ring))

/-- Integrals against Gaussians with nonnegative real part depend continuously on the Gaussian. -/
theorem tendsto_integral_gaussian_mul (e : OrthonormalBasis ι ℝ V) {c : ℝ → ι → ℂ} {c₀ : ι → ℂ}
    (hc : ∀ᶠ ε in 𝓝[>] 0, ∀ i, 0 ≤ (c ε i).re)
    (h : ∀ i, Tendsto (fun ε => c ε i) (𝓝[>] 0) (𝓝 (c₀ i))) (g : 𝓢(V, ℂ)) :
    Tendsto (fun ε => ∫ x, Complex.exp (-∑ i, c ε i * (inner ℝ (e i) x : ℂ) ^ 2) * g x) (𝓝[>] 0)
      (𝓝 (∫ x, Complex.exp (-∑ i, c₀ i * (inner ℝ (e i) x : ℂ) ^ 2) * g x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
    (Eventually.of_forall fun ε => ?_) ?_ g.integrable.norm (Eventually.of_forall fun x => ?_)
  · have := g.continuous
    exact (by fun_prop : Continuous fun x : V =>
      Complex.exp (-∑ i, c ε i * (inner ℝ (e i) x : ℂ) ^ 2) * g x).aestronglyMeasurable
  · filter_upwards [hc] with ε hε
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_neg_sum_le e hε x)
  · exact ((Complex.continuous_exp.tendsto _).comp
      (tendsto_finsetSum _ fun i _ => (h i).mul_const _).neg).mul_const _

/-- The damping tends to zero. -/
theorem tendsto_add_ofReal (c : ℂ) : Tendsto (fun ε : ℝ => c + ε) (𝓝[>] 0) (𝓝 c) := by
  have h1 : ContinuousAt (fun ε : ℝ => c + ε) 0 := by fun_prop
  simpa using h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- The integral of a Gaussian depends continuously on its exponent. -/
theorem tendsto_pi_div_cpow {c : ℂ} (hc : 0 ≤ c.re) (hc0 : c ≠ 0) :
    Tendsto (fun ε : ℝ => (Real.pi / (c + ε) : ℂ) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.pi / c) ^ (1 / 2 : ℂ))) := by
  have h0 : 0 < Complex.normSq c := Complex.normSq_pos.2 hc0
  have hslit : (Real.pi / c : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.inv_re, Complex.inv_im]
    rcases hc.lt_or_eq with h | h
    · exact Or.inl (mul_pos Real.pi_pos (div_pos h h0))
    · refine Or.inr (mul_ne_zero Real.pi_ne_zero (div_ne_zero (neg_ne_zero.2 fun h1 => ?_) h0.ne'))
      exact hc0 (Complex.ext h.symm h1)
  exact (continuousAt_cpow_const hslit).tendsto.comp
    (tendsto_const_nhds.div (tendsto_add_ofReal c) hc0)

/-- **Parseval's formula for a Gaussian**, also an oscillating one. -/
theorem integral_gaussian_mul (e : OrthonormalBasis ι ℝ V) {c : ι → ℂ}
    (hc : ∀ i, 0 ≤ (c i).re) (hc0 : ∀ i, c i ≠ 0) (g : 𝓢(V, ℂ)) :
    ∫ x, Complex.exp (-∑ i, c i * (inner ℝ (e i) x : ℂ) ^ 2) * g x =
      (∏ i, (Real.pi / c i) ^ (1 / 2 : ℂ)) * ∫ ξ, Complex.exp
        (-∑ i, Real.pi ^ 2 / c i * (inner ℝ (e i) ξ : ℂ) ^ 2) * 𝓕⁻ g ξ := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, 0 < (c i + ε).re := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) i
    simpa using add_pos_of_nonneg_of_pos (hc i) hε
  have hinv {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ (Real.pi ^ 2 / z).re := by
    rw [← Complex.ofReal_pow, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_nonneg (sq_nonneg _) (div_nonneg hz (Complex.normSq_nonneg _))
  refine tendsto_nhds_unique (tendsto_integral_gaussian_mul e (c := fun ε i => c i + ε)
    (hpos.mono fun ε h i => (h i).le) (fun i => tendsto_add_ofReal (c i)) g) ?_
  refine Tendsto.congr' (hpos.mono fun ε h => (integral_gaussian_mul_of_pos e h g).symm) ?_
  exact (tendsto_finsetProd _ fun i _ => tendsto_pi_div_cpow (hc i) (hc0 i)).mul
    (tendsto_integral_gaussian_mul e (c := fun ε i => Real.pi ^ 2 / (c i + ε))
      (hpos.mono fun ε h i => hinv (h i).le)
      (fun i => tendsto_const_nhds.div (tendsto_add_ofReal (c i)) (hc0 i)) (𝓕⁻ g))

section Expansion

variable [DecidableEq ι]

/-- The differential operator of second order with the matrix `P` and constant coefficients. -/
def quadraticDerivative (P : Matrix ι ι ℝ) : Module.End ℝ 𝓢(EuclideanSpace ℝ ι, ℂ) where
  toFun g :=
    ∑ r, ∑ s, P r s • ∂_{EuclideanSpace.single r (1 : ℝ)} (∂_{EuclideanSpace.single s (1 : ℝ)} g)
  map_add' f g := by
    simp only [LineDeriv.lineDerivOp_add, smul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [LineDeriv.lineDerivOp_smul, Finset.smul_sum, RingHom.id_apply, smul_comm c]

/-- The inverse Fourier transform turns a derivative into a multiplication. -/
theorem fourierInv_lineDeriv (g : 𝓢(V, ℂ)) (v ξ : V) : (𝓕⁻ (∂_{v} g) : 𝓢(V, ℂ)) ξ =
    -(2 * Real.pi * Complex.I) * (inner ℝ ξ v : ℝ) * (𝓕⁻ g : 𝓢(V, ℂ)) ξ := by
  rw [SchwartzMap.fourierInv_lineDerivOp_eq]
  have h : (inner ℝ · v : V → ℝ).HasTemperateGrowth := by fun_prop
  simp [SchwartzMap.smulLeftCLM_apply_apply h, mul_assoc]

/-- The inverse Fourier transform turns derivatives into multiplications. -/
theorem fourierInv_quadraticDerivative (P : Matrix ι ι ℝ) (g : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (ξ : EuclideanSpace ℝ ι) : (𝓕⁻ (quadraticDerivative P g) : 𝓢(EuclideanSpace ℝ ι, ℂ)) ξ =
      (-4 * Real.pi ^ 2 * (ξ ⬝ᵥ P *ᵥ ξ) : ℝ) * (𝓕⁻ g : 𝓢(EuclideanSpace ℝ ι, ℂ)) ξ := by
  simp only [quadraticDerivative, LinearMap.coe_mk, AddHom.coe_mk, FourierTransform.fourierInv_sum,
    FourierTransform.fourierInv_smul, _root_.sum_apply, _root_.smul_apply, fourierInv_lineDeriv,
    EuclideanSpace.inner_single_right, dotProduct, mulVec, Finset.mul_sum]
  push_cast
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Complex.real_smul, conj_trivial]
  linear_combination 4 * Real.pi ^ 2 * P r t * ξ r * ξ t * (𝓕⁻ g : 𝓢(EuclideanSpace ℝ ι, ℂ)) ξ *
    Complex.I_sq

/-- The integral of the inverse Fourier transform is the value at the origin. -/
theorem integral_fourierInv (g : 𝓢(V, ℂ)) : ∫ ξ, (𝓕⁻ g : 𝓢(V, ℂ)) ξ = g 0 := by
  conv_rhs => rw [← FourierTransform.fourier_fourierInv_eq (F := 𝓢(V, ℂ)) g]
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp

/-- The exponential series of an imaginary number up to any order. -/
theorem norm_exp_I_mul_sub_sum_le (θ : ℝ) (n : ℕ) :
    ‖Complex.exp (Complex.I * θ) - ∑ k ∈ Finset.range n, (Complex.I * θ) ^ k / (k.factorial : ℂ)‖ ≤
      (1 + Real.exp 1) * |θ| ^ n := by
  have hI : ‖Complex.I * θ‖ = |θ| := by simp
  rcases le_total |θ| 1 with h | h
  · refine (Complex.norm_exp_sub_sum_le_norm_mul_exp _ n).trans ?_
    rw [hI, mul_comm]
    gcongr
    exact (Real.exp_le_exp.2 h).trans (le_add_of_nonneg_left zero_le_one)
  · have h1 : ‖∑ k ∈ Finset.range n, (Complex.I * θ) ^ k / (k.factorial : ℂ)‖ ≤
        Real.exp 1 * |θ| ^ n := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun k hk => ?_).trans ((Finset.sum_mul (Finset.range n)
        (fun k => 1 ^ k / (k.factorial : ℝ)) (|θ| ^ n)).symm.le.trans
          (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg zero_le_one n) (by positivity)))
      rw [norm_div, norm_pow, hI, Complex.norm_natCast, one_pow, one_div_mul_eq_div]
      gcongr
      exact (Finset.mem_range.1 hk).le
    have h2 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h3 : 1 ≤ |θ| ^ n := one_le_pow₀ h
    refine (norm_sub_le _ _).trans ?_
    rw [h2]
    linarith

/-- The eigenvalues of an invertible matrix are not zero. -/
theorem eigenvalues_ne_zero {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (hdet : S.det ≠ 0) (i : ι) :
    hS.eigenvalues i ≠ 0 := fun h => hdet (by
  rw [hS.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))

/-- The coordinates of the image of a vector in an eigenbasis. -/
theorem inner_eigenvectorBasis_mulVec {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (x : EuclideanSpace ℝ ι) (i : ι) : inner ℝ (hS.eigenvectorBasis i) (WithLp.toLp 2 (S *ᵥ x)) =
      hS.eigenvalues i * inner ℝ (hS.eigenvectorBasis i) x := by
  have hT : Sᵀ = S := isHermitian_iff_isSymm.1 hS
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hT,
    hS.mulVec_eigenvectorBasis, smul_dotProduct, dotProduct_comm]
  rfl

/-- The quadratic form of a symmetric matrix in an eigenbasis. -/
theorem dotProduct_mulVec_eq_sum {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (x : EuclideanSpace ℝ ι) :
    x ⬝ᵥ S *ᵥ x = ∑ i, hS.eigenvalues i * inner ℝ (hS.eigenvectorBasis i) x ^ 2 := by
  have h := hS.eigenvectorBasis.sum_inner_mul_inner x (WithLp.toLp 2 (S *ᵥ x))
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [inner_eigenvectorBasis_mulVec, real_inner_comm]
  ring

/-- The quadratic form of the inverse matrix in an eigenbasis. -/
theorem dotProduct_inv_mulVec_eq_sum {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (hdet : S.det ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    x ⬝ᵥ S⁻¹ *ᵥ x = ∑ i, inner ℝ (hS.eigenvectorBasis i) x ^ 2 / hS.eigenvalues i := by
  have hx : x = WithLp.toLp 2 (S *ᵥ (WithLp.toLp 2 (S⁻¹ *ᵥ x) : EuclideanSpace ℝ ι)) := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), one_mulVec]
  set w : EuclideanSpace ℝ ι := WithLp.toLp 2 (S⁻¹ *ᵥ x)
  have h : x ⬝ᵥ S⁻¹ *ᵥ x = w ⬝ᵥ S *ᵥ w :=
    (dotProduct_comm _ _).trans (congrArg (w.ofLp ⬝ᵥ ·) (congrArg WithLp.ofLp hx))
  rw [h, dotProduct_mulVec_eq_sum hS]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := eigenvalues_ne_zero hS hdet i
  rw [hx, inner_eigenvectorBasis_mulVec]
  field_simp

/-- **The oscillatory integral as an integral over the Fourier transform.**  The factor `G` is the
oscillatory Gaussian integral. -/
theorem integral_exp_quadratic_mul {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (hdet : S.det ≠ 0)
    {ħ : ℝ} (hħ : 0 < ħ) {G : ℂ} (hG : Tendsto (fun ε : ℝ => ∫ x : ι → ℝ,
      Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ S *ᵥ x : ℝ) - ε * (x ⬝ᵥ x : ℝ))) (𝓝[>] 0) (𝓝 G))
    (g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ S *ᵥ x : ℝ)) * g x =
      G * ∫ ξ : EuclideanSpace ℝ ι, Complex.exp (Complex.I *
          (-2 * Real.pi ^ 2 * ħ * (ξ ⬝ᵥ S⁻¹ *ᵥ ξ) : ℝ)) * (𝓕⁻ g : 𝓢(EuclideanSpace ℝ ι, ℂ)) ξ := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hne (i : ι) : (hS.eigenvalues i : ℂ) ≠ 0 := by exact_mod_cast eigenvalues_ne_zero hS hdet i
  have hc (i : ι) : 0 ≤ (-Complex.I * hS.eigenvalues i / (2 * ħ)).re := by
    rw [show -Complex.I * hS.eigenvalues i / (2 * ħ) =
      ((-(hS.eigenvalues i / (2 * ħ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have hc0 (i : ι) : -Complex.I * hS.eigenvalues i / (2 * ħ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hne i))
      (mul_ne_zero two_ne_zero hħ')
  have hG' : G = ∏ i, (Real.pi / (-Complex.I * hS.eigenvalues i / (2 * ħ)) : ℂ) ^ (1 / 2 : ℂ) := by
    refine tendsto_nhds_unique hG (Tendsto.congr' ?_
      (tendsto_finsetProd _ fun i _ => tendsto_pi_div_cpow (hc i) (hc0 i)))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [BVBFV.integral_exp_quadratic_damped hS ħ hε]
    exact Finset.prod_congr rfl fun i _ => by congr 2; ring
  have h := integral_gaussian_mul hS.eigenvectorBasis hc hc0 g
  rw [hG']
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h.trans
    (congrArg _ (integral_congr_ae (Eventually.of_forall fun ξ => ?_))))
  · refine congrArg (fun z => Complex.exp z * g x) ?_
    rw [dotProduct_mulVec_eq_sum hS]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · refine congrArg (fun z => Complex.exp z * (𝓕⁻ g : 𝓢(EuclideanSpace ℝ ι, ℂ)) ξ) ?_
    rw [dotProduct_inv_mulVec_eq_sum hS hdet]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hne i
    field_simp
    linear_combination (inner ℝ (hS.eigenvectorBasis i) ξ : ℂ) ^ 2 * Complex.I_sq

/-- The inverse Fourier transform turns powers of the operator into powers of its symbol. -/
theorem fourierInv_iterate_quadraticDerivative (P : Matrix ι ι ℝ) (g : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (k : ℕ) (ξ : EuclideanSpace ℝ ι) :
    (𝓕⁻ ((quadraticDerivative P ^ k) g) : 𝓢(EuclideanSpace ℝ ι, ℂ)) ξ =
      (-4 * Real.pi ^ 2 * (ξ ⬝ᵥ P *ᵥ ξ) : ℝ) ^ k * (𝓕⁻ g : 𝓢(EuclideanSpace ℝ ι, ℂ)) ξ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, fourierInv_quadraticDerivative, ih,
      ← mul_assoc, ← pow_succ']

/-- **The expansion of the integral over the Fourier transform.** -/
theorem norm_integral_sub_sum_le (P : Matrix ι ι ℝ) (g : 𝓢(EuclideanSpace ℝ ι, ℂ)) (n : ℕ) {ħ : ℝ}
    (hħ : 0 ≤ ħ) :
    ‖(∫ ξ : EuclideanSpace ℝ ι, Complex.exp (Complex.I *
        (-2 * Real.pi ^ 2 * ħ * (ξ ⬝ᵥ P *ᵥ ξ) : ℝ)) * (𝓕⁻ g : 𝓢(EuclideanSpace ℝ ι, ℂ)) ξ) -
      ∑ k ∈ Finset.range n, (Complex.I / 2) ^ k / (k.factorial : ℂ) * ħ ^ k *
        (quadraticDerivative P ^ k) g 0‖ ≤
      (1 + Real.exp 1) * (∫ ξ, ‖(𝓕⁻ ((quadraticDerivative P ^ n) g) :
        𝓢(EuclideanSpace ℝ ι, ℂ)) ξ‖) * (ħ / 2) ^ n := by
  set h : 𝓢(EuclideanSpace ℝ ι, ℂ) := 𝓕⁻ g
  set θ : EuclideanSpace ℝ ι → ℝ := fun ξ => -2 * Real.pi ^ 2 * ħ * (ξ ⬝ᵥ P *ᵥ ξ) with hθ
  have h1 (k : ℕ) (ξ : EuclideanSpace ℝ ι) : (Complex.I / 2) ^ k / (k.factorial : ℂ) * ħ ^ k *
      (𝓕⁻ ((quadraticDerivative P ^ k) g) : 𝓢(EuclideanSpace ℝ ι, ℂ)) ξ =
        (Complex.I * θ ξ) ^ k / (k.factorial : ℂ) * h ξ := by
    rw [fourierInv_iterate_quadraticDerivative]
    have h2 : (Complex.I * θ ξ) ^ k = (Complex.I / 2) ^ k * ħ ^ k *
        ((-4 * Real.pi ^ 2 * (ξ ⬝ᵥ P *ᵥ ξ) : ℝ) : ℂ) ^ k := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      simp only [hθ]
      push_cast
      ring
    rw [h2]
    ring
  have h2 : ∑ k ∈ Finset.range n, (Complex.I / 2) ^ k / (k.factorial : ℂ) * ħ ^ k *
      (quadraticDerivative P ^ k) g 0 = ∫ ξ, (∑ k ∈ Finset.range n,
        (Complex.I * θ ξ) ^ k / (k.factorial : ℂ)) * h ξ := by
    simp only [Finset.sum_mul, ← h1]
    rw [integral_finsetSum _ fun k _ => ((SchwartzMap.integrable _).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_fourierInv]
  have h3 : Integrable fun ξ => Complex.exp (Complex.I * θ ξ) * h ξ := by
    refine h.integrable.mono ?_ (Eventually.of_forall fun ξ => ?_)
    · have := h.continuous
      have : Continuous θ := by fun_prop
      exact (by fun_prop : Continuous fun ξ =>
        Complex.exp (Complex.I * θ ξ) * h ξ).aestronglyMeasurable
    · rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h4 : Integrable fun ξ => (∑ k ∈ Finset.range n,
      (Complex.I * θ ξ) ^ k / (k.factorial : ℂ)) * h ξ := by
    simp only [Finset.sum_mul, ← h1]
    exact integrable_finsetSum _ fun k _ => (SchwartzMap.integrable _).const_mul _
  rw [h2, ← integral_sub h3 h4]
  refine (norm_integral_le_of_norm_le (((SchwartzMap.integrable
    (𝓕⁻ ((quadraticDerivative P ^ n) g) : 𝓢(EuclideanSpace ℝ ι, ℂ))).norm.const_mul
      ((1 + Real.exp 1) * (ħ / 2) ^ n))) (Eventually.of_forall fun ξ => ?_)).trans_eq ?_
  · rw [← sub_mul, norm_mul, fourierInv_iterate_quadraticDerivative]
    refine (mul_le_mul_of_nonneg_right (norm_exp_I_mul_sub_sum_le _ n) (norm_nonneg _)).trans_eq ?_
    have h5 : |θ ξ| = ħ / 2 * |-4 * Real.pi ^ 2 * (ξ ⬝ᵥ P *ᵥ ξ)| := by
      rw [← abs_of_nonneg (div_nonneg hħ two_pos.le), ← abs_mul]
      exact congrArg _ (by ring)
    rw [h5, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    ring
  · rw [integral_const_mul]
    ring

/-- **Stationary phase with a quadratic phase.**  Let `G` be the oscillatory Gaussian integral of
the weight `exp (i xᵀSx / 2ħ)`.  Then the integral of the weight times a Schwartz function `g` is
the product of `G` and the terms `(iħ/2) ^ k / k! (∑ S⁻¹ r s ∂ r ∂ s) ^ k g(0)` of order less than
`n`, up to a constant times `G ħ ^ n`. -/
theorem norm_integral_exp_quadratic_mul_sub_le {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (hdet : S.det ≠ 0) {ħ : ℝ} (hħ : 0 < ħ) {G : ℂ} (hG : Tendsto (fun ε : ℝ => ∫ x : ι → ℝ,
      Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ S *ᵥ x : ℝ) - ε * (x ⬝ᵥ x : ℝ))) (𝓝[>] 0) (𝓝 G))
    (g : 𝓢(EuclideanSpace ℝ ι, ℂ)) (n : ℕ) :
    ‖(∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ S *ᵥ x : ℝ)) * g x) -
      G * ∑ k ∈ Finset.range n, (Complex.I / 2) ^ k / (k.factorial : ℂ) * ħ ^ k *
        (quadraticDerivative S⁻¹ ^ k) g 0‖ ≤
      ‖G‖ * ((1 + Real.exp 1) * (∫ ξ, ‖(𝓕⁻ ((quadraticDerivative S⁻¹ ^ n) g) :
        𝓢(EuclideanSpace ℝ ι, ℂ)) ξ‖) * (ħ / 2) ^ n) := by
  rw [integral_exp_quadratic_mul hS hdet hħ hG g, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_sub_sum_le S⁻¹ g n hħ.le) (norm_nonneg _)

end Expansion

end Supplements.StationaryPhase
