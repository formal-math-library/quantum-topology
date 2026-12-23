import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Duality of the four-spin function of the Ising model

Let `x` be the cross ratio of four points of the sphere. Up to a power of `x` and `1 - x` the
four-spin function of the critical Ising model is `‖P x‖ ^ 2 + ‖M x‖ ^ 2` with the two blocks
`P x = √((1 + √(1 - x)) / 2)` and `M x = √x / (2 * P x)`. The first is the exchange of the
vacuum, holomorphic and nonzero at `x = 0`; the second is the exchange of the energy, `√x` times
such a function.

On the upper half plane, which touches the three degenerations `x = 0`, `x = 1` and `x = ∞`, the
same two functions of `1 - x` and of `1 / x` are constant combinations of `P x` and `M x`, up to the
common factor `x ^ (1 / 4)` at infinity. So the blocks of the three channels are three bases of one
space of functions, and the sum of their absolute squares is the same.
-/

open Complex

noncomputable section

namespace ComplementaryLemmas.IsingFourSpin

/-! ### The principal square root -/

/-- The square of the principal square root. -/
theorem sqrt_pow_two (z : ℂ) : z.sqrt ^ 2 = z := by
  simp [Complex.sqrt]

/-- A square root with positive real part is the principal one. -/
theorem sqrt_eq_of_pow_two_eq {w z : ℂ} (hw : 0 < w.re) (h : w ^ 2 = z) : z.sqrt = w := by
  rw [← h, Complex.sqrt, sq_cpow_two_inv hw]

/-- The principal square root has no negative real part. -/
theorem re_sqrt_nonneg (z : ℂ) : 0 ≤ z.sqrt.re := by
  rw [Complex.sqrt, cpow_inv_two_re]
  exact Real.sqrt_nonneg _

/-- Off the closed negative half line the principal square root has positive real part. -/
theorem re_sqrt_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < z.sqrt.re := by
  rw [Complex.sqrt, cpow_inv_two_re]
  refine Real.sqrt_pos.2 (half_pos ?_)
  rcases hz with h0 | h0
  · exact add_pos_of_nonneg_of_pos (norm_nonneg z) h0
  · have h1 : |z.re| < ‖z‖ := abs_re_lt_norm.2 h0
    linarith [neg_abs_le z.re]

/-- The imaginary parts of a number and of its principal square root have the same sign. -/
theorem im_eq_two_mul_re_sqrt_mul_im_sqrt (z : ℂ) : z.im = 2 * (z.sqrt.re * z.sqrt.im) := by
  conv_lhs => rw [← sqrt_pow_two z, pow_two, mul_im]
  ring

/-- Above the real line the principal square root lies above the real line. -/
theorem im_sqrt_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.sqrt.im := by
  rw [im_eq_two_mul_re_sqrt_mul_im_sqrt] at hz
  by_contra! h
  linarith [mul_nonneg (re_sqrt_nonneg z) (neg_nonneg.2 h)]

/-- Below the real line the principal square root lies below the real line. -/
theorem im_sqrt_neg {z : ℂ} (hz : z.im < 0) : z.sqrt.im < 0 := by
  rw [im_eq_two_mul_re_sqrt_mul_im_sqrt] at hz
  by_contra! h
  linarith [mul_nonneg (re_sqrt_nonneg z) h]

/-- The principal square root is holomorphic off the closed negative half line. -/
theorem analyticAt_sqrt {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ Complex.sqrt z :=
  analyticAt_id.cpow analyticAt_const hz

/-! ### The two blocks -/

/-- The block of the vacuum, `√((1 + √(1 - q)) / 2)`. -/
def vacuumBlock (q : ℂ) : ℂ := ((1 + (1 - q).sqrt) / 2).sqrt

/-- The block of the energy, `√q` divided by twice the block of the vacuum. -/
def energyBlock (q : ℂ) : ℂ := q.sqrt / (2 * vacuumBlock q)

/-- The number `(1 + √(1 - q)) / 2` lies in the right half plane. -/
theorem half_mem_slitPlane (q : ℂ) : (1 + (1 - q).sqrt) / 2 ∈ slitPlane := by
  refine Or.inl ?_
  have h := re_sqrt_nonneg (1 - q)
  have h2 : ((1 + (1 - q).sqrt) / 2).re = (1 + (1 - q).sqrt.re) / 2 := by
    simp
  rw [h2]
  linarith

/-- The block of the vacuum has positive real part. -/
theorem re_vacuumBlock_pos (q : ℂ) : 0 < (vacuumBlock q).re :=
  re_sqrt_pos (half_mem_slitPlane q)

/-- The block of the vacuum has no zeros. -/
theorem vacuumBlock_ne_zero (q : ℂ) : vacuumBlock q ≠ 0 := fun h => by
  simpa [h] using re_vacuumBlock_pos q

/-- The block of the vacuum is holomorphic off the real numbers `q ≥ 1`. -/
theorem analyticAt_vacuumBlock {q : ℂ} (hq : 1 - q ∈ slitPlane) : AnalyticAt ℂ vacuumBlock q := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => (1 - z).sqrt) q :=
    (analyticAt_sqrt hq).comp (f := fun z : ℂ => 1 - z) (analyticAt_const.sub analyticAt_id)
  have h2 : AnalyticAt ℂ (fun z : ℂ => (1 + (1 - z).sqrt) / 2) q :=
    (analyticAt_const.add h1).div_const
  exact (analyticAt_sqrt (half_mem_slitPlane q)).comp
    (f := fun z : ℂ => (1 + (1 - z).sqrt) / 2) h2

/-- Twice the product of the two blocks is `√q`. -/
theorem two_mul_vacuumBlock_mul_energyBlock (q : ℂ) :
    2 * vacuumBlock q * energyBlock q = q.sqrt :=
  mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (vacuumBlock_ne_zero q))

/-- The square of the block of the vacuum. -/
theorem vacuumBlock_pow_two (q : ℂ) : vacuumBlock q ^ 2 = (1 + (1 - q).sqrt) / 2 :=
  sqrt_pow_two _

/-- The square of the block of the energy. -/
theorem energyBlock_pow_two (q : ℂ) : energyBlock q ^ 2 = (1 - (1 - q).sqrt) / 2 := by
  have h0 := vacuumBlock_ne_zero q
  have h1 := vacuumBlock_pow_two q
  have h2 := sqrt_pow_two (1 - q)
  have h3 := congrArg (· ^ 2) (two_mul_vacuumBlock_mul_energyBlock q)
  simp only [mul_pow, sqrt_pow_two] at h3
  refine mul_left_cancel₀ (pow_ne_zero 2 h0) ?_
  linear_combination h3 / 4 - (1 - (1 - q).sqrt) / 2 * h1 + h2 / 4

/-- The squares of the two blocks add up to one. -/
theorem vacuumBlock_pow_two_add_energyBlock_pow_two (q : ℂ) :
    vacuumBlock q ^ 2 + energyBlock q ^ 2 = 1 := by
  rw [vacuumBlock_pow_two, energyBlock_pow_two]
  ring

/-- The difference of the squares of the two blocks is `√(1 - q)`. -/
theorem vacuumBlock_pow_two_sub_energyBlock_pow_two (q : ℂ) :
    vacuumBlock q ^ 2 - energyBlock q ^ 2 = (1 - q).sqrt := by
  rw [vacuumBlock_pow_two, energyBlock_pow_two]
  ring

/-! ### The three channels on the upper half plane -/

section UpperHalfPlane

variable {x : ℂ}

/-- The half of `1 - √(1 - x)` lies above the real line if `x` does. -/
theorem im_half_sub_pos (hx : 0 < x.im) : 0 < ((1 - (1 - x).sqrt) / 2).im := by
  have h : (1 - x).sqrt.im < 0 := im_sqrt_neg (by simpa using hx)
  rw [← ofReal_ofNat, div_ofReal_im, sub_im, one_im]
  linarith

/-- Over the upper half plane the block of the vacuum lies below the real line. -/
theorem im_vacuumBlock_neg (hx : 0 < x.im) : (vacuumBlock x).im < 0 := by
  have h := im_half_sub_pos hx
  refine im_sqrt_neg ?_
  rw [← ofReal_ofNat, div_ofReal_im] at h ⊢
  rw [sub_im] at h
  rw [add_im]
  linarith [one_im]

/-- Over the upper half plane the block of the energy is `√((1 - √(1 - x)) / 2)`. -/
theorem energyBlock_eq_sqrt (hx : 0 < x.im) : energyBlock x = ((1 - (1 - x).sqrt) / 2).sqrt := by
  have h0 := im_half_sub_pos hx
  have h1 := re_sqrt_pos (Or.inr h0.ne' : (1 - (1 - x).sqrt) / 2 ∈ slitPlane)
  have h2 := im_sqrt_pos h0
  have h3 := re_vacuumBlock_pos x
  have h4 := im_vacuumBlock_neg hx
  refine (div_eq_iff (mul_ne_zero two_ne_zero (vacuumBlock_ne_zero x))).2
    (sqrt_eq_of_pow_two_eq ?_ ?_)
  · have h5 (a b : ℂ) : (a * (2 * b)).re = 2 * (a.re * b.re - a.im * b.im) := by
      rw [mul_left_comm, ← ofReal_ofNat, re_ofReal_mul, mul_re]
    rw [h5]
    linarith [mul_pos h1 h3, mul_neg_of_pos_of_neg h2 h4]
  · rw [mul_pow, mul_pow, sqrt_pow_two, vacuumBlock_pow_two]
    linear_combination -(sqrt_pow_two (1 - x))

/-- Over the upper half plane the block of the energy has positive real part. -/
theorem re_energyBlock_pos (hx : 0 < x.im) : 0 < (energyBlock x).re := by
  rw [energyBlock_eq_sqrt hx]
  exact re_sqrt_pos (Or.inr (im_half_sub_pos hx).ne')

/-- Over the upper half plane the block of the energy lies above the real line. -/
theorem im_energyBlock_pos (hx : 0 < x.im) : 0 < (energyBlock x).im := by
  rw [energyBlock_eq_sqrt hx]
  exact im_sqrt_pos (im_half_sub_pos hx)

/-- The block of the vacuum in the channel `x = 1`. -/
theorem vacuumBlock_one_sub (hx : 0 < x.im) :
    vacuumBlock (1 - x) = (vacuumBlock x + energyBlock x) / (2 : ℂ).sqrt := by
  have h2 : (2 : ℂ).sqrt = (√2 : ℝ) := by
    refine sqrt_eq_of_pow_two_eq (by simp) ?_
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  refine sqrt_eq_of_pow_two_eq ?_ ?_
  · rw [h2, div_ofReal_re, add_re]
    exact div_pos (add_pos (re_vacuumBlock_pos x) (re_energyBlock_pos hx)) (by simp)
  · rw [div_pow, sqrt_pow_two, sub_sub_cancel, ← two_mul_vacuumBlock_mul_energyBlock x]
    linear_combination vacuumBlock_pow_two_add_energyBlock_pow_two x / 2

/-- The block of the energy in the channel `x = 1`. -/
theorem energyBlock_one_sub (hx : 0 < x.im) :
    energyBlock (1 - x) = (vacuumBlock x - energyBlock x) / (2 : ℂ).sqrt := by
  have h0 := vacuumBlock_ne_zero (1 - x)
  refine (div_eq_iff (mul_ne_zero two_ne_zero h0)).2 ?_
  rw [vacuumBlock_one_sub hx, ← vacuumBlock_pow_two_sub_energyBlock_pow_two]
  have h1 := sqrt_pow_two 2
  have h2 : (2 : ℂ).sqrt ≠ 0 := fun h => by simp [h] at h1
  field_simp
  rw [h1]
  ring

/-- The root of `1 - 1 / x` over the upper half plane. -/
theorem sqrt_one_sub_inv (hx : 0 < x.im) :
    (1 - x⁻¹).sqrt = I * (1 - x).sqrt / x.sqrt := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have h1 := im_sqrt_pos hx
  have h2 := re_sqrt_pos (Or.inr hx.ne' : x ∈ slitPlane)
  have h3 : (1 - x).im < 0 := by simpa using hx
  have h4 := re_sqrt_pos (Or.inr h3.ne : 1 - x ∈ slitPlane)
  have h5 := im_sqrt_neg h3
  have h6 : 0 < normSq x.sqrt := normSq_pos.2 fun h => by simp [h] at h1
  refine sqrt_eq_of_pow_two_eq ?_ ?_
  · rw [div_re, I_mul_re, I_mul_im]
    exact add_pos (div_pos (mul_pos (neg_pos.2 h5) h2) h6) (div_pos (mul_pos h4 h1) h6)
  · rw [div_pow, mul_pow, I_sq, sqrt_pow_two, sqrt_pow_two]
    field_simp
    ring

/-- The block of the vacuum in the channel `x = ∞`, times the fourth root of `x`. -/
theorem vacuumBlock_inv (hx : 0 < x.im) :
    x.sqrt.sqrt * vacuumBlock x⁻¹ = (1 + I) / 2 * (vacuumBlock x - I * energyBlock x) := by
  have h1 := im_sqrt_pos hx
  have h2 := re_sqrt_pos (Or.inr hx.ne' : x ∈ slitPlane)
  have h3 := im_sqrt_pos h1
  have h4 := re_sqrt_pos (Or.inr h1.ne' : x.sqrt ∈ slitPlane)
  have h0 : x.sqrt.sqrt ≠ 0 := fun h => by simp [h] at h3
  have h5 : 0 < normSq x.sqrt.sqrt := normSq_pos.2 h0
  have h6 : x.sqrt.sqrt.im < x.sqrt.sqrt.re := by
    rw [← sqrt_pow_two x.sqrt, pow_two, mul_re] at h2
    nlinarith
  rw [mul_comm, ← eq_div_iff h0]
  refine sqrt_eq_of_pow_two_eq ?_ ?_
  · rw [div_re, ← add_div]
    refine div_pos ?_ h5
    have h7 (p m : ℂ) : (1 + I) / 2 * (p - I * m) = (1 + I) * (p - I * m) / (2 : ℝ) := by
      push_cast
      ring
    rw [h7, div_ofReal_re, div_ofReal_im]
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, I_re, I_im, one_re, one_im]
    have h9 := add_pos (re_vacuumBlock_pos x) (im_energyBlock_pos hx)
    have h10 := sub_pos.2 ((im_vacuumBlock_neg hx).trans (re_energyBlock_pos hx))
    nlinarith [mul_pos h9 (add_pos h3 h4), mul_pos h10 (sub_pos.2 h6)]
  · have h7 : x.sqrt ≠ 0 := fun h => by simp [h] at h1
    have h8 (s : ℂ) : (1 + I * s / x.sqrt) / 2 * x.sqrt = (x.sqrt + I * s) / 2 := by
      field_simp
    rw [div_pow, sqrt_pow_two, sqrt_one_sub_inv hx, div_eq_iff h7, h8,
      ← vacuumBlock_pow_two_sub_energyBlock_pow_two, ← two_mul_vacuumBlock_mul_energyBlock x]
    linear_combination ((vacuumBlock x - I * energyBlock x) ^ 2 / 4
      - vacuumBlock x * energyBlock x + I * energyBlock x ^ 2 / 2) * I_sq

/-- The block of the energy in the channel `x = ∞`, times the fourth root of `x`. -/
theorem energyBlock_inv (hx : 0 < x.im) :
    x.sqrt.sqrt * energyBlock x⁻¹ = (1 - I) / 2 * (vacuumBlock x + I * energyBlock x) := by
  have h1 := im_sqrt_pos hx
  have h2 := re_sqrt_pos (Or.inr hx.ne' : x ∈ slitPlane)
  have h3 := im_sqrt_pos h1
  have h0 : x.sqrt.sqrt ≠ 0 := fun h => by simp [h] at h3
  have h4 : x.sqrt ≠ 0 := fun h => by simp [h] at h1
  have h5 : x⁻¹.sqrt = x.sqrt⁻¹ := by
    refine sqrt_eq_of_pow_two_eq ?_ (by rw [inv_pow, sqrt_pow_two])
    rw [inv_re]
    exact div_pos h2 (normSq_pos.2 h4)
  have h6 := two_mul_vacuumBlock_mul_energyBlock x⁻¹
  rw [h5, ← mul_eq_one_iff_eq_inv₀ h4] at h6
  refine mul_left_cancel₀ (mul_ne_zero h0 (vacuumBlock_ne_zero x⁻¹)) ?_
  conv_rhs => rw [vacuumBlock_inv hx]
  linear_combination h6 / 2 - vacuumBlock_pow_two_add_energyBlock_pow_two x / 2
    + vacuumBlock x⁻¹ * energyBlock x⁻¹ * sqrt_pow_two x.sqrt
    + ((vacuumBlock x ^ 2 - I ^ 2 * energyBlock x ^ 2) / 4 + energyBlock x ^ 2 / 2) * I_sq

/-- The blocks of a channel: the two blocks of `x`, of `1 - x`, and of `1 / x` times the fourth
root of `x`. -/
def channel : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![vacuumBlock, energyBlock],
    ![fun x => vacuumBlock (1 - x), fun x => energyBlock (1 - x)],
    ![fun x => x.sqrt.sqrt * vacuumBlock x⁻¹, fun x => x.sqrt.sqrt * energyBlock x⁻¹]]

/-- The sum of the absolute squares of the blocks is the same in the three channels. -/
theorem sum_norm_channel (hx : 0 < x.im) (k : Fin 3) :
    ∑ i, ‖channel k i x‖ ^ 2 = ‖vacuumBlock x‖ ^ 2 + ‖energyBlock x‖ ^ 2 := by
  have h (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    simpa only [pow_two] using parallelogram_law_with_norm ℝ a b
  fin_cases k
  · simp [channel]
  · have h2 : ‖(2 : ℂ).sqrt‖ ^ 2 = 2 := by
      rw [← norm_pow, sqrt_pow_two, norm_ofNat]
    simp only [channel, Fin.sum_univ_two, Matrix.cons_val, Fin.mk_one, vacuumBlock_one_sub hx,
      energyBlock_one_sub hx, norm_div, div_pow, h2]
    linarith [h (vacuumBlock x) (energyBlock x)]
  · have h2 : ‖(1 + I) / 2‖ ^ 2 = 1 / 2 := by
      have h3 : ((1 + I) / 2) ^ 2 = I / 2 := by linear_combination I_sq / 4
      rw [← norm_pow, h3, norm_div, norm_I, norm_ofNat]
    have h3 : ‖(1 - I) / 2‖ ^ 2 = 1 / 2 := by
      have h3 : ((1 - I) / 2) ^ 2 = -I / 2 := by linear_combination I_sq / 4
      rw [← norm_pow, h3, norm_div, norm_neg, norm_I, norm_ofNat]
    have h4 := h (vacuumBlock x) (I * energyBlock x)
    rw [norm_mul I, norm_I, one_mul] at h4
    simp only [channel, Fin.sum_univ_two, Matrix.cons_val, Fin.reduceFinMk, vacuumBlock_inv hx,
      energyBlock_inv hx, norm_mul, mul_pow, h2, h3]
    linarith

/-- The constant matrices that express the blocks of each channel by those of the first. -/
def mixing : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, (2 : ℂ).sqrt⁻¹ • !![1, 1; 1, -1],
    !![(1 + I) / 2, (1 - I) / 2; (1 - I) / 2, (1 + I) / 2]]

/-- On the upper half plane the blocks of each channel are constant combinations of those of the
first. -/
theorem channel_eq (hx : 0 < x.im) (k : Fin 3) (i : Fin 2) :
    channel k i x = ∑ j, mixing k i j * channel 0 j x := by
  fin_cases k <;> fin_cases i
  · simp [channel, mixing]
  · simp [channel, mixing]
  · simp [channel, mixing, vacuumBlock_one_sub hx]
    ring
  · simp [channel, mixing, energyBlock_one_sub hx]
    ring
  · simp [channel, mixing, vacuumBlock_inv hx]
    linear_combination -energyBlock x / 2 * I_sq
  · simp [channel, mixing, energyBlock_inv hx]
    linear_combination -energyBlock x / 2 * I_sq

end UpperHalfPlane

/-- The matrices between the channels are invertible. -/
theorem isUnit_mixing (k : Fin 3) : IsUnit (mixing k) := by
  have h2 : (2 : ℂ).sqrt ≠ 0 := fun h => by
    simpa [h] using sqrt_pow_two 2
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  fin_cases k
  · simp [mixing]
  · have h : (mixing 1).det = -2 * (2 : ℂ).sqrt⁻¹ ^ 2 := by
      simp [mixing, Matrix.det_fin_two]
      ring
    exact h ▸ mul_ne_zero (by simp) (pow_ne_zero 2 (inv_ne_zero h2))
  · have h : (mixing 2).det = I := by
      simp [mixing, Matrix.det_fin_two]
      ring
    exact h ▸ I_ne_zero

/-- The blocks of the three channels span the same space of functions on the upper half plane. -/
theorem span_channel (k : Fin 3) :
    Submodule.span ℂ (Set.range fun i (x : {x : ℂ | 0 < x.im}) => channel k i x) =
      Submodule.span ℂ (Set.range fun i (x : {x : ℂ | 0 < x.im}) => channel 0 i x) := by
  have h (i : Fin 2) : (fun x : {x : ℂ | 0 < x.im} => channel k i x) =
      ∑ j, mixing k i j • fun x : {x : ℂ | 0 < x.im} => channel 0 j x := by
    funext x
    simpa using channel_eq x.2 k i
  obtain ⟨a, ha⟩ := (isUnit_mixing k).exists_left_inv
  have h' (i : Fin 2) : (fun x : {x : ℂ | 0 < x.im} => channel 0 i x) =
      ∑ j, a i j • fun x : {x : ℂ | 0 < x.im} => channel k j x := by
    simp_rw [h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, ha, Matrix.one_apply, ite_smul, one_smul,
      zero_smul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
  · rw [h i]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · rw [h' i]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- On the upper half plane the two blocks of each channel are linearly independent. -/
theorem linearIndependent_channel (k : Fin 3) :
    LinearIndependent ℂ fun i (x : {x : ℂ | 0 < x.im}) => channel k i x := by
  have h0 : LinearIndependent ℂ fun i (x : {x : ℂ | 0 < x.im}) => channel 0 i x := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have h (x : ℂ) (hx : 0 < x.im) :
        (g 0 ^ 2 + g 1 ^ 2) ^ 2 * (1 - x) = (g 1 ^ 2 - g 0 ^ 2) ^ 2 := by
      have h1 : g 0 * vacuumBlock x + g 1 * energyBlock x = 0 := by
        simpa [channel] using congrFun hg ⟨x, hx⟩
      have h2 : (g 0 ^ 2 + g 1 ^ 2) * (1 - x).sqrt = g 1 ^ 2 - g 0 ^ 2 := by
        linear_combination 2 * (g 0 * vacuumBlock x - g 1 * energyBlock x) * h1
          - 2 * g 0 ^ 2 * vacuumBlock_pow_two x + 2 * g 1 ^ 2 * energyBlock_pow_two x
      rw [← h2, mul_pow, sqrt_pow_two]
    have h3 := h I (by simp)
    have h4 := h (2 * I) (by simp)
    have h5 : g 0 ^ 2 + g 1 ^ 2 = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.1 (mul_right_cancel₀ I_ne_zero ?_)
      linear_combination h3 - h4
    have h6 : g 1 ^ 2 - g 0 ^ 2 = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.1 ?_
      rw [← h3, h5]
      ring
    refine Fin.forall_fin_two.2 ⟨pow_eq_zero_iff two_ne_zero |>.1 ?_,
      pow_eq_zero_iff two_ne_zero |>.1 ?_⟩
    · linear_combination (h5 - h6) / 2
    · linear_combination (h5 + h6) / 2
  rw [linearIndependent_iff_card_eq_finrank_span] at h0 ⊢
  rw [h0, Set.finrank, Set.finrank, span_channel k]

end ComplementaryLemmas.IsingFourSpin
