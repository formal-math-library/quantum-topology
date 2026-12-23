/-
Normal forms of periodic linear Hamiltonian fields on the plane.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Normal forms of periodic linear fields

The flow `Φ` of a linear field `z ↦ i B(t) z` of period `T` on the plane, with symmetric `B(t)`,
keeps the area.  If no power of `Φ(T)` fixes a vector, then a periodic change of coordinates brings
the field to normal form.

## Main results

* `EmbeddedContact.Flat.exists_rotation`: linear maps which are rotations in some coordinates.
* `EmbeddedContact.Flat.exists_isNormalForm`: the normal form.
-/

open Complex
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

/-- The determinant of a real linear map of the plane. -/
theorem det_eq_inner (L : ℂ →L[ℝ] ℂ) : L.det = ⟪I * L 1, L I⟫ := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.inner]
  ring

private theorem apply_eq (L : ℂ →L[ℝ] ℂ) (z : ℂ) : L z = z.re • L 1 + z.im • L I := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp [Complex.re_add_im]

private theorem ext {L L' : ℂ →L[ℝ] ℂ} (h1 : L 1 = L' 1) (hI : L I = L' I) (z : ℂ) :
    L z = L' z := by
  rw [apply_eq, h1, hI, ← apply_eq]

/-- The linear map with given values on the basis. -/
private theorem exists_map (v w : ℂ) : ∃ A : ℂ →L[ℝ] ℂ, A 1 = v ∧ A I = w :=
  ⟨Complex.reCLM.smulRight v + Complex.imCLM.smulRight w, by simp, by simp⟩

section Algebra

variable {L : ℂ →L[ℝ] ℂ} (hd : L.det = 1)
include hd

/-- **Linear maps with small trace** are rotations in some coordinates. -/
theorem exists_rotation (h : |(L 1).re + (L I).im| < 2) :
    ∃ A : ℂ →L[ℝ] ℂ, A.det = 1 ∧ ∃ θ : ℝ, ∀ z, L (A z) = A (exp (θ * I) * z) := by
  obtain ⟨a, ha⟩ : ∃ a, a = (L 1).re := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (L 1).im := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (L I).re := ⟨_, rfl⟩
  obtain ⟨d, hd'⟩ : ∃ d, d = (L I).im := ⟨_, rfl⟩
  have hL1 : L 1 = ⟨a, c⟩ := Complex.ext ha.symm hc.symm
  have hLI : L I = ⟨b, d⟩ := Complex.ext hb.symm hd'.symm
  have h1 : a * d - b * c = 1 := by
    rw [det_eq_inner, hL1, hLI] at hd
    simp [Complex.inner] at hd
    linarith
  obtain ⟨C, hC⟩ : ∃ C, C = (a + d) / 2 := ⟨_, rfl⟩
  have hC1 : C ^ 2 < 1 := by
    rw [← ha, ← hd'] at h
    rw [hC, sq_lt_one_iff_abs_lt_one, abs_div, abs_two]
    linarith
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hC] at hC1
    nlinarith [sq_nonneg (a - d)]
  obtain ⟨σ, hσ, hσc⟩ : ∃ σ : ℝ, σ ^ 2 = 1 - C ^ 2 ∧ 0 < σ / c := by
    have h2 : 0 < √(1 - C ^ 2) := Real.sqrt_pos.2 (by linarith)
    have h3 : √(1 - C ^ 2) ^ 2 = 1 - C ^ 2 := Real.sq_sqrt (by linarith)
    rcases hc0.lt_or_gt with h | h
    · exact ⟨-√(1 - C ^ 2), by rw [neg_sq, h3], div_pos_of_neg_of_neg (by linarith) h⟩
    · exact ⟨_, h3, div_pos h2 h⟩
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσc
  obtain ⟨r, hr⟩ : ∃ r, r = √(σ / c) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = σ / c := by rw [hr, Real.sq_sqrt hσc.le]
  obtain ⟨A, hA1, hAI⟩ := exists_map (r : ℂ) ((r / σ : ℝ) * ⟨a - C, c⟩)
  refine ⟨A, ?_, arg ⟨C, σ⟩, fun z => ?_⟩
  · rw [det_eq_inner, hA1, hAI]
    simp [Complex.inner]
    field_simp
    rw [hr2]
    field_simp
  · have h2 : exp (arg ⟨C, σ⟩ * I) = ⟨C, σ⟩ := by
      have h3 := Complex.norm_mul_exp_arg_mul_I ⟨C, σ⟩
      have h4 : ‖(⟨C, σ⟩ : ℂ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
        linarith
      rwa [h4, ofReal_one, one_mul] at h3
    rw [h2]
    refine ext (L := L.comp A) (L' := A.comp ((⟨C, σ⟩ : ℂ) • ContinuousLinearMap.id ℝ ℂ)) ?_ ?_ z
    · show L (A 1) = A (⟨C, σ⟩ * 1)
      rw [apply_eq L, apply_eq A (_ * _), hA1, hAI, hL1, hLI]
      refine Complex.ext ?_ ?_ <;> simp
      · field_simp
        ring
      · field_simp
    · show L (A I) = A (⟨C, σ⟩ * I)
      rw [apply_eq L, apply_eq A (_ * _), hA1, hAI, hL1, hLI]
      refine Complex.ext ?_ ?_ <;> simp
      · field_simp
        linear_combination r * hσ - r * h1 - 2 * a * r * hC
      · field_simp
        linear_combination -2 * r * hC

/-- Real roots of the characteristic polynomial have eigenvectors. -/
theorem exists_eigenvector {m : ℝ} (h : m ^ 2 - ((L 1).re + (L I).im) * m + 1 = 0) :
    ∃ v, v ≠ 0 ∧ L v = m * v := by
  have h1 : LinearMap.det (L - m • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ).toLinearMap = 0 := by
    have h2 := det_eq_inner (L - m • ContinuousLinearMap.id ℝ ℂ)
    rw [det_eq_inner] at hd
    simp [Complex.inner] at hd h2
    refine h2.trans ?_
    linarith
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h1).ne'
  exact ⟨v, hv0, (sub_eq_zero.1 (LinearMap.mem_ker.1 hv)).trans (Complex.real_smul)⟩

/-- Linear maps with large trace are diagonal in some coordinates. -/
private theorem exists_diagonal (h : 2 ≤ |(L 1).re + (L I).im|) (hn : ∀ v, L (L v) = v → v = 0) :
    ∃ A : ℂ →L[ℝ] ℂ, A.det = 1 ∧ ∃ (k : ℤ) (s : ℝ), 0 < s ∧
      ∀ z, L (A z) = (-1 : ℝ) ^ k • A (Real.cosh s * z + Real.sinh s * starRingEnd ℂ z) := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (L 1).re + (L I).im := ⟨_, rfl⟩
  have hm1 {m : ℝ} (hm : m ^ 2 - τ * m + 1 = 0) : |m| ≠ 1 := fun h1 => by
    obtain ⟨v, hv0, hv⟩ := exists_eigenvector hd (hτ ▸ hm)
    refine hv0 (hn v ?_)
    rw [hv, ← Complex.real_smul, map_smul, hv, ← Complex.real_smul, smul_smul, ← abs_mul_abs_self,
      h1, one_mul, one_smul]
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℝ, m ^ 2 - τ * m + 1 = 0 ∧ 1 < |m| := by
    have h1 : √(τ ^ 2 - 4) ^ 2 = τ ^ 2 - 4 := Real.sq_sqrt (by
      rw [← hτ] at h
      rw [← sq_abs]
      nlinarith)
    have h2 : ((τ + √(τ ^ 2 - 4)) / 2) ^ 2 - τ * ((τ + √(τ ^ 2 - 4)) / 2) + 1 = 0 := by
      linear_combination h1 / 4
    set m := (τ + √(τ ^ 2 - 4)) / 2
    have h0 : m ≠ 0 := fun h0 => by simp [h0] at h2
    rcases (hm1 h2).lt_or_gt with h3 | h3
    · refine ⟨m⁻¹, ?_, ?_⟩
      · field_simp
        linear_combination h2
      · rw [abs_inv]
        exact (one_lt_inv₀ (abs_pos.2 h0)).2 h3
    · exact ⟨m, h2, h3⟩
  have h0 : m ≠ 0 := fun h0 => by simp [h0] at hm
  have hmi : m⁻¹ ^ 2 - τ * m⁻¹ + 1 = 0 := by
    field_simp
    linear_combination hm
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector hd (hτ ▸ hm)
  obtain ⟨w, hw0, hw⟩ := exists_eigenvector hd (hτ ▸ hmi)
  have hvw : ⟪I * v, w⟫ ≠ 0 := fun h1 => by
    have h2 : (w / v).im = 0 := by
      simp [Complex.inner] at h1
      rw [Complex.div_im, ← sub_div, div_eq_zero_iff]
      left
      linarith
    have h3 : w = (w / v).re • v := by
      rw [Complex.real_smul, Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 h2),
        div_mul_cancel₀ w hv0]
    have h4 : L w = m * w := by
      rw [h3, map_smul, hv, mul_smul_comm]
    have h5 := mul_right_cancel₀ hw0 (hw.symm.trans h4)
    have h6 : m⁻¹ = m := by exact_mod_cast h5
    have h7 := congrArg abs h6
    rw [abs_inv] at h7
    exact (h7.symm.trans_lt (inv_lt_one_of_one_lt₀ hm')).not_gt hm'
  obtain ⟨A, hA1, hAI⟩ := exists_map v (⟪I * v, w⟫⁻¹ • w)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (-1 : ℝ) ^ k * |m| = m := by
    rcases h0.lt_or_gt with h1 | h1
    · exact ⟨1, by simp [abs_of_neg h1]⟩
    · exact ⟨0, by simp [abs_of_pos h1]⟩
  refine ⟨A, by rw [det_eq_inner, hA1, hAI, inner_smul_right, inv_mul_cancel₀ hvw], k, Real.log |m|,
    Real.log_pos hm', ext (L := L.comp A) (L' := (-1 : ℝ) ^ k • A.comp
      ((Real.cosh (Real.log |m|) : ℂ) • ContinuousLinearMap.id ℝ ℂ +
        (Real.sinh (Real.log |m|) : ℂ) • (conjCLE : ℂ →L[ℝ] ℂ))) ?_ ?_⟩
  · show L (A 1) = (-1 : ℝ) ^ k • A (_ * 1 + _ * starRingEnd ℂ 1)
    have h1 : (Real.cosh (Real.log |m|) : ℂ) * 1 + Real.sinh (Real.log |m|) * starRingEnd ℂ 1 =
        |m| • 1 := by
      rw [map_one, mul_one, mul_one, ← ofReal_add, Real.cosh_add_sinh, Real.exp_log (abs_pos.2 h0),
        Complex.real_smul, mul_one]
    rw [h1, map_smul, hA1, hv, smul_smul, hk, Complex.real_smul]
  · show L (A I) = (-1 : ℝ) ^ k • A (_ * I + _ * starRingEnd ℂ I)
    have h1 : (Real.cosh (Real.log |m|) : ℂ) * I + Real.sinh (Real.log |m|) * starRingEnd ℂ I =
        |m|⁻¹ • I := by
      rw [conj_I, mul_neg, ← sub_eq_add_neg, ← sub_mul, ← ofReal_sub, Real.cosh_sub_sinh,
        Real.exp_neg, Real.exp_log (abs_pos.2 h0), Complex.real_smul]
    have h2 : (-1 : ℝ) ^ k * |m|⁻¹ = m⁻¹ := by
      conv_rhs => rw [← hk, mul_inv, ← inv_zpow, inv_neg_one]
    rw [h1, map_smul, hAI, map_smul, hw, smul_smul, h2, ← Complex.real_smul, smul_comm]

end Algebra

variable {T : ℝ} {B : ℝ → ℂ →L[ℝ] ℂ}

/-- Solutions of the linear equation keep the area. -/
private theorem inner_eq (hs : ∀ t v w, ⟪B t v, w⟫ = ⟪v, B t w⟫) {x y : ℝ → ℂ}
    (hx : ∀ t, HasDerivAt x (I * B t (x t)) t) (hy : ∀ t, HasDerivAt y (I * B t (y t)) t) (t : ℝ) :
    ⟪I * x t, y t⟫ = ⟪I * x 0, y 0⟫ := by
  have h (t : ℝ) : HasDerivAt (fun t => ⟪I * x t, y t⟫) 0 t := by
    refine (((hx t).const_mul I).inner ℝ (hy t)).congr_deriv ?_
    have h1 : ⟪I * x t, I * B t (y t)⟫ = ⟪x t, B t (y t)⟫ := by
      simp [Complex.inner]
    have h2 : ⟪I * (I * B t (x t)), y t⟫ = -⟪B t (x t), y t⟫ := by
      rw [← mul_assoc, I_mul_I, neg_one_mul, inner_neg_left]
    rw [h1, h2, hs, add_neg_cancel]
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

section Flow

variable {Φ : ℝ → ℂ →L[ℝ] ℂ} (hs : ∀ t v w, ⟪B t v, w⟫ = ⟪v, B t w⟫)
  (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ t, HasDerivAt Φ (I • (B t).comp (Φ t)) t)
include hΦ

private theorem hasDerivAt_apply (t : ℝ) (v : ℂ) :
    HasDerivAt (fun t => Φ t v) (I * B t (Φ t v)) t :=
  ((hΦ t).clm_apply (hasDerivAt_const t v)).congr_deriv (by simp)

private theorem contDiff_flow (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ Φ := by
  have hd : deriv Φ = fun t => I • (B t).comp (Φ t) := funext fun t => (hΦ t).deriv
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt)
  | succ n ih =>
    have h1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) Φ := contDiff_succ_iff_deriv.2
      ⟨fun t => (hΦ t).differentiableAt, by simp,
        hd ▸ ((hB.of_le (by exact_mod_cast le_top)).clm_comp ih).const_smul I⟩
    exact_mod_cast h1

include hs h0

private theorem inner_flow (t : ℝ) (v w : ℂ) : ⟪I * Φ t v, Φ t w⟫ = ⟪I * v, w⟫ := by
  have h := inner_eq hs (hasDerivAt_apply hΦ · v) (hasDerivAt_apply hΦ · w) t
  simpa [h0] using h

/-- The flow keeps the area. -/
theorem det_flow (t : ℝ) : (Φ t).det = 1 := by
  rw [det_eq_inner, inner_flow hs h0 hΦ]
  simp

private theorem flow_add (hp : Function.Periodic B T) (t : ℝ) (v : ℂ) :
    Φ (t + T) v = Φ t (Φ T v) := by
  have h1 (t : ℝ) : HasDerivAt (fun t => Φ (t + T) v) (I * B t (Φ (t + T) v)) t := by
    rw [← hp t]
    exact (hasDerivAt_apply hΦ (t + T) v).comp_add_const t T
  have h2 (w : ℂ) : ⟪I * (Φ (t + T) v - Φ t (Φ T v)), Φ t w⟫ = 0 := by
    have h3 := inner_eq hs h1 (hasDerivAt_apply hΦ · w) t
    simp only [zero_add, h0, ContinuousLinearMap.id_apply] at h3
    rw [mul_sub, inner_sub_left, inner_flow hs h0 hΦ, h3, sub_self]
  have h3 : Function.Surjective (Φ t) := by
    refine (LinearMap.injective_iff_surjective (f := (Φ t).toLinearMap)).1
      ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
    have h4 := inner_flow hs h0 hΦ t (-I * w) w
    rw [show Φ t w = 0 from hw, inner_zero_right, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
      at h4
    exact inner_self_eq_zero.1 h4.symm
  obtain ⟨w, hw⟩ := h3 (I * (Φ (t + T) v - Φ t (Φ T v)))
  have h4 := h2 w
  rw [hw, inner_self_eq_zero, mul_eq_zero, or_iff_right I_ne_zero] at h4
  exact sub_eq_zero.1 h4

/-- A normal form of the flow after one period gives a normal form of the field. -/
private theorem exists_periodic (hB : ContDiff ℝ ∞ B) (hp : Function.Periodic B T)
    {A : ℂ →L[ℝ] ℂ} (hA : A.det = 1) {V B' : ℝ → ℂ →L[ℝ] ℂ} (hB' : IsNormalForm T B')
    (hV : ContDiff ℝ ∞ V) (hVd : ∀ t, (V t).det = 1)
    (hV' : ∀ t z, HasDerivAt (fun t => V t z) (-V t (I * B' t z)) t)
    (hAV : ∀ t z, Φ T (A (V (t + T) z)) = A (V t z)) :
    ∃ U : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ U ∧ Function.Periodic U T ∧ (∀ t, (U t).det = 1) ∧
      ∃ B', IsNormalForm T B' ∧ ∀ t z, I * B t (U t z) = deriv U t z + U t (I * B' t z) := by
  have hU : ContDiff ℝ ∞ fun t => (Φ t).comp (A.comp (V t)) :=
    (contDiff_flow hΦ hB).clm_comp (contDiff_const.clm_comp hV)
  refine ⟨fun t => (Φ t).comp (A.comp (V t)), hU, fun t => ContinuousLinearMap.ext fun z => ?_,
    fun t => ?_, B', hB', fun t z => ?_⟩
  · exact (flow_add hs h0 hΦ hp t _).trans (congrArg (Φ t) (hAV t z))
  · have h1 (L L' : ℂ →L[ℝ] ℂ) : (L.comp L').det = L.det * L'.det := LinearMap.det_comp _ _
    rw [h1, h1, hA, hVd, det_flow hs h0 hΦ, one_mul, one_mul]
  · have h1 := ((hU.differentiable (by simp) t).hasDerivAt.clm_apply (hasDerivAt_const t z)).unique
      ((hΦ t).clm_apply (A.hasFDerivAt.comp_hasDerivAt t (hV' t z)))
    simp at h1
    simp [h1]

end Flow

/-- **Normal forms** of periodic linear fields without periodic solutions. -/
theorem exists_isNormalForm {T : ℝ} (hT : 0 < T) {B : ℝ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B)
    (hp : Function.Periodic B T) (hs : ∀ t v w, ⟪B t v, w⟫ = ⟪v, B t w⟫) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ t, HasDerivAt Φ (I • (B t).comp (Φ t)) t)
    (hn : ∀ k : ℕ, 0 < k → ∀ v, Φ (k * T) v = v → v = 0) :
    ∃ U : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ U ∧ Function.Periodic U T ∧ (∀ t, (U t).det = 1) ∧
      ∃ B', IsNormalForm T B' ∧ ∀ t z, I * B t (U t z) = deriv U t z + U t (I * B' t z) := by
  have hd := det_flow hs h0 hΦ T
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  have hc : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := ofRealCLM.contDiff
  have he (c : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => exp (c * t)) (exp (c * t) * c) t :=
    ((hasDerivAt_id t).ofReal_comp.const_mul c).cexp.congr_deriv (by simp)
  rcases lt_or_ge |(Φ T 1).re + (Φ T I).im| 2 with h | h
  · obtain ⟨A, hA, θ, hθ⟩ := exists_rotation hd h
    have h1 : ContDiff ℝ ∞ fun t : ℝ => exp (-(θ / T) * I * t) := by fun_prop
    refine exists_periodic hs h0 hΦ hB hp hA (B' := fun _ => ((θ / T : ℝ) : ℂ) • .id ℝ ℂ)
      (V := fun t => exp (-(θ / T) * I * t) • .id ℝ ℂ) (.inl ⟨θ / T, fun t z => rfl⟩)
      (h1.smul contDiff_const) (fun t => ?_)
      (fun t z => ((he _ t).mul_const z).congr_deriv ?_) fun t z => ?_
    · have h2 : ‖exp (-(θ / T) * I * t)‖ = 1 := by
        rw [mul_right_comm]
        exact_mod_cast norm_exp_ofReal_mul_I (-(θ / T) * t)
      rw [det_eq_inner]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      rw [mul_comm I, real_inner_self_eq_norm_sq, norm_mul, h2, norm_I, one_mul, one_pow]
    · simp
      ring
    · rw [hθ]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [← mul_assoc, ← exp_add]
      congr 3
      push_cast
      field_simp
      ring
  · obtain ⟨A, hA, k, s, hs0, hA'⟩ := exists_diagonal hd h fun v hv => hn 2 two_pos v <| by
      rw [Nat.cast_two, two_mul, flow_add hs h0 hΦ hp, hv]
    set κ : ℂ := (Real.pi * k / T : ℝ) * I
    have h1 (c : ℂ) : ContDiff ℝ ∞ fun t : ℝ => exp (c * t) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun t : ℝ => (Real.cosh (s / T * t) : ℂ) :=
      ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))
    have h3 : ContDiff ℝ ∞ fun t : ℝ => (Real.sinh (s / T * t) : ℂ) :=
      ofRealCLM.contDiff.comp (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))
    have h4 (t : ℝ) : HasDerivAt (fun t : ℝ => (Real.cosh (s / T * t) : ℂ))
        (s / T * Real.sinh (s / T * t) : ℝ) t :=
      (((Real.hasDerivAt_cosh _).comp t ((hasDerivAt_id t).const_mul (s / T))).congr_deriv
        (by simp [mul_comm])).ofReal_comp
    have h5 (t : ℝ) : HasDerivAt (fun t : ℝ => (Real.sinh (s / T * t) : ℂ))
        (s / T * Real.cosh (s / T * t) : ℝ) t :=
      (((Real.hasDerivAt_sinh _).comp t ((hasDerivAt_id t).const_mul (s / T))).congr_deriv
        (by simp [mul_comm])).ofReal_comp
    have h6 (t : ℝ) : exp (κ * t) * exp (-κ * t) = 1 := by
      rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
    have h7 (t : ℝ) : starRingEnd ℂ (exp (κ * t)) = exp (-κ * t) := by
      rw [← exp_conj]
      simp [κ]
    refine exists_periodic hs h0 hΦ hB hp hA
      (B' := fun t => ((Real.pi * k / T : ℝ) : ℂ) • .id ℝ ℂ -
        (I * (s / T : ℝ) * exp (κ * t) ^ 2) • (conjCLE : ℂ →L[ℝ] ℂ))
      (V := fun t => (Real.cosh (s / T * t) * exp (-κ * t)) • .id ℝ ℂ -
        (Real.sinh (s / T * t) * exp (κ * t)) • (conjCLE : ℂ →L[ℝ] ℂ))
      (.inr ⟨k, s / T, div_pos hs0 hT, fun t z => ?_⟩)
      (((h2.mul (h1 (-κ))).smul contDiff_const).sub ((h3.mul (h1 κ)).smul contDiff_const))
      (fun t => ?_) (fun t z => ?_) fun t z => ?_
    · have h8 : exp (κ * t) ^ 2 = exp (2 * Real.pi * k * t / T * I) := by
        rw [sq, ← exp_add]
        congr 1
        simp [κ]
        ring
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, h8]
      simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply]
      linear_combination -(s / T : ℝ) * exp (2 * Real.pi * k * t / T * I) * starRingEnd ℂ z * I_sq
    · rw [det_eq_inner]
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one, conj_I, mul_one]
      have h8 := Real.cosh_sq_sub_sinh_sq (s / T * t)
      have h9 := h6 t
      rw [← h7] at h9 ⊢
      generalize exp (κ * t) = E at h9 ⊢
      generalize Real.cosh (s / T * t) = c at h8 ⊢
      generalize Real.sinh (s / T * t) = d at h8 ⊢
      rw [mul_conj, normSq_apply] at h9
      have h10 : E.re * E.re + E.im * E.im = 1 := by exact_mod_cast h9
      simp [Complex.inner]
      linear_combination (c ^ 2 - d ^ 2) * h10 + h8
    · simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply]
      refine ((((h4 t).mul (he (-κ) t)).mul_const z).sub
        (((h5 t).mul (he κ t)).mul_const (starRingEnd ℂ z))).congr_deriv ?_
      simp only [map_sub, map_mul, map_pow, h7, conj_ofReal, conj_I, conj_conj]
      push_cast
      have h8 := h6 t
      have h9 : κ = Real.pi * k / T * I := by simp [κ]
      generalize exp (κ * t) = E at h8 ⊢
      generalize exp (-κ * t) = F at h8 ⊢
      generalize cosh (s / T * t) = c
      generalize sinh (s / T * t) = d
      generalize starRingEnd ℂ z = w
      rw [h9]
      linear_combination (s / T * c * E * w - s / T * d * F * z) * h8 -
        (s / T * c * F * E ^ 2 * w - s / T * d * E * F ^ 2 * z) * I_sq
    · rw [hA', ← map_smul]
      congr 1
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply]
      have h8 : exp (κ * T) = ((-1 : ℝ) ^ k : ℝ) := by
        have h9 : κ * T = k * (Real.pi * I) := by
          simp [κ]
          field_simp
        rw [h9, exp_int_mul, exp_pi_mul_I]
        push_cast
        rfl
      have h9 : exp (-κ * T) = ((-1 : ℝ) ^ k : ℝ) := by rw [← h7, h8, conj_ofReal]
      have h10 : s / T * (t + T) = s / T * t + s := by field_simp
      have h12 : (((-1 : ℝ) ^ k : ℝ) : ℂ) ^ 2 = 1 := by
        rw [← ofReal_pow, ← zpow_natCast, zpow_comm]
        simp
      have h13 : (Real.cosh s : ℂ) ^ 2 - (Real.sinh s : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cosh_sq_sub_sinh_sq s
      have h14 (c : ℂ) : exp (c * (t + T : ℝ)) = exp (c * t) * exp (c * T) := by
        rw [← exp_add]
        push_cast
        ring_nf
      rw [h10, Real.cosh_add, Real.sinh_add, h14, h14, h8, h9, ← h7]
      simp only [map_add, map_sub, map_mul, conj_ofReal, conj_conj, Complex.real_smul, ofReal_add,
        ofReal_mul]
      generalize exp (κ * t) = E
      generalize starRingEnd ℂ E = F
      generalize starRingEnd ℂ z = w
      generalize (((-1 : ℝ) ^ k : ℝ) : ℂ) = ε at h12 ⊢
      generalize (Real.cosh s : ℂ) = C at h13 ⊢
      generalize (Real.sinh s : ℂ) = S at h13 ⊢
      generalize (Real.cosh (s / T * t) : ℂ) = c
      generalize (Real.sinh (s / T * t) : ℂ) = d
      linear_combination (c * F * z - d * E * w) * (h12 * (C ^ 2 - S ^ 2) + h13)

end EmbeddedContact.Flat
