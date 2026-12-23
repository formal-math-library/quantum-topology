/-
Thick curves in affine coordinates.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Thick curves in affine coordinates

In coordinates `y` with `x = a + T y`, where `m T` is close to the identity and `m ≥ 1`, a thick
curve of width `ε` is a thick curve of width `m ε`.  For a suitable `T` the almost complex structure
at the point `a` becomes multiplication by `i`.

## Main results

* `EmbeddedContact.abs_det_le_pow`: the determinant of a map that stretches by at most `C`.
* `EmbeddedContact.IsThickCurve.affine`: the curve in new coordinates.
* `EmbeddedContact.exists_equiv_apply_smul`: the suitable `T`.
* `EmbeddedContact.IsNearlyStandard.affine`: the almost complex structure in new coordinates.
-/

open Complex MeasureTheory Metric Set Topology
open scoped ContDiff

namespace EmbeddedContact

/-- The determinant of a linear map that stretches vectors at most by the factor `C`. -/
theorem abs_det_le_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ y, ‖T y‖ ≤ C * ‖y‖) :
    |T.det| ≤ C ^ Module.finrank ℝ E := by
  borelize E
  have h : Measure.addHaar (T '' closedBall 0 1) ≤ Measure.addHaar (closedBall (0 : E) C) := by
    refine measure_mono (image_subset_iff.2 fun y hy => ?_)
    rw [mem_closedBall_zero_iff] at hy
    exact mem_closedBall_zero_iff.2 ((hT y).trans (mul_le_of_le_one_right hC hy))
  rw [Measure.addHaar_image_continuousLinearMap, Measure.addHaar_closedBall' _ _ hC,
    ENNReal.mul_le_mul_iff_left (measure_closedBall_pos _ _ one_pos).ne'
      measure_closedBall_lt_top.ne] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K ε m : ℝ} {U V Z s : Set (ℂ × ℂ)}
  {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {a : ℂ × ℂ} {T : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)}

theorem norm_le_div (hm : 0 < m) (hT : ∀ y, ‖m • T y - y‖ ≤ ‖y‖ / 2) :
    ‖T.toContinuousLinearMap‖ ≤ 2 / m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have h := norm_le_norm_sub_add (m • T y) y
  rw [norm_smul, Real.norm_of_nonneg hm.le] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' hm]
  change m * ‖T y‖ ≤ _
  linarith [hT y, norm_nonneg y]

theorem norm_symm_le (hm : 0 < m) (hT : ∀ y, ‖m • T y - y‖ ≤ ‖y‖ / 2) :
    ‖T.symm.toContinuousLinearMap‖ ≤ 2 * m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h := norm_le_norm_sub_add (T.symm x) (m • x)
  have h' := hT (T.symm x)
  rw [T.apply_symm_apply, norm_sub_rev] at h'
  rw [norm_smul, Real.norm_of_nonneg hm.le] at h
  change ‖T.symm x‖ ≤ _
  linarith

/-- Integrals in affine coordinates. -/
theorem integral_image_affine (hs : MeasurableSet s) (g : ℂ × ℂ → ℝ) :
    ∫ x in (fun y => a + T y) '' s, g x =
      |T.toContinuousLinearMap.det| * ∫ y in s, g (a + T y) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [← integral_const_mul]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun y _ => (T.toContinuousLinearMap.hasFDerivAt.const_add a).hasFDerivWithinAt)
    ((add_right_injective a).comp T.injective).injOn g

/-- The norm of a two-form in affine coordinates. -/
theorem norm_comp_le (hm : 0 < m) (hT : ∀ y, ‖m • T y - y‖ ≤ ‖y‖ / 2)
    (σ : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) :
    ‖σ.compContinuousLinearMap T.toContinuousLinearMap‖ ≤ 4 / m ^ 2 * ‖σ‖ := by
  refine (σ.norm_compContinuousLinearMap_le _).trans ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_div hm hT) 2
  rw [Fintype.card_fin, mul_comm]
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg σ)).trans_eq ?_
  ring

theorem comp_apply_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (σ : F [⋀^Fin 2]→L[ℝ] ℝ) (A : E →L[ℝ] F) (x y : E) :
    σ.compContinuousLinearMap A ![x, y] = σ ![A x, A y] :=
  congrArg σ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

theorem apply_smul_pair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : F [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (x y : F) : σ ![c • x, c • y] = c ^ 2 * σ ![x, y] := by
  have e : ![c • x, c • y] = fun i => c • ![x, y] i := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [e, σ.map_smul_univ (fun _ => c) ![x, y], Fin.prod_const, smul_eq_mul]

theorem norm_le_comp (hm : 0 < m) (hT : ∀ y, ‖m • T y - y‖ ≤ ‖y‖ / 2)
    (σ : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) :
    ‖σ‖ ≤ 4 * m ^ 2 * ‖σ.compContinuousLinearMap T.toContinuousLinearMap‖ := by
  have e : σ = (σ.compContinuousLinearMap T.toContinuousLinearMap).compContinuousLinearMap
      T.symm.toContinuousLinearMap := by
    ext v
    exact congrArg σ (funext fun i => (T.apply_symm_apply (v i)).symm)
  conv_lhs => rw [e]
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_symm_le hm hT) 2
  rw [Fintype.card_fin, mul_comm]
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq ?_
  ring

theorem abs_det_le (hm : 0 < m) (hT : ∀ y, ‖m • T y - y‖ ≤ ‖y‖ / 2) :
    |T.toContinuousLinearMap.det| ≤ 16 / m ^ 4 := by
  refine (abs_det_le_pow T.toContinuousLinearMap (C := 2 / m) (by positivity)
    fun y => (ContinuousLinearMap.le_of_opNorm_le _ (norm_le_div hm hT) y)).trans_eq ?_
  simp only [Module.finrank_prod, finrank_real_complex]
  ring

theorem one_le_abs_det (hm : 0 < m) (hT : ∀ y, ‖m • T y - y‖ ≤ ‖y‖ / 2) :
    1 ≤ 16 * m ^ 4 * |T.toContinuousLinearMap.det| := by
  have h := abs_det_le_pow T.symm.toContinuousLinearMap (C := 2 * m) (by positivity)
    fun y => (ContinuousLinearMap.le_of_opNorm_le _ (norm_symm_le hm hT) y)
  simp only [Module.finrank_prod, finrank_real_complex] at h
  have e : T.symm.toContinuousLinearMap.det * T.toContinuousLinearMap.det = 1 :=
    LinearEquiv.det_symm_mul_det T.toLinearEquiv
  rw [← abs_one, ← e, abs_mul]
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq ?_
  ring

/-- The mass in new coordinates is bounded by the mass. -/
theorem integral_norm_comp_le (hm : 0 < m) (hT : ∀ y, ‖m • T y - y‖ ≤ ‖y‖ / 2)
    (hs : MeasurableSet s) (hτ : IntegrableOn τ ((fun y => a + T y) '' s)) :
    ∫ y in s, ‖(τ (a + T y)).compContinuousLinearMap T.toContinuousLinearMap‖ ≤
      64 * m ^ 2 * ∫ x in (fun y => a + T y) '' s, ‖τ x‖ := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h1 := one_le_abs_det hm hT
  have hI : IntegrableOn (fun y => ‖τ (a + T y)‖) s := by
    have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
      (fun y _ => (T.toContinuousLinearMap.hasFDerivAt.const_add a).hasFDerivWithinAt)
      ((add_right_injective a).comp T.injective).injOn _).1 hτ.norm
    refine (integrable_const_mul_iff (isUnit_iff_ne_zero.2 fun h0 => ?_) _).1 h
    rw [h0] at h1
    linarith
  rw [integral_image_affine hs]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hI.const_mul (4 / m ^ 2))
    (ae_of_all _ fun y => norm_comp_le hm hT (τ (a + T y)))).trans ?_
  rw [integral_const_mul]
  have h0 : 0 ≤ ∫ y in s, ‖τ (a + T y)‖ := integral_nonneg fun _ => norm_nonneg _
  calc _ = 4 / m ^ 2 * (1 * ∫ y in s, ‖τ (a + T y)‖) := by rw [one_mul]
    _ ≤ 4 / m ^ 2 * ((16 * m ^ 4 * |T.toContinuousLinearMap.det|) * ∫ y in s, ‖τ (a + T y)‖) := by
      gcongr
    _ = _ := by field_simp; ring

/-- The mass is bounded by the mass in new coordinates. -/
theorem le_integral_norm_comp (hm : 0 < m) (hT : ∀ y, ‖m • T y - y‖ ≤ ‖y‖ / 2)
    (hs : MeasurableSet s) (hτ : IntegrableOn
      (fun y => (τ (a + T y)).compContinuousLinearMap T.toContinuousLinearMap) s) :
    m ^ 2 * ∫ x in (fun y => a + T y) '' s, ‖τ x‖ ≤
      64 * ∫ y in s, ‖(τ (a + T y)).compContinuousLinearMap T.toContinuousLinearMap‖ := by
  rw [integral_image_affine hs]
  have h := integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg (τ (a + T y)))
    (hτ.norm.const_mul (4 * m ^ 2)) (ae_of_all _ fun y => norm_le_comp hm hT (τ (a + T y)))
  rw [integral_const_mul] at h
  have h1 := abs_det_le hm hT
  have h0 : 0 ≤ ∫ y in s, ‖(τ (a + T y)).compContinuousLinearMap T.toContinuousLinearMap‖ :=
    integral_nonneg fun _ => norm_nonneg _
  calc _ ≤ m ^ 2 * (16 / m ^ 4 * (4 * m ^ 2 *
        ∫ y in s, ‖(τ (a + T y)).compContinuousLinearMap T.toContinuousLinearMap‖)) := by gcongr
    _ = _ := by field_simp; ring

/-- **Affine coordinates**: with `x = a + T y` and `m T` near the identity a thick curve of width
`ε` is one of width `m ε`. -/
theorem IsThickCurve.affine (h : IsThickCurve J K ε U Z τ) (hε : 0 < ε) (hU : IsOpen U)
    (hm : 1 ≤ m) (hT : ∀ y, ‖m • T y - y‖ ≤ ‖y‖ / 2) (hV : MapsTo (fun y => a + T y) V U) {K' : ℝ}
    (hK : 64 * K ≤ K') :
    IsThickCurve (fun y => T.symm.toContinuousLinearMap.comp
        ((J (a + T y)).comp T.toContinuousLinearMap)) K' (m * ε) V ((fun y => a + T y) ⁻¹' Z)
      fun y => (τ (a + T y)).compContinuousLinearMap T.toContinuousLinearMap := by
  have hm0 : 0 < m := one_pos.trans_le hm
  have hK0 (p) (hp : p ∈ V) : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (h.norm_le _ (hV hp))
    exact nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at h1) (by positivity)
  have hTx (x : ℂ × ℂ) : m * ‖T x‖ ≤ 2 * ‖x‖ := by
    have := T.toContinuousLinearMap.le_of_opNorm_le (norm_le_div hm0 hT) x
    rwa [div_mul_eq_mul_div, le_div_iff₀' hm0] at this
  have hsq (x y : ℂ × ℂ) : ‖T x‖ * ‖T y‖ ≤ 4 / m * (‖x‖ * ‖y‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hm0]
    have h1 := mul_le_mul (hTx x) (hTx y) (by positivity) (by positivity)
    have h2 := le_mul_of_one_le_left (b := m * (‖T x‖ * ‖T y‖)) (by positivity) hm
    linarith
  have hτ : ContDiffOn ℝ ∞ (fun y => (τ (a + T y)).compContinuousLinearMap
      T.toContinuousLinearMap) V :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin 2) (𝕜 := ℝ)
      T.toContinuousLinearMap).contDiff.comp_contDiffOn
      (h.contDiffOn.comp (contDiff_const.add T.contDiff).contDiffOn hV)
  refine ⟨hτ, fun p hp => ?_, fun p hp hpZ => ?_, fun p hp => ?_, fun p hp x => ?_,
    fun p hp x y => ?_, fun p hp hpV => ?_, fun p L hLV hLZ => ?_⟩
  · have hd := (h.contDiffOn.contDiffAt (hU.mem_nhds (hV hp))).differentiableAt (by simp)
    have hf (y : ℂ × ℂ) : fderiv ℝ (fun y => a + T y) y = T.toContinuousLinearMap :=
      (T.toContinuousLinearMap.hasFDerivAt.const_add a).fderiv
    have := extDeriv_pullback (x := p) (f := fun y => a + T y) hd
      (contDiff_const.add T.contDiff).contDiffAt (r := 2) (by simp)
    simp only [hf] at this
    rw [this, h.extDeriv_eq_zero _ (hV hp)]
    rfl
  · rw [h.eq_zero _ (hV hp) hpZ]
    rfl
  · have h1 := norm_comp_le hm0 hT (τ (a + T p))
    have h2 := h.norm_le _ (hV hp)
    calc _ ≤ 4 / m ^ 2 * (K / ε ^ 2) := h1.trans (by gcongr)
      _ = 4 * K / (m * ε) ^ 2 := by field_simp
      _ ≤ _ := by gcongr; linarith [hK0 p hp]
  · have e := comp_apply_pair (τ (a + T p)) T.toContinuousLinearMap x
      (T.symm (J (a + T p) (T x)))
    change _ = τ _ ![T x, T (T.symm _)] at e
    rw [T.apply_symm_apply] at e
    refine (neg_le_neg ?_).trans ((h.neg_le _ (hV hp) (T x)).trans_eq e.symm)
    have h1 := hK0 p hp
    calc _ = K / ε * (‖T x‖ * ‖T x‖) := by rw [sq]
      _ ≤ K / ε * (4 / m * (‖x‖ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (hsq x x) (by positivity)
      _ = 4 * K / (m * ε) * ‖x‖ ^ 2 := by field_simp
      _ ≤ _ := by gcongr; linarith
  · have e := comp_apply_pair (τ (a + T p)) T.toContinuousLinearMap
      (T.symm (J (a + T p) (T x))) (T.symm (J (a + T p) (T y)))
    have e' := comp_apply_pair (τ (a + T p)) T.toContinuousLinearMap x y
    change _ = τ _ ![T (T.symm _), T (T.symm _)] at e
    rw [T.apply_symm_apply, T.apply_symm_apply] at e
    have h1 := hK0 p hp
    calc _ = |τ (a + T p) ![J (a + T p) (T x), J (a + T p) (T y)] - τ (a + T p) ![T x, T y]| :=
          congrArg abs (congrArg₂ (· - ·) e e')
      _ ≤ K / ε * ‖T x‖ * ‖T y‖ := h.abs_sub_le _ (hV hp) _ _
      _ = K / ε * (‖T x‖ * ‖T y‖) := mul_assoc _ _ _
      _ ≤ K / ε * (4 / m * (‖x‖ * ‖y‖)) :=
          mul_le_mul_of_nonneg_left (hsq x y) (by positivity)
      _ = 4 * K / (m * ε) * ‖x‖ * ‖y‖ := by field_simp
      _ ≤ _ := by gcongr; linarith
  · have hTs (x : ℂ × ℂ) : ‖T.symm x‖ ≤ 2 * m * ‖x‖ :=
      T.symm.toContinuousLinearMap.le_of_opNorm_le (norm_symm_le hm0 hT) x
    have hTq (q : ℂ × ℂ) : ‖T.symm (q - a) - p‖ ≤ 2 * m * ‖q - (a + T p)‖ := by
      have e : T.symm (q - (a + T p)) = T.symm (q - a) - p := by
        rw [← sub_sub, map_sub T.symm (q - a), T.symm_apply_apply]
      exact e ▸ hTs (q - (a + T p))
    have hsub : closedBall (a + T p) (K * ε) ⊆ U := fun q hq => by
      rw [mem_closedBall_iff_norm] at hq
      have h0 : 0 ≤ K * ε := (norm_nonneg _).trans hq
      have := hV (hpV (mem_closedBall_iff_norm.2 ((hTq q).trans ?_)) : T.symm (q - a) ∈ V)
      · simpa using this
      · calc _ ≤ 64 * m * (K * ε) := by gcongr; norm_num
          _ = 64 * K * (m * ε) := by ring
          _ ≤ _ := by gcongr
    have h1 := h.le_integral _ hp hsub
    have h0 : 0 ≤ ∫ q in ball (a + T p) (K * ε), ‖τ q‖ := integral_nonneg fun _ => norm_nonneg _
    have hKp : 0 < K := by
      by_contra hK
      nlinarith [sq_pos_of_pos hε]
    have hs : (fun y => a + T y) '' ((fun y => a + T y) ⁻¹' ball (a + T p) (K * ε)) =
        ball (a + T p) (K * ε) := image_preimage_eq _ fun q => ⟨T.symm (q - a), by simp⟩
    have hsp : (fun y => a + T y) ⁻¹' ball (a + T p) (K * ε) ⊆ ball p (K' * (m * ε)) := by
      intro y hy
      have h3 := hTq (a + T y)
      rw [add_sub_cancel_left, T.symm_apply_apply] at h3
      refine mem_ball_iff_norm.2 (h3.trans_lt ?_)
      calc _ < 2 * m * (K * ε) := by gcongr; exact mem_ball_iff_norm.1 hy
        _ ≤ 64 * m * (K * ε) := by gcongr; norm_num
        _ = 64 * K * (m * ε) := by ring
        _ ≤ _ := by gcongr
    have hint := ((hτ.continuousOn.mono hpV).integrableOn_compact (μ := volume)
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hc : Continuous fun y => a + T y := continuous_const.add T.continuous
    have h2 := le_integral_norm_comp hm0 hT (hc.measurable measurableSet_ball) (hint.mono_set hsp)
    rw [hs] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hint.norm
      (ae_of_all _ fun _ => norm_nonneg _) hsp.eventuallyLE) (by norm_num))
    calc _ = m ^ 2 * ε ^ 2 := mul_pow _ _ _
      _ ≤ m ^ 2 * (K * ∫ q in ball (a + T p) (K * ε), ‖τ q‖) := by gcongr
      _ = K * (m ^ 2 * ∫ q in ball (a + T p) (K * ε), ‖τ q‖) := by ring
      _ ≤ K * (64 * _) := mul_le_mul_of_nonneg_left h3 hKp.le
      _ = 64 * K * _ := by rw [mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (integral_nonneg fun _ => norm_nonneg _)
  · have e (z : ℂ) : a + T (p + L z) = a + T p + T (L z) := by rw [map_add, add_assoc]
    obtain ⟨n, hn⟩ := h.exists_integral_eq (a + T p) (T.toContinuousLinearMap.comp L)
      (fun z hz => (e z).subst (motive := (· ∈ U)) (hV (hLV z hz)))
      fun z hz => (e z).subst (motive := (· ∉ Z)) (hLZ z hz)
    refine ⟨n, hn ▸ integral_congr_ae (ae_of_all _ fun z => ?_)⟩
    exact (comp_apply_pair _ _ _ _).trans (congrArg (fun q => τ q ![T (L 1), T (L I)]) (e z))

/-- A complex structure near multiplication by `i` is conjugate to it by a map near the identity,
or near division by `m`. -/
theorem exists_equiv_apply_smul {J₀ : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hJ : ∀ x, J₀ (J₀ x) = -x) {θ : ℝ}
    (hθ : θ ≤ 1 / 2) (h : ∀ x, ‖J₀ x - I • x‖ ≤ 2 * θ * ‖x‖) (hm : 0 < m) :
    ∃ T : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ), (∀ x, J₀ (T x) = T (I • x)) ∧
      ∀ y, ‖m • T y - y‖ ≤ θ * ‖y‖ := by
  let A : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (2 * m)⁻¹ • (.id ℝ _ - J₀.comp (I • ContinuousLinearMap.id ℝ (ℂ × ℂ)))
  have hA (y : ℂ × ℂ) : A y = (2 * m)⁻¹ • (y - J₀ (I • y)) := rfl
  have hI (y : ℂ × ℂ) : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
  have hAm (y : ℂ × ℂ) : ‖m • A y - y‖ ≤ θ * ‖y‖ := by
    have e : m • A y - y = -((1 / 2 : ℝ) • (J₀ (I • y) - I • I • y)) := by
      rw [hA, hI, smul_smul, mul_inv, mul_left_comm, mul_inv_cancel₀ hm.ne']
      module
    have h1 := h (I • y)
    rw [norm_smul I, norm_I, one_mul] at h1
    rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun y hy => norm_eq_zero.1 ?_
    have h1 := hAm y
    rw [hy, smul_zero, zero_sub, norm_neg] at h1
    nlinarith [norm_nonneg y]
  refine ⟨(LinearEquiv.ofInjectiveEndo (A : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) hinj).toContinuousLinearEquiv,
    fun x => ?_, hAm⟩
  change J₀ (A x) = A (I • x)
  rw [hA, hA, map_smul, map_sub, hJ, hI, map_neg]
  module

/-- The almost complex structure in affine coordinates. -/
theorem IsNearlyStandard.affine (h : IsNearlyStandard J K U) (hK : 0 ≤ K) (hm : 1 ≤ m)
    (hmK : 64 * K ≤ m) (hT : ∀ y, ‖m • T y - y‖ ≤ ‖y‖ / 2) (h0 : ∀ x, J a (T x) = T (I • x))
    {ρ : ℝ} (hρ : ρ ≤ 1) (hV : MapsTo (fun y => a + T y) (ball 0 ρ) U) {K' : ℝ} (hK' : 8 * K ≤ K') :
    IsNearlyStandard (fun y => T.symm.toContinuousLinearMap.comp
      ((J (a + T y)).comp T.toContinuousLinearMap)) K' (ball 0 ρ) := by
  have hm0 : 0 < m := one_pos.trans_le hm
  have hd (p q) (hp : p ∈ ball 0 ρ) (hq : q ∈ ball 0 ρ) :
      ‖T.symm.toContinuousLinearMap.comp ((J (a + T p)).comp T.toContinuousLinearMap) -
        T.symm.toContinuousLinearMap.comp ((J (a + T q)).comp T.toContinuousLinearMap)‖ ≤
      8 * K / m * ‖p - q‖ := by
    rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    have h1 := h.norm_sub_le _ _ (hV hp) (hV hq)
    have h2 := T.toContinuousLinearMap.le_of_opNorm_le (norm_le_div hm0 hT) (p - q)
    have e : a + T p - (a + T q) = T (p - q) := by rw [map_sub, add_sub_add_left_eq_sub]
    calc _ ≤ 2 * m * (K * (2 / m * ‖p - q‖) * (2 / m)) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_symm_le hm0 hT)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (h1.trans ?_)
              (norm_le_div hm0 hT) (norm_nonneg _) (by positivity))) (norm_nonneg _)
            (by positivity))
          exact mul_le_mul_of_nonneg_left (e ▸ h2) hK
      _ = _ := by field_simp; ring
  refine ⟨fun p hp x => ?_, fun p hp x => ?_, fun p q hp hq => (hd p q hp hq).trans ?_⟩
  · change T.symm (J _ (T (T.symm (J _ (T x))))) = -x
    rw [T.apply_symm_apply, h.apply_apply _ (hV hp), map_neg, T.symm_apply_apply]
  · have hp1 := mem_ball_zero_iff.1 hp
    have e : T.symm (J (a + T 0) (T x)) = I • x := by
      rw [map_zero, add_zero, h0, T.symm_apply_apply]
    have h1 := ContinuousLinearMap.le_of_opNorm_le _
      (hd p 0 hp (mem_ball_self ((norm_nonneg p).trans_lt hp1))) x
    rw [sub_apply] at h1
    change ‖_ - T.symm (J (a + T 0) (T x))‖ ≤ _ at h1
    rw [e, sub_zero] at h1
    refine h1.trans ?_
    have h2 : 8 * K / m ≤ 1 / 8 := by rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith
    calc _ ≤ 1 / 8 * 1 * ‖x‖ := by gcongr; linarith
      _ = _ := by ring
  · gcongr
    exact (div_le_self (by positivity) hm).trans hK'

end EmbeddedContact
