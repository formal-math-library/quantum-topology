/-
The curvature of the conformal metric of the unit ball.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.HyperboloidLength
import Canon.Lemmas.Riemannian.LocalModels

/-!
# The metric `(2 / (1 - |y|²))² ⟨·, ·⟩` of the unit ball

* `RefAgreement.Mostow.sectionalCurvature_eq_neg_one_of_conformal`: its sectional curvatures
  are `-1`.
-/

open Metric Set Filter
open scoped Topology ContDiff RealInnerProductSpace

-- Instances under the binders and subobjects here need the deeper synthesis of pending goals.
set_option maxSynthPendingDepth 3

noncomputable section

namespace RefAgreement.Mostow

open Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- The factor `1 - |y|²` is positive in the unit ball. -/
theorem one_sub_norm_sq_pos {y : E} (hy : ‖y‖ < 1) : 0 < 1 - ‖y‖ ^ 2 := by
  nlinarith [norm_nonneg y]

/-- The real inner product as a bilinear form, evaluated. -/
theorem innerForm_apply (a b : E) : (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ) a b = ⟪a, b⟫ :=
  rfl

/-- The derivative of `y ↦ (1 - |y|²)⁻¹`. -/
theorem hasFDerivAt_inv_one_sub_norm_sq {y : E} (hy : ‖y‖ < 1) :
    HasFDerivAt (fun z : E => (1 - ‖z‖ ^ 2)⁻¹)
      ((2 * ((1 - ‖y‖ ^ 2)⁻¹) ^ 2) • (innerSL ℝ y : E →L[ℝ] ℝ)) y := by
  have hn : HasFDerivAt (fun z : E => ‖z‖ ^ 2) (2 • (innerSL ℝ y : E →L[ℝ] ℝ)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  refine ((hasDerivAt_inv (one_sub_norm_sq_pos hy).ne').comp_hasFDerivAt y
    (hn.const_sub 1)).congr_fderiv ?_
  ext w
  simp [inv_pow]
  ring

/-- The derivative of the conformal metric of the ball. -/
theorem fderiv_conformal_apply {y : E} (hy : ‖y‖ < 1) (w a b : E) :
    fderiv ℝ (fun z : E => ((2 / (1 - ‖z‖ ^ 2)) ^ 2) •
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) y w a b =
      16 * (1 - ‖y‖ ^ 2)⁻¹ ^ 3 * ⟪y, w⟫ * ⟪a, b⟫ := by
  have hr := hasFDerivAt_inv_one_sub_norm_sq hy
  have hf : HasFDerivAt (fun z : E => (2 / (1 - ‖z‖ ^ 2)) ^ 2)
      ((16 * (1 - ‖y‖ ^ 2)⁻¹ ^ 3) • (innerSL ℝ y : E →L[ℝ] ℝ)) y := by
    simp only [div_eq_mul_inv]
    refine ((hr.const_mul 2).pow 2).congr_fderiv ?_
    ext v
    simp
    field_simp
    ring
  rw [(hf.smul_const (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)).fderiv]
  simp [innerForm_apply, mul_assoc]

variable [FiniteDimensional ℝ E]

/-- The Christoffel symbols of the conformal metric of the ball. -/
theorem christoffel_conformal {y : E} (hy : ‖y‖ < 1) (u v : E) :
    christoffel (fun z : E => ((2 / (1 - ‖z‖ ^ 2)) ^ 2) •
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) y u v =
      (2 * (1 - ‖y‖ ^ 2)⁻¹) • (⟪y, u⟫ • v + ⟪y, v⟫ • u - ⟪u, v⟫ • y) := by
  refine christoffel_eq_of_compatible
    (fun z a b => by simp [innerForm_apply, real_inner_comm b a])
    (isInvertible_of_pos _ fun a ha => ?_)
    (Γ := fun u v => (2 * (1 - ‖y‖ ^ 2)⁻¹) • (⟪y, u⟫ • v + ⟪y, v⟫ • u - ⟪u, v⟫ • y))
    (fun a b => by simp only [real_inner_comm a b]; module) ?_ u v
  · have := one_sub_norm_sq_pos hy
    simpa [innerForm_apply] using mul_pos (by positivity : (0 : ℝ) < (2 / (1 - ‖y‖ ^ 2)) ^ 2)
      (real_inner_self_pos.2 ha)
  intro w a b
  rw [fderiv_conformal_apply hy]
  simp only [smul_apply, smul_eq_mul, innerForm_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, RCLike.conj_to_real]
  rw [real_inner_comm y a, real_inner_comm a w, div_eq_mul_inv]
  generalize (1 - ‖y‖ ^ 2)⁻¹ = r
  ring

/-- **A metric equal to `(2 / (1 - |z|²))² ⟨·, ·⟩` near a point of the unit ball has sectional
curvature `-1` there.** -/
theorem sectionalCurvature_eq_neg_one_of_conformal {g : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E}
    (hy : ‖y‖ < 1)
    (hg : g =ᶠ[𝓝 y] fun z => ((2 / (1 - ‖z‖ ^ 2)) ^ 2) • (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ))
    {u v : E} (huv : LinearIndependent ℝ ![u, v]) : sectionalCurvature g y u v = -1 := by
  rw [LocalModels.sectionalCurvature_congr hg]
  set G : E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun z => ((2 / (1 - ‖z‖ ^ 2)) ^ 2) • (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ) with hG
  have hev : ∀ a b : E, (fun z => christoffel G z a b) =ᶠ[𝓝 y]
      fun z => (2 * (1 - ‖z‖ ^ 2)⁻¹) • (⟪z, a⟫ • b + ⟪z, b⟫ • a - ⟪a, b⟫ • z) := fun a b => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact christoffel_conformal hz a b
  have hd : ∀ a b c : E, fderiv ℝ (fun z : E => christoffel G z a b) y c =
      (4 * (1 - ‖y‖ ^ 2)⁻¹ ^ 2 * ⟪y, c⟫) • (⟪y, a⟫ • b + ⟪y, b⟫ • a - ⟪a, b⟫ • y) +
        (2 * (1 - ‖y‖ ^ 2)⁻¹) • (⟪c, a⟫ • b + ⟪c, b⟫ • a - ⟪a, b⟫ • c) := fun a b c => by
    rw [(hev a b).fderiv_eq]
    have hp : ∀ e : E, HasFDerivAt (fun z : E => ⟪z, e⟫) (innerSL ℝ e : E →L[ℝ] ℝ) y := fun e =>
      ((innerSL ℝ e : E →L[ℝ] ℝ).hasFDerivAt (x := y)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => real_inner_comm e z)
    have h : HasFDerivAt
        (fun z : E => (2 * (1 - ‖z‖ ^ 2)⁻¹) • (⟪z, a⟫ • b + ⟪z, b⟫ • a - ⟪a, b⟫ • z)) _ y :=
      ((hasFDerivAt_inv_one_sub_norm_sq hy).const_mul 2).smul
        ((((hp a).smul_const b).add ((hp b).smul_const a)).sub
          ((hasFDerivAt_id y).const_smul ⟪a, b⟫))
    rw [h.fderiv]
    simp only [smul_apply, add_apply, sub_apply, innerSL_apply_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [real_inner_comm a c, real_inner_comm b c]
    generalize (1 - ‖y‖ ^ 2)⁻¹ = r
    module
  have hgram := gram_pos (G y) (fun a b => by simp [hG, innerForm_apply, real_inner_comm b a])
    (fun a ha => by
      have := one_sub_norm_sq_pos hy
      simpa [hG, innerForm_apply] using mul_pos (by positivity : (0 : ℝ) < (2 / (1 - ‖y‖ ^ 2)) ^ 2)
        (real_inner_self_pos.2 ha)) huv
  have hr : (1 - ‖y‖ ^ 2)⁻¹ * (1 - ‖y‖ ^ 2) = 1 := inv_mul_cancel₀ (one_sub_norm_sq_pos hy).ne'
  unfold sectionalCurvature
  rw [div_eq_iff hgram.ne']
  unfold curvature
  rw [hd, hd, christoffel_conformal hy v u, christoffel_conformal hy u u, christoffel_conformal hy,
    christoffel_conformal hy]
  simp only [hG, smul_apply, smul_eq_mul, innerForm_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, RCLike.conj_to_real]
  rw [real_inner_comm u v, real_inner_comm y v, real_inner_comm y u, div_eq_mul_inv]
  rw [← real_inner_self_eq_norm_sq] at hr ⊢
  generalize (1 - ⟪y, y⟫)⁻¹ = r at hr ⊢
  linear_combination (16 : ℝ) * r ^ 3 * (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) * hr

end RefAgreement.Mostow
