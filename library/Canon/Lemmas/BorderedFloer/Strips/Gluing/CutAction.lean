/-
Slow functions of the time acting on a neck.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Cutoffs
import Canon.Lemmas.FloerAnalysis.GLUA.JetSpace

/-!
# Cut-offs as operators on a neck

A slow function of the time multiplies maps in `L^p` of a cylinder and, by the product rule, the
jets in a jet space.  Both are homomorphisms of algebras, bounded by the bounds of the function
and its slope, and translation in time carries the multiplication by a function to that by the
translated function.

## Main definitions

* `BorderedFloer.Strips.Gluing.timeTranslate`: translation of slow functions.
* `BorderedFloer.Strips.Gluing.timeMul`: the action on `L^p`.
* `BorderedFloer.Strips.Gluing.jetMul`: the action on a jet space.
-/

open scoped ENNReal ContDiff
open MeasureTheory FloerAnalysis.GLUA

noncomputable section

namespace BorderedFloer.Strips.Gluing

/-- The slow function `f (· + c)`. -/
def timeTranslate (c : ℝ) : slowFunctions →ₐ[ℝ] slowFunctions where
  toFun f := ⟨fun t => (f : ℝ → ℝ) (t + c), by
    obtain ⟨hf, C, hC⟩ := f.2
    exact ⟨hf.comp (contDiff_id.add contDiff_const), C, fun t => by
      rw [deriv_comp_add_const]; exact hC (t + c)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem coe_timeTranslate (c : ℝ) (f : slowFunctions) (t : ℝ) :
    (timeTranslate c f : ℝ → ℝ) t = (f : ℝ → ℝ) (t + c) :=
  rfl

variable {S : Type*} [MeasurableSpace S] {μ : Measure (S × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fact (1 ≤ p)] in
/-- The field of multiplication by a slow function of the time. -/
theorem isBoundedField_timeMul (f : slowFunctions) :
    IsBoundedField μ fun q : S × ℝ => (f : ℝ → ℝ) q.2 • ContinuousLinearMap.id ℝ V := by
  obtain ⟨hf, C, hC⟩ := f.2
  refine IsBoundedField.of_bound ((hf.continuous.measurable.comp
    measurable_snd).stronglyMeasurable.smul_const _).aestronglyMeasurable |C| fun q => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg C) fun v => ?_
  rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hC q.2).1.trans (le_abs_self C)) (norm_nonneg v)

/-- Multiplication by a slow function, as a single operator. -/
def timeMulOperator (f : slowFunctions) : Lp V p μ →L[ℝ] Lp V p μ :=
  pointwiseOperator _ (isBoundedField_timeMul f)

theorem coeFn_timeMulOperator (f : slowFunctions) (w : Lp V p μ) :
    timeMulOperator f w =ᵐ[μ] fun q => (f : ℝ → ℝ) q.2 • w q :=
  (coeFn_pointwiseOperator _ (isBoundedField_timeMul f) w).mono fun q h => h.trans (by simp)

variable (μ p V) in
/-- The slow functions acting on `L^p` by multiplication. -/
def timeMul : slowFunctions →ₐ[ℝ] Lp V p μ →L[ℝ] Lp V p μ where
  toFun := timeMulOperator
  map_one' := ContinuousLinearMap.ext fun w => Lp.ext <| by
    filter_upwards [coeFn_timeMulOperator 1 w] with q h
    rw [h]
    exact one_smul ℝ (w q)
  map_mul' f g := ContinuousLinearMap.ext fun w => Lp.ext <| by
    filter_upwards [coeFn_timeMulOperator (f * g) w,
      coeFn_timeMulOperator f (timeMulOperator g w), coeFn_timeMulOperator g w] with q h h₁ h₂
    rw [h]
    refine Eq.trans ?_ h₁.symm
    rw [h₂, smul_smul]
    rfl
  map_zero' := ContinuousLinearMap.ext fun w => Lp.ext <| by
    filter_upwards [coeFn_timeMulOperator 0 w, Lp.coeFn_zero V p μ] with q h h₁
    rw [h, zero_apply, h₁]
    exact zero_smul ℝ (w q)
  map_add' f g := ContinuousLinearMap.ext fun w => Lp.ext <| by
    filter_upwards [coeFn_timeMulOperator (f + g) w, coeFn_timeMulOperator f w,
      coeFn_timeMulOperator g w,
      Lp.coeFn_add (timeMulOperator f w) (timeMulOperator g w)] with q h h₁ h₂ h₃
    rw [h, add_apply, h₃, Pi.add_apply, h₁, h₂, ← add_smul]
    rfl
  commutes' r := ContinuousLinearMap.ext fun w => Lp.ext <| by
    filter_upwards [coeFn_timeMulOperator (algebraMap ℝ slowFunctions r) w, Lp.coeFn_smul r w]
      with q h h₁
    rw [h, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, h₁, Pi.smul_apply]
    show (r * 1) • w q = _
    rw [mul_one]

theorem coeFn_timeMul (f : slowFunctions) (w : Lp V p μ) :
    timeMul μ p V f w =ᵐ[μ] fun q => (f : ℝ → ℝ) q.2 • w q :=
  coeFn_timeMulOperator f w

/-- A bound of a function bounds its multiplication. -/
theorem norm_timeMul_le (f : slowFunctions) {C : ℝ} (hC : ∀ t, |(f : ℝ → ℝ) t| ≤ C) :
    ‖timeMul μ p V f‖ ≤ C := by
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine norm_pointwiseOperator_le _ _ hC₀ (.of_forall fun q => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ hC₀ fun v => ?_
  rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC q.2) (norm_nonneg v)

variable {hμ : IsTimeInvariant μ}

/-- Translation carries multiplication to multiplication by the translated function. -/
theorem translation_timeMul (c : ℝ) (f : slowFunctions) (w : Lp V p μ) :
    translation hμ c (timeMul μ p V f w) =
      timeMul μ p V (timeTranslate c f) (translation hμ c w) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translation (hμ := hμ) c (timeMul μ p V f w),
    (hμ c).quasiMeasurePreserving.ae (coeFn_timeMul f w),
    coeFn_timeMul (timeTranslate c f) (translation hμ c w),
    coeFn_translation (hμ := hμ) c w] with q h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, coe_timeTranslate]

variable {W : Submodule ℝ (Lp (V × V × V) p μ)} {K : ℝ} (hW : IsJetSpace W hμ K)

omit [MeasurableSpace S] [Fact (1 ≤ p)] in
/-- The bound of a slow function by the bounds of its value and slope. -/
theorem norm_cutField_le_of_bound {f : ℝ → ℝ} {C D : ℝ} (hC : ∀ t, |f t| ≤ C)
    (hD : ∀ t, |deriv f t| ≤ D) (q : S × ℝ) :
    ‖(cutField f q : (V × V × V) →L[ℝ] V × V × V)‖ ≤ C + D := by
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j => ?_
  rw [cutField_apply]
  have hs : ∀ v : V, ‖v‖ ≤ ‖j‖ → ‖f q.2 • v‖ ≤ C * ‖j‖ := fun v hv => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hC _) hv (norm_nonneg v) hC₀
  have hle : C * ‖j‖ ≤ (C + D) * ‖j‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg j)
  refine max_le ((hs _ (norm_fst_le j)).trans hle)
    (max_le ((hs _ ((norm_fst_le j.2).trans (norm_snd_le j))).trans hle) ?_)
  rw [add_mul]
  refine norm_add_le_of_le (hs _ ((norm_snd_le j.2).trans (norm_snd_le j))) ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hD _) (norm_fst_le j) (norm_nonneg _) hD₀

omit [Fact (1 ≤ p)] in
/-- The action of a slow function on jets is a bounded field. -/
theorem isBoundedField_jetMul (f : slowFunctions) :
    IsBoundedField μ (cutField (f : ℝ → ℝ) : S × ℝ → (V × V × V) →L[ℝ] V × V × V) := by
  obtain ⟨hf, C, hC⟩ := f.2
  refine IsBoundedField.of_bound ?_ (C + C)
    (norm_cutField_le_of_bound (fun t => (hC t).1) fun t => (hC t).2)
  exact ((hf.continuous.measurable.comp measurable_snd).stronglyMeasurable.smul_const
    _).aestronglyMeasurable.add
    (((ContDiff.continuous_deriv hf (by simp)).measurable.comp
      measurable_snd).stronglyMeasurable.smul_const _).aestronglyMeasurable

include hW in
/-- A jet space is closed under multiplication by slow functions: they are multiples of
cut-offs. -/
theorem jetMul_mem (f : slowFunctions) {ξ : Lp (V × V × V) p μ} (hξ : ξ ∈ W) :
    pointwiseOperator _ (isBoundedField_jetMul f) ξ ∈ W := by
  obtain ⟨hf, C, hC⟩ := f.2
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  set M : ℝ := C + 1
  have hM : 0 < M := by positivity
  have hχ : IsCutoff fun t => M⁻¹ * (f : ℝ → ℝ) t :=
    ⟨contDiff_const.mul hf, fun t => by
      rw [abs_mul, abs_inv, abs_of_pos hM, inv_mul_le_iff₀ hM, mul_one]
      linarith [(hC t).1], M⁻¹ * C, fun t => by
      rw [deriv_const_mul_field, abs_mul, abs_inv, abs_of_pos hM]
      exact mul_le_mul_of_nonneg_left (hC t).2 (inv_nonneg.2 hM.le)⟩
  convert W.smul_mem M (hW.cut_mem _ hχ ξ hξ) using 1
  refine Lp.ext ?_
  filter_upwards [coeFn_pointwiseOperator _ (isBoundedField_jetMul f) ξ,
    coeFn_pointwiseOperator _ hχ.isBoundedField ξ,
    Lp.coeFn_smul M (pointwiseOperator _ hχ.isBoundedField ξ)] with q h h₁ h₂
  rw [h, h₂, Pi.smul_apply, h₁, cutField_apply, cutField_apply, deriv_const_mul_field]
  simp only [Prod.smul_mk, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]

/-- Multiplication of a jet space by a slow function, as a single operator. -/
def jetMulOperator (f : slowFunctions) : W →L[ℝ] W :=
  ((pointwiseOperator _ (isBoundedField_jetMul f)).comp W.subtypeL).codRestrict W
    fun ξ => jetMul_mem hW f ξ.2

theorem coeFn_jetMulOperator (f : slowFunctions) (ξ : W) :
    (jetMulOperator hW f ξ : Lp (V × V × V) p μ) =ᵐ[μ]
      fun q => cutField (f : ℝ → ℝ) q ((ξ : Lp (V × V × V) p μ) q) :=
  coeFn_pointwiseOperator _ (isBoundedField_jetMul f) (ξ : Lp (V × V × V) p μ)

/-- The slow functions acting on a jet space by multiplication. -/
def jetMul : slowFunctions →ₐ[ℝ] W →L[ℝ] W where
  toFun := jetMulOperator hW
  map_one' := ContinuousLinearMap.ext fun ξ => Subtype.ext <| Lp.ext <| by
    filter_upwards [coeFn_jetMulOperator hW 1 ξ] with q h
    rw [h, cutField_apply, one_apply_eq_self]
    show ((1 : ℝ) • _, (1 : ℝ) • _, (1 : ℝ) • _ + deriv (fun _ => (1 : ℝ)) q.2 • _) = _
    simp
  map_mul' f g := ContinuousLinearMap.ext fun ξ => Subtype.ext <| Lp.ext <| by
    filter_upwards [coeFn_jetMulOperator hW (f * g) ξ,
      coeFn_jetMulOperator hW f (jetMulOperator hW g ξ), coeFn_jetMulOperator hW g ξ]
      with q h h₁ h₂
    rw [h]
    refine Eq.trans ?_ h₁.symm
    rw [h₂, MulMemClass.coe_mul, cutField_apply, cutField_apply, cutField_apply,
      deriv_mul (f.2.1.differentiable (by simp) q.2) (g.2.1.differentiable (by simp) q.2)]
    simp only [Pi.mul_apply, smul_add, smul_smul, add_smul]
    abel_nf
  map_zero' := ContinuousLinearMap.ext fun ξ => Subtype.ext <| Lp.ext <| by
    filter_upwards [coeFn_jetMulOperator hW 0 ξ, Lp.coeFn_zero (V × V × V) p μ] with q h h₁
    rw [h, zero_apply, ZeroMemClass.coe_zero W, h₁, cutField_apply]
    show ((0 : ℝ) • _, (0 : ℝ) • _, (0 : ℝ) • _ + deriv (fun _ => (0 : ℝ)) q.2 • _) = _
    simp
  map_add' f g := ContinuousLinearMap.ext fun ξ => Subtype.ext <| Lp.ext <| by
    filter_upwards [coeFn_jetMulOperator hW (f + g) ξ, coeFn_jetMulOperator hW f ξ,
      coeFn_jetMulOperator hW g ξ, Lp.coeFn_add (jetMulOperator hW f ξ : Lp (V × V × V) p μ)
        (jetMulOperator hW g ξ)] with q h h₁ h₂ h₃
    rw [h, add_apply, Submodule.coe_add, h₃, Pi.add_apply, h₁, h₂, AddMemClass.coe_add,
      cutField_apply, cutField_apply, cutField_apply,
      deriv_add (f.2.1.differentiable (by simp) q.2) (g.2.1.differentiable (by simp) q.2)]
    simp only [Pi.add_apply, add_smul, Prod.mk_add_mk]
    abel_nf
  commutes' r := ContinuousLinearMap.ext fun ξ => Subtype.ext <| Lp.ext <| by
    filter_upwards [coeFn_jetMulOperator hW (algebraMap ℝ slowFunctions r) ξ,
      Lp.coeFn_smul r (ξ : Lp (V × V × V) p μ)] with q h h₁
    rw [h, Algebra.algebraMap_eq_smul_one (A := W →L[ℝ] W), smul_apply, one_apply_eq_self,
      Submodule.coe_smul, h₁, Pi.smul_apply, cutField_apply]
    show (r • _, r • _, r • _ + deriv (fun _ => r) q.2 • _) = _
    simp [Prod.smul_def]

theorem jetMul_apply (f : slowFunctions) : jetMul hW f = jetMulOperator hW f :=
  rfl

theorem coeFn_jetMul (f : slowFunctions) (ξ : W) :
    (jetMul hW f ξ : Lp (V × V × V) p μ) =ᵐ[μ]
      fun q => cutField (f : ℝ → ℝ) q ((ξ : Lp (V × V × V) p μ) q) := by
  rw [jetMul_apply]
  exact coeFn_jetMulOperator hW f ξ

/-- Bounds of a function and of its slope bound its multiplication. -/
theorem norm_jetMul_le (f : slowFunctions) {C D : ℝ} (hC : ∀ t, |(f : ℝ → ℝ) t| ≤ C)
    (hD : ∀ t, |deriv (f : ℝ → ℝ) t| ≤ D) : ‖jetMul hW f‖ ≤ C + D := by
  have h₀ : 0 ≤ C + D := by linarith [(abs_nonneg _).trans (hC 0), (abs_nonneg _).trans (hD 0)]
  refine ContinuousLinearMap.opNorm_le_bound _ h₀ fun ξ => ?_
  rw [Submodule.coe_norm, Submodule.coe_norm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ((coeFn_jetMul hW f ξ).mono fun q hq => ?_)
  rw [hq]
  exact ContinuousLinearMap.le_of_opNorm_le _ (norm_cutField_le_of_bound hC hD q) _

/-- Translation carries multiplication to multiplication by the translated function. -/
theorem shift_jetMul (c : ℝ) (f : slowFunctions) (ξ : W) :
    hW.shift c (jetMul hW f ξ) = jetMul hW (timeTranslate c f) (hW.shift c ξ) := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_translation (hμ := hμ) c (jetMul hW f ξ : Lp (V × V × V) p μ),
    (hμ c).quasiMeasurePreserving.ae (coeFn_jetMul hW f ξ),
    coeFn_jetMul hW (timeTranslate c f) (hW.shift c ξ),
    coeFn_translation (hμ := hμ) c (ξ : Lp (V × V × V) p μ)] with q h₁ h₂ h₃ h₄
  rw [hW.coe_shift, h₁, h₂, h₃, hW.coe_shift, h₄, cutField_apply, cutField_apply,
    coe_timeTranslate]
  show _ = (_, _, _ + deriv (fun t => (f : ℝ → ℝ) (t + c)) q.2 • _)
  rw [deriv_comp_add_const]

end BorderedFloer.Strips.Gluing
