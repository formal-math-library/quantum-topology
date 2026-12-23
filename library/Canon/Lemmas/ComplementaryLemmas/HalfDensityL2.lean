/-
Half-densities on a vector space and square-integrable functions.
-/
import Canon.Geometry.Manifold.ChernSimons.HalfDensitySpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Square-integrable half-densities on a vector space

On a real vector space `V` a half-density is a function times the half-density of the coordinates,
and the inner product of two half-densities of compact support is the integral of the product of
their coefficient functions. The completion is therefore the space of square-integrable functions.

## Main results

* `ComplementaryLemmas.CompactHalfDensity.inner_eq_integral`: the inner product on a vector space.
* `ComplementaryLemmas.CompactHalfDensity.exists_completion_equiv_Lp`: the completion is `L²(V)`.
* `ComplementaryLemmas.CompactHalfDensity.not_completeSpace`: on the line the completion is needed.
-/

open Set Bundle MeasureTheory Module MulOpposite
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.CompactHalfDensity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} (h : finrank ℝ V = n)

variable {h} in
/-- The coefficient function of a half-density on a vector space: its value at the frame of the
coordinate vector fields. -/
def coeff (ψ : CompactHalfDensity 𝓘(ℝ, V) V h) (x : V) : ℂ :=
  ψ.1 ⟨x, Manifold.coordFrame 𝓘(ℝ, V) h x x⟩

theorem continuous_coeff (ψ : CompactHalfDensity 𝓘(ℝ, V) V h) : Continuous (coeff ψ) :=
  continuousOn_univ.1 (continuousOn_apply_coordFrame 𝓘(ℝ, V) h ψ.1.continuous (0 : V))

theorem hasCompactSupport_coeff (ψ : CompactHalfDensity 𝓘(ℝ, V) V h) :
    HasCompactSupport (coeff ψ) := by
  obtain ⟨K, hK, hK0⟩ := ψ.2.2
  exact HasCompactSupport.intro hK fun x hx ↦ hK0 ⟨x, Manifold.coordFrame 𝓘(ℝ, V) h x x⟩ hx

variable [MeasurableSpace V] [BorelSpace V]

/-- **The integral on a vector space** of a continuous density of compact support is the integral of
its coefficient function. -/
theorem densityIntegral_eq_integral
    {δ : (frameBundle V (TangentSpace 𝓘(ℝ, V) : V → Type _) h).E → ℂ}
    (hδ : ∀ (g : GL (Fin n) ℝ) p, δ (op g • p) =
      ((|(g : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 : ℝ) : ℝ) : ℂ) * δ p) (hc : Continuous δ)
    (hD : HasCompactSupport fun x ↦ δ ⟨x, Manifold.coordFrame 𝓘(ℝ, V) h x x⟩) :
    densityIntegral 𝓘(ℝ, V) h δ = ∫ x, δ ⟨x, Manifold.coordFrame 𝓘(ℝ, V) h x x⟩
      ∂(finBasisOfFinrankEq ℝ V h).addHaar := by
  have key := Manifold.finsum_chartIntegral_eq_setIntegral 𝓘(ℝ, V)
    (finBasisOfFinrankEq ℝ V h).addHaar hD (isContinuousDensity 𝓘(ℝ, V) h hδ hc) _ _
    (Manifold.chartPartition_isSubordinate 𝓘(ℝ, V)) (g := id) MeasurableSet.univ
    (fun z _ ↦ mdifferentiableAt_id) (injOn_id _) fun x ↦ by simp
  rw [densityIntegral_eq_finsum 𝓘(ℝ, V) h hδ]
  refine key.trans ?_
  rw [setIntegral_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hdet : |(mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) id x : V →L[ℝ] V).det| = 1 := by
    rw [mfderiv_id]
    exact (congrArg abs (LinearMap.det_id (M := V) (A := ℝ))).trans abs_one
  exact (congrArg (· • _) hdet).trans (one_smul _ _)

/-- **The inner product on a vector space** is the integral of the coefficient functions. -/
theorem inner_eq_integral (ψ φ : CompactHalfDensity 𝓘(ℝ, V) V h) :
    inner ℂ ψ φ = ∫ x, conj (coeff ψ x) * coeff φ x ∂(finBasisOfFinrankEq ℝ V h).addHaar :=
  densityIntegral_eq_integral h (conj_mul_smul ψ φ)
    ((Complex.continuous_conj.comp ψ.1.continuous).mul φ.1.continuous)
    (hasCompactSupport_coeff h φ).mul_left

variable {h} in
theorem memLp_coeff (ψ : CompactHalfDensity 𝓘(ℝ, V) V h) :
    MemLp (coeff ψ) 2 (finBasisOfFinrankEq ℝ V h).addHaar :=
  (continuous_coeff h ψ).memLp_of_hasCompactSupport (hasCompactSupport_coeff h ψ)

/-- The coefficient function of a half-density as an element of `L²(V)`. -/
def toL2 : CompactHalfDensity 𝓘(ℝ, V) V h →ₗ[ℂ] Lp ℂ 2 (finBasisOfFinrankEq ℝ V h).addHaar where
  toFun ψ := (memLp_coeff ψ).toLp (coeff ψ)
  map_add' ψ φ := (memLp_coeff ψ).toLp_add (memLp_coeff φ)
  map_smul' a ψ := (memLp_coeff ψ).toLp_const_smul a

theorem norm_toL2 (ψ : CompactHalfDensity 𝓘(ℝ, V) V h) : ‖toL2 h ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) ψ, inner_eq_integral,
    L2.inner_def]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [(memLp_coeff ψ).coeFn_toLp] with x hx
  exact (congrArg₂ (inner ℂ) hx hx).trans ((RCLike.inner_apply _ _).trans (mul_comm _ _))

omit [MeasurableSpace V] [BorelSpace V] in
/-- Every continuous function of compact support is the coefficient function of a half-density: its
product with the half-density whose value at a frame is the square root of the absolute value of the
determinant. -/
theorem exists_coeff_eq {f : V → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ ψ : CompactHalfDensity 𝓘(ℝ, V) V h, coeff ψ = f := by
  let := FrameBundle.totalSpaceTopology (FrameBundle.modelEquiv V h)
    (TangentSpace 𝓘(ℝ, V) : V → Type _)
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : V → Type _) 0
  let T := FrameBundle.triv (FrameBundle.modelEquiv V h) (TangentSpace 𝓘(ℝ, V) : V → Type _) e
  have hs : T.source = univ := T.source_eq.trans preimage_univ
  have hT : Continuous (FrameBundle.pretrivialization (FrameBundle.modelEquiv V h) e) :=
    continuousOn_univ.1 (hs ▸ T.continuousOn)
  refine ⟨⟨⟨fun p ↦ f p.1 * ((|((FrameBundle.pretrivialization (FrameBundle.modelEquiv V h) e p).2 :
    Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ), ?_⟩, fun g p ↦ ?_, tsupport f, hc,
      fun p hp ↦ ?_⟩, funext fun x ↦ ?_⟩
  · exact (hf.comp (continuous_fst.comp hT)).mul (Complex.continuous_ofReal.comp
      ((Units.continuous_val.comp (continuous_snd.comp hT)).matrix_det.abs.rpow_const
        fun _ ↦ Or.inr (by norm_num)))
  · have hg := congrArg Prod.snd (FrameBundle.pretriv_smul (FrameBundle.modelEquiv V h)
      (TangentSpace 𝓘(ℝ, V) : V → Type _) e p (mem_univ _) g)
    refine (congrArg (fun m : GL (Fin n) ℝ ↦
      f p.1 * ((|(m : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) hg).trans ?_
    simp only [Units.val_mul, Matrix.det_mul, abs_mul]
    rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Complex.ofReal_mul]
    exact (congrArg (f p.1 * ·) (mul_comm _ _)).trans (mul_left_comm _ _ _)
  · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hp) _
  · have h1 : (FrameBundle.pretrivialization (FrameBundle.modelEquiv V h) e
        ⟨x, Manifold.coordFrame 𝓘(ℝ, V) h 0 x⟩).2 = 1 := by
      rw [FrameBundle.pretriv_apply (FrameBundle.modelEquiv V h) _ e (mem_univ x),
        coordFrame_eq 𝓘(ℝ, V) h (mem_univ x)]
      exact (congrArg (FrameBundle.toGL n) (LinearEquiv.symm_trans_self _)).trans (map_one _)
    change f x * ((|((FrameBundle.pretrivialization (FrameBundle.modelEquiv V h) e
      ⟨x, Manifold.coordFrame 𝓘(ℝ, V) h 0 x⟩).2 : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) :
        ℝ) : ℂ) = f x
    rw [h1, Units.val_one, Matrix.det_one, abs_one, Real.one_rpow, Complex.ofReal_one, mul_one]

/-- Continuous functions of compact support are dense in `L²(V)`. -/
theorem denseRange_toL2 : DenseRange (toL2 h) := by
  refine Metric.denseRange_iff.2 fun f ε hε ↦ ?_
  obtain ⟨g, hgc, hfg, hg, hgm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
  obtain ⟨ψ, rfl⟩ := exists_coeff_eq h hg hgc
  refine ⟨ψ, ?_⟩
  have hd : edist f (toL2 h ψ) = eLpNorm (⇑f - coeff ψ) 2 (finBasisOfFinrankEq ℝ V h).addHaar := by
    conv_lhs => rw [← Lp.toLp_coeFn f (Lp.memLp f)]
    exact Lp.edist_toLp_toLp _ _ _ (memLp_coeff ψ)
  rw [← hd, edist_dist, ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at hfg
  exact hfg.trans_lt (half_lt_self hε)

/-- **On a vector space the completion is the space of square-integrable functions.** -/
theorem exists_completion_equiv_Lp :
    ∃ Φ : UniformSpace.Completion (CompactHalfDensity 𝓘(ℝ, V) V h) ≃ₗᵢ[ℂ]
        Lp ℂ 2 (finBasisOfFinrankEq ℝ V h).addHaar,
      ∀ ψ : CompactHalfDensity 𝓘(ℝ, V) V h, Φ ψ = (memLp_coeff ψ).toLp (coeff ψ) := by
  refine ⟨(LinearEquiv.refl ℂ (CompactHalfDensity 𝓘(ℝ, V) V h)).extendOfIsometry
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap (toL2 h)
    UniformSpace.Completion.denseRange_coe (denseRange_toL2 h) fun ψ ↦ ?_, fun ψ ↦ ?_⟩
  · exact (norm_toL2 h ψ).trans (UniformSpace.Completion.norm_coe ψ).symm
  · exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ ψ

/-- On a point, the inner product of half-densities is that of the complex numbers. -/
theorem inner_of_finrank_eq_zero (h : finrank ℝ V = 0) (ψ φ : CompactHalfDensity 𝓘(ℝ, V) V h) :
    inner ℂ ψ φ = conj (coeff ψ 0) * coeff φ 0 := by
  have : Subsingleton V := finrank_zero_iff.1 h
  have hu : (finBasisOfFinrankEq ℝ V h).addHaar univ = 1 := by
    rw [← (finBasisOfFinrankEq ℝ V h).addHaar_self]
    refine congrArg _ (eq_univ_of_forall fun x ↦ ?_).symm
    rw [Subsingleton.elim x 0]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hc : ∀ x, conj (coeff ψ x) * coeff φ x = conj (coeff ψ 0) * coeff φ 0 := fun x ↦ by
    rw [Subsingleton.elim x 0]
  simp only [inner_eq_integral, hc, integral_const, Measure.real, hu, ENNReal.toReal_one, one_smul]

/-- A continuous function on the line does not jump: none agrees almost everywhere with the
indicator function of the interval `[0, 1]`. -/
theorem not_ae_eq_indicator {μ : Measure ℝ} [μ.IsOpenPosMeasure] {f : ℝ → ℂ} (hf : Continuous f)
    (h : f =ᵐ[μ] (Icc (0 : ℝ) 1).indicator fun _ ↦ 1) : False := by
  have h0 : EqOn f (fun _ ↦ 0) (Iio 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ isOpen_Iio hf.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Iio] with x hx hx0
    rw [hx, indicator_of_notMem fun hm ↦ (not_lt.2 hm.1) hx0]
  have h1 : EqOn f (fun _ ↦ 1) (Ioo 0 1) := by
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ isOpen_Ioo hf.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioo] with x hx hx0
    rw [hx, indicator_of_mem (Ioo_subset_Icc_self hx0)]
  have e0 : f 0 = 0 := h0.closure hf continuous_const (by simp)
  have e1 : f 0 = 1 := h1.closure hf continuous_const (by simp [closure_Ioo])
  exact zero_ne_one (e0.symm.trans e1)

/-- The half-densities of compact support on the line are not complete. -/
theorem not_completeSpace :
    ¬ CompleteSpace (CompactHalfDensity 𝓘(ℝ, ℝ) ℝ (finrank_self ℝ)) := by
  intro hc
  set h := finrank_self ℝ
  have hiso : Isometry (toL2 h) := AddMonoidHomClass.isometry_of_norm _ (norm_toL2 h)
  have hs : Function.Surjective (toL2 h) := by
    rw [← range_eq_univ, ← (denseRange_toL2 h).closure_range]
    exact (hiso.isUniformInducing.isComplete_range.isClosed.closure_eq).symm
  obtain ⟨ψ, hψ⟩ := hs (indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    (isCompact_Icc.measure_lt_top.ne) (1 : ℂ))
  refine not_ae_eq_indicator (μ := (finBasisOfFinrankEq ℝ ℝ h).addHaar) (continuous_coeff h ψ) ?_
  have h1 : toL2 h ψ =ᵐ[(finBasisOfFinrankEq ℝ ℝ h).addHaar] coeff ψ := (memLp_coeff ψ).coeFn_toLp
  exact h1.symm.trans (hψ ▸ indicatorConstLp_coeFn)

end ComplementaryLemmas.CompactHalfDensity
