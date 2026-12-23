/-
Integrals over fundamental domains of groups of isometries of hyperbolic 3-space.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.InvariantForms
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Topology.ProperlyDiscontinuous
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Integrals over fundamental domains

An integral over the image in `ℂ × ℝ` of a region is the hyperbolic integral of the integrand
times the cube of the height, so it is the same for all fundamental domains when this product is
invariant. A function with compact support integrates to the integral over a fundamental domain
of the sum of its translates.

## Main results

* `FiniteTypeFoundations.setIntegral_image_coords`: the change of measure.
* `FiniteTypeFoundations.integral_divergence_eq_zero`: the divergence theorem without boundary.
* `FiniteTypeFoundations.setIntegral_tsum_apply`: the integral of a sum of translates.
-/

noncomputable section

open MeasureTheory Set Topology Hyperbolic Hyperbolic.UpperHalfSpace

namespace FiniteTypeFoundations

/-- The weight of the hyperbolic volume. -/
def heightCube (p : UpperHalfSpace) : ℂ := (p.t : ℂ) ^ 3

/-- The weight is continuous. -/
theorem continuous_heightCube : Continuous heightCube :=
  ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_coords))).pow 3

/-- The weight is not zero. -/
theorem heightCube_ne_zero (p : UpperHalfSpace) : heightCube p ≠ 0 :=
  pow_ne_zero 3 (Complex.ofReal_ne_zero.2 p.t_pos.ne')

/-- The hyperbolic volume in coordinates. -/
theorem hyperbolicVolume_restrict (F : Set UpperHalfSpace) :
    (volume : Measure UpperHalfSpace).restrict F =
      (((volume : Measure (ℂ × ℝ)).restrict (coords '' F)).withDensity
        fun q => ENNReal.ofReal (1 / q.2 ^ 3)).comap coords := by
  rw [← restrict_withDensity']
  exact isOpenEmbedding_coords.measurableEmbedding.restrict_comap _ F

/-- Pushing the volume of a region to the coordinates. -/
theorem map_coords_restrict (F : Set UpperHalfSpace) :
    ((volume : Measure UpperHalfSpace).restrict F).map coords =
      ((volume : Measure (ℂ × ℝ)).restrict (coords '' F)).withDensity
        fun q => ENNReal.ofReal (1 / q.2 ^ 3) := by
  rw [hyperbolicVolume_restrict, isOpenEmbedding_coords.measurableEmbedding.map_comap,
    restrict_withDensity isOpenEmbedding_coords.measurableEmbedding.measurableSet_range,
    Measure.restrict_restrict isOpenEmbedding_coords.measurableEmbedding.measurableSet_range,
    inter_eq_self_of_subset_right (image_subset_range _ _)]

/-- The coordinates of a region lie in the half-space. -/
theorem ae_pos_restrict_image (F : Set UpperHalfSpace) :
    ∀ᵐ q ∂(volume : Measure (ℂ × ℝ)).restrict (coords '' F), 0 < q.2 := by
  refine ae_mono (Measure.restrict_mono (image_subset_range coords F) le_rfl) ?_
  rw [range_coords]
  exact ae_restrict_mem (measurableSet_lt measurable_const measurable_snd)

/-- The density of the volume cancels the cube of the height. -/
theorem withDensity_height_smul (F : Set UpperHalfSpace) (f : ℂ × ℝ → ℂ) :
    (fun q => (ENNReal.ofReal (1 / q.2 ^ 3)).toReal • ((q.2 : ℂ) ^ 3 * f q))
      =ᵐ[(volume : Measure (ℂ × ℝ)).restrict (coords '' F)] f := by
  filter_upwards [ae_pos_restrict_image F] with q hq
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.2 hq.ne']

/-- **An integral in coordinates is the hyperbolic integral of the integrand times the cube of
the height.** -/
theorem setIntegral_image_coords (F : Set UpperHalfSpace) (f : ℂ × ℝ → ℂ) :
    ∫ q in coords '' F, f q = ∫ p in F, heightCube p * f (coords p) := by
  have e := isOpenEmbedding_coords.measurableEmbedding.integral_map
    (μ := (volume : Measure UpperHalfSpace).restrict F) fun q => (q.2 : ℂ) ^ 3 * f q
  rw [map_coords_restrict, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at e
  rw [integral_congr_ae (withDensity_height_smul F f)] at e
  exact e

/-- Integrability in coordinates. -/
theorem integrableOn_image_coords_iff (F : Set UpperHalfSpace) (f : ℂ × ℝ → ℂ) :
    IntegrableOn f (coords '' F) ↔ IntegrableOn (fun p => heightCube p * f (coords p)) F := by
  have e := isOpenEmbedding_coords.measurableEmbedding.integrable_map_iff
    (μ := (volume : Measure UpperHalfSpace).restrict F) (g := fun q => (q.2 : ℂ) ^ 3 * f q)
  rw [map_coords_restrict, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integrable_congr (withDensity_height_smul F f)] at e
  exact e

/-- An integral over `ℂ × ℝ` of a function that is zero below the half-space. -/
theorem integral_eq_integral_heightCube {f : ℂ × ℝ → ℂ} (hf : ∀ q, q.2 ≤ 0 → f q = 0) :
    ∫ q, f q = ∫ p, heightCube p * f (coords p) := by
  rw [← setIntegral_univ (μ := (volume : Measure UpperHalfSpace)), ← setIntegral_image_coords,
    image_univ, range_coords]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => hf q (not_lt.1 hq)).symm

/-- **The divergence of a field with compact support integrates to zero.** -/
theorem integral_divergence_eq_zero {V : ℂ × ℝ → Fin 3 → ℂ} (hV : ContDiff ℝ 1 V)
    (hc : HasCompactSupport V) : ∫ q, divergence V q = 0 := by
  have hVi : ∀ i, ContDiff ℝ 1 fun q => V q i := fun i => contDiff_pi.1 hV i
  have hci : ∀ i, HasCompactSupport fun q => V q i := fun i =>
    hc.comp_left (g := fun v : Fin 3 → ℂ => v i) rfl
  have hd : ∀ i, Continuous fun q => gradient (fun y => V y i) q i := fun i =>
    ((hVi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : ∀ i, HasCompactSupport fun q => gradient (fun y => V y i) q i := fun i =>
    ((hci i).fderiv ℝ).comp_left (g := fun L : (ℂ × ℝ) →L[ℝ] ℂ => L (coordAxis i)) rfl
  rw [show divergence V = fun q => ∑ i, gradient (fun y => V y i) q i from rfl,
    integral_finsetSum _ fun i _ => (hd i).integrable_of_hasCompactSupport (hdc i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (volume : Measure (ℂ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (ℂ × ℝ))) (f := fun _ => (1 : ℂ)) (g := fun q => V q i)
    (v := coordAxis i)
    (by simp)
    (by simp only [one_mul]; exact (hd i).integrable_of_hasCompactSupport (hdc i))
    (by simp only [one_mul]; exact (hVi i).continuous.integrable_of_hasCompactSupport (hci i))
    (fun _ _ => differentiableAt_const _) fun q _ => (hVi i).differentiable one_ne_zero q
  simpa [gradient, covector] using key

section Group

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The group of a structure is countable. -/
theorem countable_group : Countable S.Γ :=
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  countable_of_finite_closedBall fun c r =>
    ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
      fun g hg => ⟨g.2, hg⟩

/-- The group of a structure acts by measurable maps. -/
theorem measurableConstSMul_group : MeasurableConstSMul S.Γ UpperHalfSpace :=
  ⟨fun g => g.1.continuous.measurable⟩

/-- The group of a structure preserves the volume. -/
theorem smulInvariantMeasure_group :
    SMulInvariantMeasure S.Γ UpperHalfSpace (volume : Measure UpperHalfSpace) :=
  ⟨fun g _ hs => (UpperHalfSpace.measurePreserving_isometryEquiv g.1).measure_preimage
    hs.nullMeasurableSet⟩

variable {S}

/-- Integrals of invariant functions do not depend on the fundamental domain. -/
theorem setIntegral_eq_of_isFundamentalDomain {F F' : Set UpperHalfSpace}
    (hF : IsFundamentalDomain S.Γ F) (hF' : IsFundamentalDomain S.Γ F') {h : UpperHalfSpace → ℂ}
    (hh : ∀ γ ∈ S.Γ, ∀ p, h (γ p) = h p) : ∫ p in F, h p = ∫ p in F', h p := by
  have := countable_group S
  have := measurableConstSMul_group S
  have := smulInvariantMeasure_group S
  exact hF.setIntegral_eq hF' fun g p => hh g g.2 p

/-- The translates of a function with integrable norm are summable almost everywhere on a
fundamental domain, and their sum has the same integral. -/
theorem setIntegral_tsum_apply {F : Set UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F)
    {f : UpperHalfSpace → ℂ} (hf : Integrable f) :
    IntegrableOn (fun p => ∑' γ : S.Γ, f ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) F ∧
      ∫ p in F, ∑' γ : S.Γ, f ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = ∫ p, f p := by
  have := countable_group S
  have := measurableConstSMul_group S
  have := smulInvariantMeasure_group S
  have hm : ∀ γ : S.Γ, AEStronglyMeasurable
      (fun p => f ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p))
      ((volume : Measure UpperHalfSpace).restrict F) := fun γ =>
    (hf.aestronglyMeasurable.comp_measurePreserving
      (UpperHalfSpace.measurePreserving_isometryEquiv γ.1)).restrict
  have hfin : ∑' γ : S.Γ, ∫⁻ p in F, ‖f ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)‖ₑ ≠ ⊤ := by
    rw [← Equiv.tsum_eq (Equiv.inv S.Γ)]
    exact (hF.lintegral_eq_tsum' (μ := volume) fun p => ‖f p‖ₑ).symm.trans_lt hf.2 |>.ne
  have hlt := hfin
  rw [← lintegral_tsum fun γ => (hm γ).enorm] at hlt
  have hsum : ∀ᵐ p ∂(volume : Measure UpperHalfSpace).restrict F,
      Summable fun γ : S.Γ => f ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun γ => (hm γ).enorm) hlt] with p hp
    exact .of_norm (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hp.ne))
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun s : Finset S.Γ => Finset.aestronglyMeasurable_fun_sum s fun γ _ => hm γ)
      (hsum.mono fun p hp => hp.hasSum), (lintegral_mono_ae (hsum.mono fun p hp =>
        enorm_tsum_le_tsum_enorm)).trans_lt hlt.lt_top⟩, ?_⟩
  rw [integral_tsum hm hfin, hF.integral_eq_tsum' f hf, ← Equiv.tsum_eq (Equiv.inv S.Γ)]
  rfl

end Group

end FiniteTypeFoundations

end
