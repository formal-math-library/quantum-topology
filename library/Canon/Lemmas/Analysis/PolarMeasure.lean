/-
Polar coordinates about a point for integrals of vector valued functions.
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral

/-!
# Polar coordinates

The integral of a function over a vector space is, in polar coordinates `v = u + r w` about any
point `u`, an integral over the directions and the positive radii against a measure which is finite
on compact sets.

## Main definitions

* `MeasureTheory.Measure.polar μ`: the product of the measure of the directions with the Lebesgue
  measure of the positive radii.

## Main results

* `MeasureTheory.integral_eq_integral_polar`: the formula.
* `MeasureTheory.integrable_iff_integrable_polar`: the same for integrability.
* `MeasureTheory.ae_polar`: the directions have length one and the radii are positive.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Module

noncomputable section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The directions with their measure, times the positive radii with the Lebesgue measure.  The
density `r ^ (dim E - 1)` of polar coordinates is no part of it: it is a factor in the integrals. -/
def Measure.polar (μ : Measure E) : Measure (E × ℝ) :=
  (μ.toSphere.map (↑)).prod (volume.restrict (Ioi 0))

variable [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

instance : IsFiniteMeasureOnCompacts μ.polar := by
  unfold Measure.polar
  infer_instance

/-- The measure of the radii is sigma-finite. -/
instance : SigmaFinite (Measure.comap ((↑) : Ioi (0 : ℝ) → ℝ) volume) := by
  have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts (Measure.comap ((↑) : Ioi (0 : ℝ) → ℝ) volume) :=
    .comap' _ continuous_subtype_val (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
  infer_instance

/-- The directions and radii as pairs. -/
theorem map_toSphere_prod_comap :
    (μ.toSphere.prod (Measure.comap ((↑) : Ioi (0 : ℝ) → ℝ) volume)).map (Prod.map (↑) (↑)) =
      μ.polar := by
  rw [Measure.polar, ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    map_comap_subtype_coe measurableSet_Ioi]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Directions and radii embed into pairs. -/
theorem measurableEmbedding_directions :
    MeasurableEmbedding (Prod.map ((↑) : sphere (0 : E) 1 → E) ((↑) : Ioi (0 : ℝ) → ℝ)) :=
  (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).prodMap
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi)

/-- Almost all directions have length one and almost all radii are positive. -/
theorem ae_polar : ∀ᵐ y ∂μ.polar, y.1 ∈ sphere (0 : E) 1 ∧ 0 < y.2 := by
  rw [← map_toSphere_prod_comap, measurableEmbedding_directions.ae_map_iff]
  exact .of_forall fun y => ⟨y.1.2, y.2.2⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial E]

/-- **Polar coordinates.** -/
theorem integral_eq_integral_polar (f : E → F) (u : E) :
    ∫ v, f v ∂μ = ∫ y, y.2 ^ (finrank ℝ E - 1) • f (u + y.2 • y.1) ∂μ.polar := by
  calc ∫ v, f v ∂μ = ∫ v, f (u + v) ∂μ := (integral_add_left_eq_self f u).symm
    _ = ∫ v : ({0}ᶜ : Set E), f (u + v) ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl fun v => f (u + v),
        restrict_compl_singleton]
    _ = ∫ y : sphere (0 : E) 1 × Ioi (0 : ℝ), f (u + (y.2 : ℝ) • (y.1 : E))
        ∂μ.toSphere.prod (.volumeIoiPow (finrank ℝ E - 1)) := by
      refine Eq.trans (integral_congr_ae (.of_forall fun v => ?_))
        (μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) fun y : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
            f (u + (y.2 : ℝ) • (y.1 : E)))
      have h : ‖(v : E)‖ ≠ 0 := norm_ne_zero_iff.2 v.2
      simp [smul_inv_smul₀ h]
    _ = ∫ y : sphere (0 : E) 1 × Ioi (0 : ℝ), (y.2 : ℝ) ^ (finrank ℝ E - 1) •
        f (u + (y.2 : ℝ) • (y.1 : E))
          ∂μ.toSphere.prod (Measure.comap ((↑) : Ioi (0 : ℝ) → ℝ) volume) := by
      have hm : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ (finrank ℝ E - 1)) :=
        (measurable_subtype_coe.pow_const _).ennreal_ofReal
      rw [Measure.volumeIoiPow, prod_withDensity_right hm]
      simp only [ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul]
      · refine integral_congr_ae (.of_forall fun y => ?_)
        show Real.toNNReal _ • f _ = _
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt y.2.2) _)]
      · exact ((measurable_subtype_coe.comp measurable_snd).pow_const _).real_toNNReal
    _ = _ := by
      rw [← map_toSphere_prod_comap, measurableEmbedding_directions.integral_map]
      rfl

/-- Integrability in polar coordinates. -/
theorem integrable_iff_integrable_polar (f : E → F) (u : E) :
    Integrable f μ ↔
      Integrable (fun y : E × ℝ => y.2 ^ (finrank ℝ E - 1) • f (u + y.2 • y.1)) μ.polar := by
  have h1 : Integrable f μ ↔ Integrable (fun v => f (u + v)) μ :=
    ((measurePreserving_add_left μ u).integrable_comp_emb (measurableEmbedding_addLeft u)).symm
  have h0 : Integrable (fun v => f (u + v)) μ ↔
      Integrable (fun v : ({0}ᶜ : Set E) => f (u + v)) (μ.comap (↑)) := by
    conv_lhs => rw [← restrict_compl_singleton (μ := μ) 0, ← IntegrableOn]
    exact integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl
  have h2 := μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (g := fun y : sphere (0 : E) 1 × Ioi (0 : ℝ) => f (u + (y.2 : ℝ) • (y.1 : E)))
    (Homeomorph.measurableEmbedding _)
  have h3 : ((fun y : sphere (0 : E) 1 × Ioi (0 : ℝ) => f (u + (y.2 : ℝ) • (y.1 : E))) ∘
      ⇑(homeomorphUnitSphereProd E)) = fun v : ({0}ᶜ : Set E) => f (u + v) := funext fun v => by
    have h : ‖(v : E)‖ ≠ 0 := norm_ne_zero_iff.2 v.2
    simp [smul_inv_smul₀ h]
  have hm : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ (finrank ℝ E - 1)) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  have hm' : Measurable fun y : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
      ENNReal.ofReal ((y.2 : ℝ) ^ (finrank ℝ E - 1)) := hm.comp measurable_snd
  rw [h3] at h2
  rw [h1, h0, h2, Measure.volumeIoiPow, prod_withDensity_right hm,
    integrable_withDensity_iff_integrable_smul' hm' (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← map_toSphere_prod_comap, measurableEmbedding_directions.integrable_map_iff]
  refine integrable_congr (.of_forall fun y => ?_)
  show ENNReal.toReal (ENNReal.ofReal _) • f _ = _ • f _
  rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt y.2.2) _)]
  rfl

end MeasureTheory
