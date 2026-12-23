/-
Integrals of functions on a punctured surface in a chart.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.WeakJet
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic
import Canon.Lemmas.FloerApplications.Taubes.Surface.Area

/-!
# Integrals in a chart

The integral of `θ f` over a chart, for a function `θ` with compact support off the punctures, is an
integral over the punctured surface with the metric of a vector field.

## Main results

* `EmbeddedContact.exists_integral_eq_chartPairing`: the function on the surface.
-/

universe u

open Complex FarFloer.Taubes MeasureTheory FurtherProofs.InstantonKnot Set
open scoped ComplexConjugate ContDiff ENNReal Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  (hY : IsSurfaceField v σ l Y)

/-- **Integrals over a chart** are integrals over the punctured surface. -/
theorem exists_integral_eq_chartPairing {z₀ : v.Domain} {θ : ℂ → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior) :
    ∃ θ' : v.Domain → ℂ, Continuous θ' ∧ tsupport θ' ⊆ v.interior ∧ ∀ f : v.Domain → ℂ,
      ContinuousOn f v.interior →
        ∫ z : surface v, (θ' z * f z).re ∂(surfaceMetric hY).volume = chartPairing z₀ θ f := by
  set φ := chartAt ℂ z₀
  set Ω := φ.target ∩ φ.symm ⁻¹' v.interior with hΩ
  set a : ℂ → ℂ := fieldInChart v Y z₀
  have hΨ := isCoordinate_chart hY z₀
  have ho : IsOpen (φ.source ∩ v.interior) := φ.open_source.inter (surface v).2
  have hφ : MapsTo φ (φ.source ∩ v.interior) Ω := fun z hz =>
    ⟨φ.map_source hz.1, by rw [mem_preimage, φ.left_inv hz.1]; exact hz.2⟩
  have ha : ContinuousOn a Ω := (hY.contDiffOn z₀).continuousOn
  set θ' : v.Domain → ℂ := φ.source.indicator fun z => θ (φ z) * (‖a (φ z)‖ ^ 2 : ℝ) with hθ'
  have hK : IsCompact (φ.symm '' tsupport θ) :=
    hθc.isCompact.image_of_continuousOn (φ.continuousOn_symm.mono fun w hw => (hθs hw).1)
  have hKs : φ.symm '' tsupport θ ⊆ φ.source ∩ v.interior := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨φ.map_target (hθs hw).1, (hθs hw).2⟩
  have hts : tsupport θ' ⊆ φ.symm '' tsupport θ := by
    refine closure_minimal (fun z hz => ?_) hK.isClosed
    by_cases hzφ : z ∈ φ.source
    · rw [Function.mem_support, hθ', indicator_of_mem hzφ] at hz
      exact ⟨φ z, subset_tsupport θ (left_ne_zero_of_mul hz), φ.left_inv hzφ⟩
    · exact (hz (by rw [hθ', indicator_of_notMem hzφ])).elim
  have hc : Continuous θ' := by
    refine continuous_of_tsupport fun z hz => ?_
    have h1 : ContinuousOn (fun z => θ (φ z) * (‖a (φ z)‖ ^ 2 : ℝ)) (φ.source ∩ v.interior) :=
      (hθ.continuous.comp_continuousOn (φ.continuousOn.mono inter_subset_left)).mul
        (continuous_ofReal.comp_continuousOn ((ha.comp (φ.continuousOn.mono inter_subset_left)
          hφ).norm.pow 2))
    refine (h1.continuousAt (ho.mem_nhds (hKs (hts hz)))).congr ?_
    filter_upwards [ho.mem_nhds (hKs (hts hz))] with w hw
    rw [hθ', indicator_of_mem hw.1]
  refine ⟨θ', hc, hts.trans (hKs.trans inter_subset_right), fun f hf => ?_⟩
  -- the two integrals for the parts of one sign
  have key (ε : ℝ) :
      ∫⁻ z : surface v, ENNReal.ofReal (ε * (θ' z * f z).re) ∂(surfaceMetric hY).volume =
        ∫⁻ w, ENNReal.ofReal (ε * (θ w * f (φ.symm w)).re) := by
    have h1 := hΨ.setLIntegral_image hY hΨ.isOpen.measurableSet subset_rfl
      (φ.symm.injOn.mono inter_subset_left) fun z => ENNReal.ofReal (ε * (θ' z * f z).re)
    have h2 : {z : surface v | (z : v.Domain) ∈ φ.symm '' Ω} =
        {z : surface v | (z : v.Domain) ∈ φ.source} := by
      ext z
      refine ⟨?_, fun hz => ⟨φ z, hφ ⟨hz, z.2⟩, φ.left_inv hz⟩⟩
      rintro ⟨w, hw, hwz⟩
      change (z : v.Domain) ∈ φ.source
      rw [← hwz]
      exact φ.map_target hw.1
    have h3 : MeasurableSet {z : surface v | (z : v.Domain) ∈ φ.source} :=
      (φ.open_source.preimage continuous_subtype_val).measurableSet
    rw [h2, ← lintegral_indicator h3, ← lintegral_indicator hΨ.isOpen.measurableSet] at h1
    refine Eq.trans (lintegral_congr fun z => ?_) (h1.trans (lintegral_congr fun w => ?_))
    · by_cases hz : (z : v.Domain) ∈ φ.source
      · rw [indicator_of_mem (show z ∈ {z : surface v | (z : v.Domain) ∈ φ.source} from hz)]
      · rw [indicator_of_notMem (show z ∉ {z : surface v | (z : v.Domain) ∈ φ.source} from hz), hθ',
          indicator_of_notMem hz]
        simp
    · by_cases hw : w ∈ Ω
      · have ha0 : a w ≠ 0 := fun h => hΨ.ne_zero hw (by simp [a, h])
        have e1 : θ' (φ.symm w) = ((‖a w‖ ^ 2 : ℝ) : ℂ) * θ w := by
          rw [hθ', indicator_of_mem (φ.map_target hw.1), φ.right_inv hw.1, mul_comm]
        have e2 : ‖(conj (a w))⁻¹‖ₑ ^ 2 = ENNReal.ofReal ((‖a w‖ ^ 2)⁻¹) := by
          rw [← ofReal_norm, norm_inv, norm_conj, ← ENNReal.ofReal_pow (by positivity), inv_pow]
        rw [indicator_of_mem hw, e1, e2, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
          re_ofReal_mul]
        congr 1
        field_simp
        rfl
      · rw [indicator_of_notMem hw, image_eq_zero_of_notMem_tsupport fun h => hw (hθs h)]
        simp
  have hg : Integrable (fun z : surface v => (θ' z * f z).re) (surfaceMetric hY).volume := by
    have h1 : Continuous fun z : surface v => (θ' z * f z).re :=
      continuous_re.comp ((hc.comp continuous_subtype_val).mul
        (hf.comp_continuous continuous_subtype_val fun z => z.2))
    exact h1.integrable_of_hasCompactSupport ((hasCompactSupport_surface
      (hts.trans (hKs.trans inter_subset_right))).mul_right.comp_left rfl)
  have hh : Integrable fun w => (θ w * f (φ.symm w)).re := by
    have h1 : Continuous fun w => θ w * f (φ.symm w) := continuous_of_tsupport fun w hw => by
      have hw' := hθs (tsupport_mul_subset_left hw)
      exact hθ.continuous.continuousAt.mul ((hf.comp (φ.continuousOn_symm.mono inter_subset_left)
        fun w hw => hw.2).continuousAt (hΨ.isOpen.mem_nhds hw'))
    exact (continuous_re.comp h1).integrable_of_hasCompactSupport (hθc.mul_right.comp_left rfl)
  have k1 := key 1
  have k2 := key (-1)
  simp only [one_mul, neg_one_mul] at k1 k2
  rw [chartPairing, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh, k1, k2]

end EmbeddedContact
