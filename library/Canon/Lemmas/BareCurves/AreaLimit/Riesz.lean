/-
Positive functionals on the functions that vanish near a closed set.
-/
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Functionals on the functions that vanish near a closed set

* `BareCurves.exists_measure_integral_eq_of_tsupport`: if they are positive and bounded, they are
  integrals for a finite measure off this set.
-/

open CompactlySupported Function MeasureTheory Set Topology

namespace BareCurves

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [MeasurableSpace S]
  [BorelSpace S] {P : Set S} {Λ : (S → ℝ) → ℝ} {A : ℝ}

/-- **Riesz's theorem** for functions that vanish near a closed set. -/
theorem exists_measure_integral_eq_of_tsupport (hP : IsClosed P)
    (hadd : ∀ f g, Continuous f → Continuous g → tsupport f ⊆ Pᶜ → tsupport g ⊆ Pᶜ →
      Λ (f + g) = Λ f + Λ g)
    (hsmul : ∀ (c : ℝ) f, Continuous f → tsupport f ⊆ Pᶜ → Λ (c • f) = c * Λ f)
    (h0 : ∀ f, Continuous f → tsupport f ⊆ Pᶜ → (∀ p, 0 ≤ f p) → 0 ≤ Λ f)
    (hA : ∀ f, Continuous f → tsupport f ⊆ Pᶜ → (∀ p, f p ≤ 1) → Λ f ≤ A) :
    ∃ μ : Measure S, IsFiniteMeasure μ ∧ μ P = 0 ∧
      ∀ f, Continuous f → tsupport f ⊆ Pᶜ → ∫ p, f p ∂μ = Λ f := by
  have hU := hP.isOpen_compl
  have := hU.locallyCompactSpace
  let c : C_c(↥Pᶜ, ℝ) → S → ℝ := fun φ => Subtype.val.extend φ 0
  have hc : ∀ φ, Continuous (c φ) ∧ tsupport (c φ) ⊆ Pᶜ := fun φ =>
    ⟨φ.hasCompactSupport.continuous_extend_zero hU φ.continuous,
      (φ.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans
        (Subtype.coe_image_subset _ _)⟩
  have hi : ∀ φ (p : ↥Pᶜ), c φ p = φ p := fun φ p => Subtype.val_injective.extend_apply _ _ _
  have ho : ∀ φ, ∀ p ∈ P, c φ p = 0 := fun φ p hp =>
    extend_apply' _ _ _ fun ⟨q, hq⟩ => q.2 (hq ▸ hp)
  have hext : ∀ f g : S → ℝ, (∀ p : ↥Pᶜ, f p = g p) → (∀ p ∈ P, f p = g p) → f = g :=
    fun f g h h' => funext fun p => (em (p ∈ P)).elim (h' p) fun hp => h ⟨p, hp⟩
  let Λ' : C_c(↥Pᶜ, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun φ => Λ (c φ)
      map_add' := fun φ χ => by
        rw [← hadd _ _ (hc φ).1 (hc χ).1 (hc φ).2 (hc χ).2]
        exact congrArg Λ (hext _ _ (fun p => by simp [hi]) fun p hp => by simp [ho _ p hp])
      map_smul' := fun r φ => by
        rw [RingHom.id_apply, smul_eq_mul, ← hsmul r _ (hc φ).1 (hc φ).2]
        exact congrArg Λ (hext _ _ (fun p => by simp [hi]) fun p hp => by simp [ho _ p hp]) }
    fun φ hφ => h0 _ (hc φ).1 (hc φ).2 fun p => by
      by_cases hp : p ∈ P
      · exact (ho φ p hp).ge
      · exact (hφ ⟨p, hp⟩).trans_eq (hi φ ⟨p, hp⟩).symm
  have h1 : RealRMK.rieszMeasure Λ' univ ≤ ENNReal.ofReal A := by
    rw [isOpen_univ.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K _ => iSup_le fun hK => ?_
    obtain ⟨f, hf, -, hfc, hf'⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
      (disjoint_empty K)
    let φ : C_c(↥Pᶜ, ℝ) := ⟨f, hfc⟩
    refine (RealRMK.rieszMeasure_le_of_eq_one Λ' (f := φ) (fun p => (hf' p).1) hK fun p hp =>
      hf hp).trans (ENNReal.ofReal_le_ofReal (hA _ (hc φ).1 (hc φ).2 fun p => ?_))
    by_cases hp : p ∈ P
    · exact (ho φ p hp).trans_le zero_le_one
    · exact (hi φ ⟨p, hp⟩).trans_le (hf' _).2
  have : IsFiniteMeasure (RealRMK.rieszMeasure Λ') := ⟨h1.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨(RealRMK.rieszMeasure Λ').map Subtype.val, inferInstance, ?_, fun f hf hfP => ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe hP.measurableSet, Subtype.preimage_coe_compl',
      measure_empty]
  · have h2 : HasCompactSupport fun p : ↥Pᶜ => f p := by
      refine HasCompactSupport.intro (K := Subtype.val ⁻¹' tsupport f)
        (Topology.IsInducing.subtypeVal.isCompact_preimage' (isClosed_tsupport f).isCompact (by
          rwa [Subtype.range_coe])) fun p hp => image_eq_zero_of_notMem_tsupport hp
    let φ : C_c(↥Pᶜ, ℝ) := ⟨⟨_, hf.comp continuous_subtype_val⟩, h2⟩
    rw [integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
    refine (RealRMK.integral_rieszMeasure Λ' φ).trans (congrArg Λ (hext _ _ (hi φ) fun p hp => ?_))
    rw [ho φ p hp, image_eq_zero_of_notMem_tsupport fun h => hfP h hp]

end BareCurves
