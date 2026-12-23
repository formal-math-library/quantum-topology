/-
Functions of class L²_1 on a punctured surface in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.UniformBounds

/-!
# Functions of class `L²_1` in coordinates

In a coordinate of a punctured surface a function of class `L²_1` has weak derivatives, and these
are given by its derivatives along the vector fields.

## Main definitions

* `EmbeddedContact.coordinateJet hY b Φ k`: the function `k` and its derivatives in a coordinate.

## Main results

* `EmbeddedContact.exists_quasiMeasurePreserving`, `EmbeddedContact.ae_forall_of_ae`: null sets.
* `EmbeddedContact.weakJet_ae_eq`: the derivatives of smooth functions.
* `EmbeddedContact.hasWeakPartial_coordinateJet`: the weak derivatives.
-/

universe u

open Complex FarFloer.Taubes FloerAnalysis Filter Manifold MeasureTheory Metric Set
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff ENNReal Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y)
  {Ψ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ} {f : v.Domain → ℂ}

/-- Null sets in a coordinate. -/
theorem exists_quasiMeasurePreserving (h : IsCoordinate v Y Ψ b Ω) (hΨ : InjOn Ψ Ω)
    (hΩ : Ω.Nonempty) : ∃ Φ : ℂ → surface v, (∀ ζ ∈ Ω, (Φ ζ : v.Domain) = Ψ ζ) ∧
      Measure.QuasiMeasurePreserving Φ (MeasureTheory.volume.restrict Ω)
        (surfaceMetric hY).volume := by
  classical
  obtain ⟨ζ₀, hζ₀⟩ := hΩ
  set Φ : ℂ → surface v := fun ζ => if hζ : ζ ∈ Ω then ⟨Ψ ζ, h.mem_interior hζ⟩ else
    ⟨Ψ ζ₀, h.mem_interior hζ₀⟩ with hΦ
  have h1 (ζ : ℂ) (hζ : ζ ∈ Ω) : (Φ ζ : v.Domain) = Ψ ζ := by simp [hΦ, hζ]
  have h2 : ContinuousOn Φ Ω := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact h.contMDiffOn.continuousOn.congr h1
  have hm := h.isOpen.measurableSet
  have h3 : Measurable Φ := by
    refine measurable_of_restrict_of_restrict_compl hm
      (continuousOn_iff_continuous_domRestrict.1 h2).measurable ?_
    have h4 : Ωᶜ.domRestrict Φ = fun _ => ⟨Ψ ζ₀, h.mem_interior hζ₀⟩ :=
      funext fun ζ => dif_neg ζ.2
    rw [h4]
    exact measurable_const
  refine ⟨Φ, h1, h3, Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_⟩
  rw [Measure.map_apply h3 hN, Measure.restrict_apply (h3 hN)]
  set s := Φ ⁻¹' N ∩ Ω
  have hs : MeasurableSet s := (h3 hN).inter hm
  have h4 := h.setLIntegral_image hY hs inter_subset_right (hΨ.mono inter_subset_right) 1
  simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ, mul_one] at h4
  have h5 : (surfaceMetric hY).volume {z : surface v | (z : v.Domain) ∈ Ψ '' s} = 0 := by
    refine measure_mono_null ?_ hN0
    rintro z ⟨ζ, hζ, e⟩
    have h6 : Φ ζ = z := Subtype.ext ((h1 ζ hζ.2).trans e)
    exact h6 ▸ hζ.1
  have h6 : AEMeasurable (fun ζ => ‖b ζ‖ₑ ^ 2) (MeasureTheory.volume.restrict s) :=
    (((h.contDiffOn.continuousOn.mono inter_subset_right).aemeasurable hs).enorm).pow_const 2
  rw [h5, eq_comm, lintegral_eq_zero_iff' h6, EventuallyEq, ae_restrict_iff' hs] at h4
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h4] with ζ hζ hζs
  simpa using h.ne_zero hζs.2 (by simpa using hζ hζs)

/-- Null sets of a coordinate on the punctured surface. -/
theorem ae_forall_of_ae (h : IsCoordinate v Y Ψ b Ω) (hΨ : InjOn Ψ Ω) {p : ℂ → Prop}
    (hp : ∀ᵐ ζ ∂MeasureTheory.volume.restrict Ω, p ζ) :
    ∀ᵐ z : surface v ∂(surfaceMetric hY).volume, ∀ ζ ∈ Ω, Ψ ζ = z → p ζ := by
  have hm := h.isOpen.measurableSet
  rw [ae_restrict_iff' hm, ae_iff] at hp
  set N := {ζ | ¬(ζ ∈ Ω → p ζ)}
  have h1 : MeasurableSet (toMeasurable MeasureTheory.volume N ∩ Ω) :=
    (measurableSet_toMeasurable _ _).inter hm
  have h2 := h.setLIntegral_image hY h1 inter_subset_right (hΨ.mono inter_subset_right) 1
  have h3 : MeasureTheory.volume (toMeasurable MeasureTheory.volume N ∩ Ω) = 0 :=
    measure_mono_null inter_subset_left ((measure_toMeasurable N).trans hp)
  rw [Measure.restrict_eq_zero.2 h3, lintegral_zero_measure] at h2
  simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ] at h2
  refine ae_iff.2 (measure_mono_null (fun z hz => ?_) h2)
  obtain ⟨ζ, hζ, e, hp⟩ : ∃ ζ ∈ Ω, Ψ ζ = z ∧ ¬p ζ := by simpa using hz
  exact ⟨ζ, ⟨subset_toMeasurable _ _ fun h => hp (h hζ), hζ⟩, e⟩

/-- The derivatives of a smooth function of class `L²_1`. -/
theorem weakJet_ae_eq {k : SobolevField hY}
    (hk : (MetricBundle.trivial (surfaceMetric hY) ℂ).IsJet k.1 fun z => f z) :
    ∀ᵐ z : surface v ∂(surfaceMetric hY).volume, weakJet hY k z = fieldJet Y f z := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ with hF
  filter_upwards [hk.fst_ae_eq, hk.snd_ae_eq] with z h1 h2
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : surface v => f z) z :=
    MetricBundle.isSmooth_trivial.1 hk.isSmooth z
  have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z :=
    (contMDiffAt_subtype_iff.1 h3).mdifferentiableAt (by simp)
  have h5 := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) z h4
    ((contMDiff_subtype_val (n := 1) (I := 𝓘(ℝ, ℂ)) z).mdifferentiableAt one_ne_zero)
  rw [mfderiv_opens_subtype_val] at h5
  have h6 (i : Fin 2) : F.jetGradient k z i = frameDeriv (surfaceFrame Y) i
      (fun z : surface v => f z) z := by
    have h7 : F.jetGradient k z = F.gradient (fun z : surface v => f z) z := h2
    rw [h7]
    exact MetricBundle.deriv_trivial i _ z
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z := ⟨_, rfl⟩
  have h7 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : surface v => f z) z = L :=
    (h5.trans (ContinuousLinearMap.comp_id _)).trans hL.symm
  have h8 : weakJet hY k z = (F.jetValue k z, F.jetGradient k z 0, F.jetGradient k z 1) := rfl
  have h9 : fieldJet Y f z = (f z, L (1 * Y z), L (I * Y z)) := by
    rw [one_mul, hL]
    rfl
  have h10 : F.jetValue k z = f z := h1
  rw [h8, h9, h10, h6, h6, frameDeriv, frameDeriv, h7]
  rfl

/-- Square integrals of jets on the punctured surface in a coordinate. -/
theorem eLpNorm_turnJet_comp_le (h : IsCoordinate v Y Ψ b Ω) (hΨ : InjOn Ψ Ω) {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ ζ ∈ Ω, ‖b ζ‖ ≤ K ∧ ‖(b ζ)⁻¹‖ ≤ K) {Φ : ℂ → surface v}
    (hΦ : ∀ ζ ∈ Ω, (Φ ζ : v.Domain) = Ψ ζ) (J : surface v → ℂ × ℂ × ℂ) :
    eLpNorm (fun ζ => turnJet (conj (b ζ)) (J (Φ ζ))) 2 (MeasureTheory.volume.restrict Ω) ≤
      ENNReal.ofReal ((1 + 2 * K) * K) * eLpNorm J 2 (surfaceMetric hY).volume := by
  have h1 (z : surface v) : Function.extend Subtype.val J 0 z = J z :=
    Subtype.val_injective.extend_apply J 0 z
  have h2 := eLpNorm_turnJet_le hY h hΨ hK hb (Function.extend Subtype.val J 0)
  simp only [h1] at h2
  refine (eLpNorm_congr_ae ?_).trans_le h2
  filter_upwards [ae_restrict_mem h.isOpen.measurableSet] with ζ hζ
  rw [← hΦ ζ hζ, h1]

/-- The jet of a function of class `L²_1` in a coordinate. -/
def coordinateJet (b : ℂ → ℂ) (Φ : ℂ → surface v) (k : SobolevField hY) (x : ℝ × ℝ) : ℂ × ℂ × ℂ :=
  turnJet (conj (b (equivRealProdCLM.symm x))) (weakJet hY k (Φ (equivRealProdCLM.symm x)))

/-- **Functions of class `L²_1` in a coordinate** have weak derivatives. -/
theorem hasWeakPartial_coordinateJet (h : IsCoordinate v Y Ψ b Ω) (hΨ : InjOn Ψ Ω) {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ ζ ∈ Ω, ‖b ζ‖ ≤ K ∧ ‖(b ζ)⁻¹‖ ≤ K) {Φ : ℂ → surface v}
    (hΦ : ∀ ζ ∈ Ω, (Φ ζ : v.Domain) = Ψ ζ) (hq : Measure.QuasiMeasurePreserving Φ
      (MeasureTheory.volume.restrict Ω) (surfaceMetric hY).volume) (k : SobolevField hY) :
    MemLp (coordinateJet hY b Φ k) 2
        (MeasureTheory.volume.restrict (equivRealProdCLM.symm ⁻¹' Ω)) ∧
      HasWeakPartial (equivRealProdCLM.symm ⁻¹' Ω) (1, 0) (fun x => (coordinateJet hY b Φ k x).1)
        (fun x => (coordinateJet hY b Φ k x).2.1) ∧
      HasWeakPartial (equivRealProdCLM.symm ⁻¹' Ω) (0, 1) (fun x => (coordinateJet hY b Φ k x).1)
        fun x => (coordinateJet hY b Φ k x).2.2 := by
  set e := equivRealProdCLM.symm with he
  set U := e ⁻¹' Ω
  have hm := h.isOpen.measurableSet
  have hmp : MeasurePreserving e (MeasureTheory.volume.restrict U)
      (MeasureTheory.volume.restrict Ω) :=
    (volume_preserving_equiv_real_prod.symm measurableEquivRealProd).restrict_preimage hm
  have ht : Continuous fun p : ℂ × ℂ × ℂ × ℂ => turnJet p.1 p.2 := by
    unfold turnJet
    fun_prop
  have h1 (k : SobolevField hY) : AEStronglyMeasurable (fun ζ => turnJet (conj (b ζ))
      (weakJet hY k (Φ ζ))) (MeasureTheory.volume.restrict Ω) := by
    refine ht.comp_aestronglyMeasurable (AEStronglyMeasurable.prodMk
      (continuous_conj.comp_aestronglyMeasurable
        (h.contDiffOn.continuousOn.aestronglyMeasurable hm))
      ((memLp_weakJet k).1.comp_quasiMeasurePreserving hq))
  have h2 (k : SobolevField hY) : MemLp (coordinateJet hY b Φ k) 2
      (MeasureTheory.volume.restrict U) := by
    refine MemLp.comp_measurePreserving (g := fun ζ => turnJet (conj (b ζ)) (weakJet hY k (Φ ζ)))
      ⟨h1 k, (eLpNorm_turnJet_comp_le hY h hΨ hK hb hΦ _).trans_lt ?_⟩ hmp
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_weakJet k).2
  have h3 (k k' : SobolevField hY) : eLpNorm (coordinateJet hY b Φ k - coordinateJet hY b Φ k') 2
      (MeasureTheory.volume.restrict U) ≤ ENNReal.ofReal ((1 + 2 * K) * K) * (2 * ‖k - k'‖ₑ) := by
    have k1 : eLpNorm (coordinateJet hY b Φ k - coordinateJet hY b Φ k') 2
        (MeasureTheory.volume.restrict U) = eLpNorm (fun ζ => turnJet (conj (b ζ))
          (weakJet hY k (Φ ζ)) - turnJet (conj (b ζ)) (weakJet hY k' (Φ ζ))) 2
            (MeasureTheory.volume.restrict Ω) :=
      eLpNorm_comp_measurePreserving (g := fun ζ => turnJet (conj (b ζ))
        (weakJet hY k (Φ ζ)) - turnJet (conj (b ζ)) (weakJet hY k' (Φ ζ))) ((h1 k).sub (h1 k')) hmp
    rw [k1]
    refine (eLpNorm_congr_ae ?_).trans_le ((eLpNorm_turnJet_comp_le hY h hΨ hK hb hΦ _).trans
      (mul_le_mul_right (eLpNorm_weakJet_le_two_mul (k - k')) _))
    filter_upwards [hq.ae (weakJet_sub_ae k k')] with ζ hζ
    rw [hζ, turnJet_sub]
  refine ⟨h2 k, ?_⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  refine MetricBundle.jets_induction (F := MetricBundle.trivial (surfaceMetric hY) ℂ)
    (P := fun k => HasWeakPartial U (1, 0) (fun x => (coordinateJet hY b Φ k x).1)
        (fun x => (coordinateJet hY b Φ k x).2.1) ∧
      HasWeakPartial U (0, 1) (fun x => (coordinateJet hY b Φ k x).1)
        fun x => (coordinateJet hY b Φ k x).2.2) ?_ (fun k w hw hk => ?_) k
  · refine IsSeqClosed.isClosed fun k k₀ hk hlim => ?_
    have k1 : Tendsto (fun n => eLpNorm (coordinateJet hY b Φ (k n) - coordinateJet hY b Φ k₀) 2
        (MeasureTheory.volume.restrict U)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le)
        fun n => h3 (k n) k₀
      have k2 : Tendsto (fun n => ‖k n - k₀‖ₑ) atTop (𝓝 0) := by
        simpa only [ofReal_norm, ENNReal.ofReal_zero] using
          ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
      simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul k2 (.inr (by simp)))
        (.inr ENNReal.ofReal_ne_top)
    have k2 (L : ℂ × ℂ × ℂ →L[ℝ] ℂ) (hL : ∀ q, ‖L q‖ ≤ ‖q‖) :
        Tendsto (fun n => eLpNorm ((fun x => L (coordinateJet hY b Φ (k n) x)) -
          fun x => L (coordinateJet hY b Φ k₀ x)) 2 (MeasureTheory.volume.restrict U)) atTop
            (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k1 (fun n => zero_le)
        fun n => eLpNorm_mono fun x => ?_
      rw [Pi.sub_apply, Pi.sub_apply, ← map_sub]
      exact hL _
    have k3 := k2 (.fst ℝ ℂ (ℂ × ℂ)) fun q => norm_fst_le q
    have k4 := k2 (.comp (.fst ℝ ℂ ℂ) (.snd ℝ ℂ (ℂ × ℂ))) fun q =>
      (norm_fst_le q.2).trans (norm_snd_le q)
    have k5 := k2 (.comp (.snd ℝ ℂ ℂ) (.snd ℝ ℂ (ℂ × ℂ))) fun q =>
      (norm_snd_le q.2).trans (norm_snd_le q)
    exact ⟨.of_tendsto (p := 2) (fun n => (hk n).1) (fun n => (h2 _).fst) (fun n => (h2 _).snd.fst)
      (h2 _).fst (h2 _).snd.fst k3 k4, .of_tendsto (p := 2) (fun n => (hk n).2)
        (fun n => (h2 _).fst) (fun n => (h2 _).snd.snd) (h2 _).fst (h2 _).snd.snd k3 k5⟩
  · obtain ⟨f, rfl⟩ : ∃ f : v.Domain → ℂ, w = fun z : surface v => f z :=
      ⟨Function.extend Subtype.val w 0, funext fun z =>
        (Subtype.val_injective.extend_apply w 0 z).symm⟩
    have k0 (z : v.Domain) (hz : z ∈ v.interior) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z :=
      contMDiffAt_subtype_iff.1 (MetricBundle.isSmooth_trivial.1 hk.isSmooth ⟨z, hz⟩)
    have k1 : ∀ᵐ x ∂MeasureTheory.volume.restrict U,
        coordinateJet hY b Φ k x = discJet (f ∘ Ψ) (e x) := by
      refine hmp.quasiMeasurePreserving.ae
        (p := fun ζ => turnJet (conj (b ζ)) (weakJet hY k (Φ ζ)) = discJet (f ∘ Ψ) ζ) ?_
      filter_upwards [hq.ae (weakJet_ae_eq hY hk), ae_restrict_mem hm] with ζ k2 k3
      rw [k2, hΦ ζ k3, discJet_comp h k3 ((k0 _ (h.mem_interior k3)).mdifferentiableAt (by simp))]
    have k2 : IsOpen U := h.isOpen.preimage e.continuous
    have k3 : ContDiffOn ℝ 1 (fun x => (f ∘ Ψ) (e x)) (interior U) := by
      rw [k2.interior_eq]
      exact ((h.contDiffOn_comp fun z hz => (k0 z hz).contMDiffWithinAt).of_le (by simp)).comp
        e.contDiff.contDiffOn fun x hx => hx
    have k4 (x y : ℝ × ℝ) : fderiv ℝ (fun x => (f ∘ Ψ) (e x)) x y = fderiv ℝ (f ∘ Ψ) (e x) (e y) :=
      DFunLike.congr_fun (e.comp_right_fderiv (f := f ∘ Ψ) (x := x)) y
    have k5 : e (1, 0) = 1 := by simp [he, equivRealProdCLM_symm_apply]
    have k6 : e (0, 1) = I := by simp [he, equivRealProdCLM_symm_apply]
    refine ⟨(hasWeakPartial_fderiv k3).congr ?_ ?_, (hasWeakPartial_fderiv k3).congr ?_ ?_⟩
    all_goals filter_upwards [k1] with x hx
    all_goals rw [hx]
    · rfl
    · rw [k4, k5]
      rfl
    · rfl
    · rw [k4, k6]
      rfl

end EmbeddedContact
