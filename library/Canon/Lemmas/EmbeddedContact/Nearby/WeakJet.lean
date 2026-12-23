/-
The values and the derivatives of functions of class `L²_1` on a punctured surface.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution

/-!
# Jets of functions of class `L²_1` on a punctured surface

The value and the derivatives of a function `k` of class `L²_1` are square integrable and depend
linearly on `k`.  So Lipschitz functions of them define Lipschitz maps to the square integrable
functions.

## Main results

* `EmbeddedContact.memLp_weakJet`, `EmbeddedContact.weakJet_add_ae`,
  `EmbeddedContact.weakJet_smul_ae`: the jet is square integrable and linear.
* `EmbeddedContact.eLpNorm_weakJet_le_two_mul`, `EmbeddedContact.enorm_le_eLpNorm_weakJet`: the norms.
* `EmbeddedContact.surfaceMap_weakJet_ae`: the operator `df(Y) + i df(i Y) + T f`.
* `EmbeddedContact.exists_superposition`: Lipschitz functions of the jet.
-/

universe u

open Complex FarFloer.Taubes Filter MeasureTheory Metric FurtherProofs.InstantonKnot Set
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} [T1Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  {hY : IsSurfaceField v σ l Y}

/-- The jet is square integrable. -/
theorem memLp_weakJet (k : SobolevField hY) :
    MemLp (fun z => weakJet hY k z) 2 (surfaceMetric hY).volume := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  have h (i : Fin 2) : MemLp (fun z => F.jetGradient k z i) 2 (surfaceMetric hY).volume :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℂ) i).comp_memLp' (Lp.memLp (F.jetGradient k))
  exact memLp_prod_iff.2 ⟨Lp.memLp (F.jetValue k), memLp_prod_iff.2 ⟨h 0, h 1⟩⟩

theorem weakJet_add_ae (k k' : SobolevField hY) : weakJet hY (k + k') =ᵐ[(surfaceMetric hY).volume]
    fun z => weakJet hY k z + weakJet hY k' z := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  filter_upwards [Lp.coeFn_add (F.jetValue k) (F.jetValue k'),
    Lp.coeFn_add (F.jetGradient k) (F.jetGradient k')] with z h1 h2
  rw [← map_add] at h1 h2
  exact Prod.ext h1 (Prod.ext (congrArg (fun q : PiLp 2 fun _ : Fin 2 => ℂ => q 0) h2)
    (congrArg (fun q : PiLp 2 fun _ : Fin 2 => ℂ => q 1) h2))

theorem weakJet_smul_ae (c : ℝ) (k : SobolevField hY) :
    weakJet hY (c • k) =ᵐ[(surfaceMetric hY).volume] fun z => c • weakJet hY k z := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  filter_upwards [Lp.coeFn_smul c (F.jetValue k), Lp.coeFn_smul c (F.jetGradient k)] with z h1 h2
  rw [← map_smul] at h1 h2
  exact Prod.ext h1 (Prod.ext (congrArg (fun q : PiLp 2 fun _ : Fin 2 => ℂ => q 0) h2)
    (congrArg (fun q : PiLp 2 fun _ : Fin 2 => ℂ => q 1) h2))

theorem weakJet_sub_ae (k k' : SobolevField hY) : weakJet hY (k - k') =ᵐ[(surfaceMetric hY).volume]
    fun z => weakJet hY k z - weakJet hY k' z := by
  filter_upwards [weakJet_add_ae k (-k'), weakJet_smul_ae (-1) k'] with z h1 h2
  rw [neg_smul, one_smul, neg_smul, one_smul] at h2
  rw [sub_eq_add_neg, h1, h2, sub_eq_add_neg]

theorem weakJet_zero_ae : weakJet hY 0 =ᵐ[(surfaceMetric hY).volume] fun _ => 0 := by
  filter_upwards [weakJet_smul_ae 0 (0 : SobolevField hY)] with z h
  rwa [zero_smul, zero_smul] at h

/-- The jet is bounded by the norm of `L²_1`. -/
theorem eLpNorm_weakJet_le_two_mul (k : SobolevField hY) :
    eLpNorm (fun z => weakJet hY k z) 2 (surfaceMetric hY).volume ≤ 2 * ‖k‖ₑ := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  have h1 : ‖F.jetValue k‖ₑ ≤ ‖k‖ₑ := enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ k.1)
  have h2 : ‖F.jetGradient k‖ₑ ≤ ‖k‖ₑ := enorm_le_iff_norm_le.2 (WithLp.norm_snd_le _ k.1)
  rw [Lp.enorm_def] at h1 h2
  refine (eLpNorm_mono (g := fun z => ‖F.jetValue k z‖ + ‖F.jetGradient k z‖) fun z => ?_).trans
    ((eLpNorm_add_le (Lp.aestronglyMeasurable _).norm (Lp.aestronglyMeasurable _).norm
      one_le_two).trans ?_)
  · rw [Real.norm_of_nonneg (by positivity)]
    have h3 (i : Fin 2) := PiLp.norm_apply_le (F.jetGradient k z) i
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) ((max_le (h3 0) (h3 1)).trans
      (le_add_of_nonneg_left (norm_nonneg _)))
  · rw [eLpNorm_norm, eLpNorm_norm, two_mul]
    exact add_le_add h1 h2

/-- The jet bounds the norm of `L²_1`. -/
theorem enorm_le_eLpNorm_weakJet (k : SobolevField hY) :
    ‖k‖ₑ ≤ 3 * eLpNorm (fun z => weakJet hY k z) 2 (surfaceMetric hY).volume := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  have h1 : ‖k‖ ≤ ‖F.jetValue k‖ + ‖F.jetGradient k‖ := by
    have h : ‖k‖ ^ 2 = ‖F.jetValue k‖ ^ 2 + ‖F.jetGradient k‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 k.1
    refine le_of_sq_le_sq (h.trans_le ?_) (by positivity)
    nlinarith [norm_nonneg (F.jetValue k), norm_nonneg (F.jetGradient k)]
  have h2 : eLpNorm (F.jetValue k) 2 (surfaceMetric hY).volume ≤
      eLpNorm (fun z => weakJet hY k z) 2 (surfaceMetric hY).volume :=
    eLpNorm_mono fun z => norm_fst_le (weakJet hY k z)
  have h3 : eLpNorm (F.jetGradient k) 2 (surfaceMetric hY).volume ≤
      ENNReal.ofReal 2 * eLpNorm (fun z => weakJet hY k z) 2 (surfaceMetric hY).volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => ?_) 2
    have h : ‖F.jetGradient k z‖ ^ 2 = ∑ i, ‖F.jetGradient k z i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 _ _
    have h0 : ‖F.jetGradient k z 0‖ ≤ ‖weakJet hY k z‖ :=
      (norm_fst_le (weakJet hY k z).2).trans (norm_snd_le _)
    have h1 : ‖F.jetGradient k z 1‖ ≤ ‖weakJet hY k z‖ :=
      (norm_snd_le (weakJet hY k z).2).trans (norm_snd_le _)
    rw [Fin.sum_univ_two] at h
    refine le_of_sq_le_sq (h.trans_le ?_) (by positivity)
    nlinarith [norm_nonneg (F.jetGradient k z 0), norm_nonneg (F.jetGradient k z 1)]
  rw [← Lp.enorm_def] at h2 h3
  have h4 : ‖k‖ₑ ≤ ‖F.jetValue k‖ₑ + ‖F.jetGradient k‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm (F.jetValue k), ← ofReal_norm (F.jetGradient k),
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h1
  refine (h4.trans (add_le_add h2 h3)).trans_eq ?_
  rw [ENNReal.ofReal_ofNat]
  ring

/-- The operator `f ↦ df(Y) + i df(i Y) + T f` in terms of the jet. -/
theorem surfaceMap_weakJet_ae {T : v.Domain → ℂ →L[ℝ] ℂ}
    (hT : MemLp (fun z : surface v => T z) ∞ (surfaceMetric hY).volume) (k : SobolevField hY) :
    surfaceMap hY hT k =ᵐ[(surfaceMetric hY).volume] fun z =>
      (weakJet hY k z).2.1 + I * (weakJet hY k z).2.2 + T z (weakJet hY k z).1 := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  have h0 : surfaceMap hY hT k = _ := F.diracOperator_eq_add k
  rw [h0]
  filter_upwards [F.coeFn_diracOperator_zero (γ := ![.id ℝ ℂ, mulI]) k,
    coeFn_fieldMulL hT (F.jetValue k), Lp.coeFn_add (F.diracOperator ![.id ℝ ℂ, mulI] 0 k)
      (fieldMulL _ (fun z : surface v => T z) hT (F.jetValue k))] with z h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2, Fin.sum_univ_two]
  rfl

/-- **Lipschitz functions of the jet** define Lipschitz maps to the square integrable functions. -/
theorem exists_superposition {G : v.Domain → ℂ × ℂ × ℂ → ℂ} {L : ℝ}
    (hG : ContinuousOn (fun x : v.Domain × ℂ × ℂ × ℂ => G x.1 x.2) (v.interior ×ˢ univ))
    (h0 : ∀ z ∈ v.interior, G z 0 = 0) (hL0 : 0 ≤ L)
    (hL : ∀ z ∈ v.interior, ∀ q q', ‖G z q - G z q'‖ ≤ L * ‖q - q'‖) :
    ∃ N : SobolevField hY → SquareField hY,
      (∀ k, N k =ᵐ[(surfaceMetric hY).volume] fun z => G z (weakJet hY k z)) ∧
        ∀ k k', ‖N k - N k'‖ ≤ 2 * L * ‖k - k'‖ := by
  have hc : Continuous fun x : surface v × ℂ × ℂ × ℂ => G x.1 x.2 :=
    hG.comp_continuous (continuous_subtype_val.prodMap continuous_id) fun x => ⟨x.1.2, mem_univ _⟩
  have hm (k : SobolevField hY) :
      MemLp (fun z : surface v => G z (weakJet hY k z)) 2 (surfaceMetric hY).volume := by
    refine (memLp_weakJet k).of_le_mul (c := L) (hc.measurable.comp_aemeasurable
      (aemeasurable_id.prodMk (memLp_weakJet k).1.aemeasurable)).aestronglyMeasurable
      (.of_forall fun z => ?_)
    simpa [h0 z z.2] using hL z z.2 (weakJet hY k z) 0
  refine ⟨fun k => (hm k).toLp, fun k => (hm k).coeFn_toLp, fun k k' => ?_⟩
  have h : eLpNorm ((hm k).toLp - (hm k').toLp : SquareField hY) 2 (surfaceMetric hY).volume ≤
      ENNReal.ofReal L * eLpNorm (fun z => weakJet hY (k - k') z) 2 (surfaceMetric hY).volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
    filter_upwards [Lp.coeFn_sub (hm k).toLp (hm k').toLp, (hm k).coeFn_toLp, (hm k').coeFn_toLp,
      weakJet_sub_ae k k'] with z h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
    exact hL z z.2 _ _
  rw [← Lp.enorm_def] at h
  have h' := h.trans (mul_le_mul_right (eLpNorm_weakJet_le_two_mul (k - k')) _)
  have e : ENNReal.ofReal L * (2 * ‖k - k'‖ₑ) = ENNReal.ofReal (2 * L * ‖k - k'‖) := by
    rw [mul_comm 2 L, mul_assoc, ENNReal.ofReal_mul hL0, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ofReal_norm]
  rwa [e, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'

variable [CompactSpace v.Domain] [T2Space v.Domain] {θ : v.Domain → ℂ}

omit [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Functions with support off the punctures have compact support on the punctured surface. -/
theorem hasCompactSupport_surface (hθs : tsupport θ ⊆ v.interior) :
    HasCompactSupport fun z : surface v => θ z :=
  .intro ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff (hθs.trans_eq
    Subtype.range_coe.symm)).2 (isClosed_tsupport θ).isCompact) fun _ hz =>
      image_eq_zero_of_notMem_tsupport (f := θ) hz

variable (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)
include hθ hθs

variable (hY) in
/-- Continuous functions with support off the punctures are integrable to each power. -/
theorem memLp_of_tsupport_subset (p : ℝ≥0∞) :
    MemLp (fun z : surface v => θ z) p (surfaceMetric hY).volume :=
  (hθ.comp continuous_subtype_val).memLp_of_hasCompactSupport (hasCompactSupport_surface hθs)

/-- Their products with functions of class `L²_1` are integrable. -/
theorem integrable_mul_weakJet (k : SobolevField hY) :
    Integrable (fun z : surface v => (θ z * (weakJet hY k z).1).re) (surfaceMetric hY).volume :=
  ((memLp_of_tsupport_subset hY hθ hθs 2).integrable_mul (memLp_weakJet k).fst).re

end EmbeddedContact
