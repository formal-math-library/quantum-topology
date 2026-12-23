/-
Weak derivatives of functions of class L²_1 on a punctured surface along its vector field.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.WeakJet
import Canon.Lemmas.FloerApplications.Taubes.Surface.Embedding

/-!
# Weak jets on a punctured surface

A function of class `L²_1` on a punctured surface and its derivatives along the vector fields `Y`
and `i Y` are square integrable functions.  We record how they change when the function is
multiplied by a cut-off, and how bounded fields of linear maps act on them.

## Main definition

* `EmbeddedContact.jetPart hY`: the function and its derivatives.

## Main results

* `EmbeddedContact.ae_weakJet_jetSmul`: the rule of Leibniz.
* `EmbeddedContact.exists_forall_exists_norm_le`: the functions are small on small sets.
* `EmbeddedContact.IsRegularTerm.exists_norm_le`: the bound of a regular linear equation.
-/

universe u

open Complex FarFloer.Taubes Filter MeasureTheory Metric FurtherProofs.InstantonKnot Set Manifold
open scoped ContDiff Manifold Topology ENNReal NNReal

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hY : IsSurfaceField v σ l Y)

/-- The value and the derivatives along `Y` and `i Y` of a function of class `L²_1`, as square
integrable functions. -/
def jetPart : Fin 3 → SobolevField hY →L[ℝ] SquareField hY :=
  let F := MetricBundle.trivial (surfaceMetric hY) ℂ
  Fin.cons F.jetValue fun i =>
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℂ) i).compLpL 2 (surfaceMetric hY).volume ∘L
      F.jetGradient

theorem ae_weakJet_eq (K : SobolevField hY) : ∀ᵐ z ∂(surfaceMetric hY).volume,
    weakJet hY K z = (jetPart hY 0 K z, jetPart hY 1 K z, jetPart hY 2 K z) := by
  have h (i : Fin 2) := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℂ) i).coeFn_compLpL
    ((MetricBundle.trivial (surfaceMetric hY) ℂ).jetGradient K)
  filter_upwards [h 0, h 1] with z h0 h1
  exact Prod.ext rfl (Prod.ext h0.symm h1.symm)

theorem norm_jetPart_le (i : Fin 3) (K : SobolevField hY) : ‖jetPart hY i K‖ ≤ ‖K‖ := by
  induction i using Fin.cases with
  | zero => exact WithLp.norm_fst_le _ K.1
  | succ i =>
    refine le_trans ?_ (WithLp.norm_snd_le _ K.1)
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℂ) i).coeFn_compLpL
      ((MetricBundle.trivial (surfaceMetric hY) ℂ).jetGradient K)] with z hz
    exact (congrArg (‖·‖) hz).trans_le (PiLp.norm_apply_le _ i)

/-- **The rule of Leibniz.** -/
theorem ae_weakJet_jetSmul {φ : surface v → ℝ} (hφ : IsBoundedCutoff (surfaceMetric hY).frame φ)
    (K : SobolevField hY) : ∀ᵐ z ∂(surfaceMetric hY).volume,
      weakJet hY ((MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hφ K) z =
        φ z • weakJet hY K z + (0, frameDeriv (surfaceFrame Y) 0 φ z • (weakJet hY K z).1,
          frameDeriv (surfaceFrame Y) 1 φ z • (weakJet hY K z).1) := by
  filter_upwards [MetricBundle.coeFn_jetValue_jetSmul hφ K,
    MetricBundle.coeFn_jetGradient_jetSmul hφ K] with z h1 h2
  have h3 (i : Fin 2) : (MetricBundle.trivial (surfaceMetric hY) ℂ).jetGradient
      ((MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hφ K) z i =
        φ z • (MetricBundle.trivial (surfaceMetric hY) ℂ).jetGradient K z i +
          frameDeriv (surfaceFrame Y) i φ z • (weakJet hY K z).1 := by
    rw [h2, PiLp.add_apply, MetricFrame.tensorDeriv_apply]
    rfl
  exact Prod.ext (h1.trans (add_zero _).symm) (Prod.ext (h3 0) (h3 1))

/-- The principal part of the operator almost everywhere. -/
theorem ae_diracOperator_eq (K : SobolevField hY) : ∀ᵐ z ∂(surfaceMetric hY).volume,
    (MetricBundle.trivial (surfaceMetric hY) ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 K z =
      (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 := by
  filter_upwards [MetricBundle.coeFn_diracOperator_zero (γ := ![.id ℝ ℂ, mulI]) K] with z hz
  rw [hz, Fin.sum_univ_two]
  rfl

/-- A function is the sum of its products with a cut-off and the complementary one. -/
theorem jetSmul_add_jetSmul {φ ψ : surface v → ℝ} (hφ : IsBoundedCutoff (surfaceMetric hY).frame φ)
    (hψ : IsBoundedCutoff (surfaceMetric hY).frame ψ) (h : ∀ z, φ z + ψ z = 1)
    (K : SobolevField hY) : (MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hφ K +
      (MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hψ K = K := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  refine MetricBundle.jets_induction (isClosed_eq ((F.jetSmul hφ).continuous.add
    (F.jetSmul hψ).continuous) continuous_id) (fun J u _ hJ => Subtype.ext ?_) K
  have h1 : (fun z => φ z • u z + ψ z • u z) = u := funext fun z => by
    rw [← add_smul, h, one_smul]
  have h2 := (hJ.smulJet hφ).add (hJ.smulJet hψ)
  rw [h1] at h2
  exact h2.eq hJ

section Regular

variable {θ : v.Domain → ℂ} {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

/-- A bounded field of maps of jets acts on functions of class `L²_1`. -/
theorem exists_termMap (hB : ContinuousOn B v.interior) (hb : ∃ C, ∀ z ∈ v.interior, ‖B z‖ ≤ C) :
    ∃ D : SobolevField hY →L[ℝ] SquareField hY, ∀ K, ∀ᵐ z ∂(surfaceMetric hY).volume,
      D K z = B z (weakJet hY K z) := by
  obtain ⟨C, hC⟩ := hb
  have h0 : Continuous fun z : surface v => B z :=
    hB.comp_continuous continuous_subtype_val fun z => z.2
  have h1 (P : ℂ →L[ℝ] ℂ × ℂ × ℂ) :
      MemLp (fun z : surface v => (B z).comp P) ∞ (surfaceMetric hY).volume :=
    memLp_top_of_bound (h0.clm_comp continuous_const).aestronglyMeasurable (C * ‖P‖)
      (ae_of_all _ fun z => ((B z).opNorm_comp_le P).trans
        (mul_le_mul_of_nonneg_right (hC z z.2) (norm_nonneg _)))
  let P : Fin 3 → ℂ →L[ℝ] ℂ × ℂ × ℂ := ![.inl ℝ ℂ _, (ContinuousLinearMap.inr ℝ ℂ _).comp
    (.inl ℝ ℂ ℂ), (ContinuousLinearMap.inr ℝ ℂ _).comp (.inr ℝ ℂ ℂ)]
  refine ⟨∑ i, fieldMulL _ _ (h1 (P i)) ∘L jetPart hY i, fun K => ?_⟩
  filter_upwards [ae_all_iff.2 fun i => coeFn_fieldMulL (h1 (P i)) (jetPart hY i K),
    Lp.coeFn_finsetSum Finset.univ fun i => fieldMulL _ _ (h1 (P i)) (jetPart hY i K),
    ae_weakJet_eq hY K] with z k1 k2 k3
  rw [k3]
  refine Eq.trans ?_ (k2.trans ?_)
  · simp
  · rw [Finset.sum_apply, Finset.sum_congr rfl fun i _ => k1 i, Fin.sum_univ_three]
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    simp [← map_add]

/-- The integral of the product with a function with compact support. -/
theorem exists_weakPairing [CompactSpace v.Domain] [T2Space v.Domain] (hθ : Continuous θ)
    (hθs : tsupport θ ⊆ v.interior) :
    ∃ L : SobolevField hY →L[ℝ] ℝ, ∀ K,
      L K = ∫ z : surface v, (θ z * (weakJet hY K z).1).re ∂(surfaceMetric hY).volume := by
  have h3 : MemLp (fun z : surface v => (starRingEnd ℂ) (θ z)) 2 (surfaceMetric hY).volume :=
    (memLp_of_tsupport_subset hY hθ hθs 2).star
  refine ⟨innerSL ℝ h3.toLp ∘L (MetricBundle.trivial (surfaceMetric hY) ℂ).jetValue, fun K => ?_⟩
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  filter_upwards [h3.coeFn_toLp] with z hz
  rw [hz, Complex.inner, Complex.conj_conj]
  exact congrArg re (mul_comm _ _)

/-- **The bound of a regular linear equation.** -/
theorem IsRegularTerm.exists_norm_le [CompactSpace v.Domain] [T2Space v.Domain]
    (hB : ContinuousOn B v.interior) (hb : ∃ C, ∀ z ∈ v.interior, ‖B z‖ ≤ C)
    (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)
    (h : IsRegularTerm hY θ B) : ∃ c > 0, ∀ (K : SobolevField hY) (g : SquareField hY),
      (∀ᵐ z ∂(surfaceMetric hY).volume,
        (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 = B z (weakJet hY K z) + g z) →
          ‖K‖ ≤ c * (‖g‖ +
            |∫ z : surface v, (θ z * (weakJet hY K z).1).re ∂(surfaceMetric hY).volume|) := by
  obtain ⟨D, hD⟩ := exists_termMap hY hB hb
  obtain ⟨L, hL⟩ := exists_weakPairing hY hθ hθs
  set D₀ := (MetricBundle.trivial (surfaceMetric hY) ℂ).diracOperator ![.id ℝ ℂ, mulI] 0
  have h1 (K : SobolevField hY) (g : SquareField hY) : (D₀ - D) K = g ↔
      ∀ᵐ z ∂(surfaceMetric hY).volume,
        (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 = B z (weakJet hY K z) + g z := by
    have h0 := ae_diracOperator_eq hY K
    refine ⟨fun h1 => ?_, fun h1 => Lp.ext ?_⟩
    · filter_upwards [h0, hD K, Lp.coeFn_sub (D₀ K) (D K)] with z k1 k2 k3
      have k4 : D₀ K - D K = g := h1
      rw [k4, Pi.sub_apply, k1, k2] at k3
      rw [k3]
      simp
    · filter_upwards [h0, hD K, Lp.coeFn_sub (D₀ K) (D K), h1] with z k1 k2 k3 k4
      refine k3.trans ?_
      rw [Pi.sub_apply, k1, k2, k4]
      simp
  let Λ : SobolevField hY →L[ℝ] SquareField hY × ℝ := (D₀ - D).prod L
  have h2 : Function.Bijective Λ := by
    refine Function.bijective_iff_existsUnique _ |>.2 fun p => ?_
    obtain ⟨K, ⟨k1, k2⟩, k3⟩ := h p.1 p.2
    refine ⟨K, Prod.ext ((h1 K p.1).2 k1) ((hL K).trans k2), fun K' hK' => k3 K' ⟨?_, ?_⟩⟩
    · exact (h1 K' p.1).1 (congrArg Prod.fst hK')
    · exact (hL K').symm.trans (congrArg Prod.snd hK')
  let e := ContinuousLinearEquiv.ofBijective Λ (LinearMap.ker_eq_bot.2 h2.1)
    (LinearMap.range_eq_top.2 h2.2)
  refine ⟨‖(e.symm : SquareField hY × ℝ →L[ℝ] SobolevField hY)‖ + 1, by positivity,
    fun K g hK => ?_⟩
  have h3 : e K = (g, L K) := Prod.ext ((h1 K g).2 hK) rfl
  have h4 : K = (e.symm : SquareField hY × ℝ →L[ℝ] SobolevField hY) (g, L K) := by
    rw [← h3]
    simp
  rw [← hL]
  have h5 := (e.symm : SquareField hY × ℝ →L[ℝ] SobolevField hY).le_opNorm (g, L K)
  rw [← h4] at h5
  refine h5.trans (mul_le_mul (by linarith) (max_le ?_ ?_) (norm_nonneg _) (by positivity))
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg g)

end Regular

/-- On small sets functions of class `L²_1` have small square integrals. -/
theorem exists_forall_exists_norm_le [CompactSpace v.Domain] [T2Space v.Domain] :
    ∃ C > 0, ∀ (r : ℝ) (Z : Set (surface v)), 0 ≤ r →
      (surfaceMetric hY).volume Z ≤ ENNReal.ofReal (r ^ 4) → ∀ K : SobolevField hY,
        ∃ h : SquareField hY, ‖h‖ ≤ C * r * ‖K‖ ∧
          ∀ᵐ z ∂(surfaceMetric hY).volume, z ∈ Z → ‖(weakJet hY K z).1‖ ≤ ‖h z‖ := by
  obtain ⟨C, hC⟩ := exists_isEmbedded_surface hY
  refine ⟨C + 1, by positivity, fun r Z hr hZ K => ?_⟩
  set μ := (surfaceMetric hY).volume
  set f := (MetricBundle.trivial (surfaceMetric hY) ℂ).jetValue K
  have h1 := measurableSet_toMeasurable μ Z
  have h2 : eLpNorm ((toMeasurable μ Z).indicator f) 2 μ ≤ ENNReal.ofReal ((C + 1) * r * ‖K‖) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict h1]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 4) (by norm_num)
      (Lp.aestronglyMeasurable f).restrict).trans ?_
    have h3 : (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal : ℝ) = (4 : ℝ)⁻¹ := by norm_num
    have h4 : (μ.restrict (toMeasurable μ Z)) univ ≤ ENNReal.ofReal (r ^ 4) := by
      rwa [Measure.restrict_apply_univ, measure_toMeasurable]
    have h5 : ENNReal.ofReal (r ^ 4) ^ (4 : ℝ)⁻¹ = ENNReal.ofReal r := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      congr 1
      exact_mod_cast Real.pow_rpow_inv_natCast hr (n := 4) (by norm_num)
    rw [h3]
    refine (mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (hC K))
      ((ENNReal.rpow_le_rpow h4 (by norm_num)).trans_eq h5)).trans ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : 0 ≤ r * ‖K‖ := by positivity
    nlinarith
  have h3 : MemLp ((toMeasurable μ Z).indicator f) 2 μ := (Lp.memLp f).indicator h1
  refine ⟨h3.toLp, ?_, ?_⟩
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  · filter_upwards [h3.coeFn_toLp] with z hz hzZ
    rw [hz, indicator_of_mem (subset_toMeasurable μ Z hzZ)]
    exact le_rfl

end EmbeddedContact
