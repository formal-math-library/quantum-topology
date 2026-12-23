/-
Limits of integrals which concentrate on the face of a cluster.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.CutoffScaling
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PolarModel

/-!
# Limits of integrals in coordinates with a scale

A dominated family whose limit in coordinates with a scale `r` is the radial derivative of the
cutoff at `r ^ 2 * q` times a function of the other coordinates has as limit of its integrals the
integral of this function.

* `BVBFV.integrableOn_scaling`: integrability after a substitution of a linear map.
* `BVBFV.apply_polarScaleFrame`: forms on the frame of coordinates with a scale.
* `BVBFV.integrableOn_image_polar`: integrability in coordinates with a scale.
* `BVBFV.tendsto_integral_polar`: the limit.
-/

open Filter Function MeasureTheory Module Set
open scoped Topology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 512

noncomputable section

namespace BVBFV

variable {n k m kB mB kU mU : ℕ}
  {L : PolarModel n kB mB kU mU →L[ℝ] ConfigurationVector n k m}
  {h : k * (n + 1) + m * n = kB * (n + 1) + mB * n + 1 + (kU * (n + 1) + mU * n)}
  {s : ℝ}

/-- Integrability of the coefficient of forms of top degree after the substitution of a linear map
of positive determinant. -/
theorem integrableOn_scaling {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {D : ℕ} (e : Basis (Fin D) ℝ V) (T : V →L[ℝ] V) (hT : 0 < T.det)
    (Ω : V → (Fin D → V) → ℝ) (hΩ : ∀ v, ∃ ζ : V [⋀^Fin D]→ₗ[ℝ] ℝ, ∀ w, Ω v w = ζ w)
    {A : Set V} (hA : MeasurableSet A) (hint : IntegrableOn (fun v => Ω v e) A μ) :
    IntegrableOn (fun v => Ω (T v) (⇑T ∘ ⇑e)) (T ⁻¹' A) μ := by
  have hinj : Injective T := (LinearMap.equivOfDetNeZero (T : V →ₗ[ℝ] V) hT.ne').injective
  have hsurj : Surjective T := (LinearMap.equivOfDetNeZero (T : V →ₗ[ℝ] V) hT.ne').surjective
  rw [← image_preimage_eq A hsurj, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ
    (T.continuous.measurable hA) (fun v _ => T.hasFDerivWithinAt) hinj.injOn] at hint
  refine (integrableOn_congr_fun (fun v _ => ?_) (T.continuous.measurable hA)).1 hint
  obtain ⟨ζ, hζ⟩ := hΩ (T v)
  rw [hζ, hζ, abs_of_pos hT]
  exact (Manifold.alternatingMap_apply_comp_basis e ζ (T : V →ₗ[ℝ] V)).symm

/-- **A form on the frame of the coordinates with a scale.** -/
theorem apply_polarScaleFrame (hs : s ≠ 0)
    (hdet : (configurationBasis n k m).det (polarFrame L h ⇑(configurationBasis n kU mU)) = s)
    (z : PolarModel n kB mB kU mU)
    (Ω : ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℝ) :
    Ω (fun i => L (polarScaleDeriv z (polarBasis n kB mB kU mU (Fin.cast h i)))) =
      s * z.1 ^ (kU * (n + 1) + mU * n) * Ω (configurationBasis n k m) := by
  let e := LinearEquiv.ofBijective L.toLinearMap (bijective_of_det_polarFrame hs hdet)
  have hframe : (fun i => L (polarScaleDeriv z (polarBasis n kB mB kU mU (Fin.cast h i)))) =
      ⇑((e : PolarModel n kB mB kU mU →ₗ[ℝ] ConfigurationVector n k m) ∘ₗ
        (polarScaleDeriv z).toLinearMap ∘ₗ
          (e.symm : ConfigurationVector n k m →ₗ[ℝ] PolarModel n kB mB kU mU)) ∘
        polarFrame L h ⇑(configurationBasis n kU mU) := funext fun i => by
    have he : ∀ z, e z = L z := fun _ => rfl
    simp only [polarFrame, Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      coe_polarBasis]
    rw [← he, ← he, e.symm_apply_apply]
    rfl
  have hd := det_polarScaleDeriv z
  rw [ContinuousLinearMap.det] at hd
  rw [Ω.eq_smul_basis_det (configurationBasis n k m)]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Basis.det_self, mul_one]
  rw [hframe, Basis.det_comp, LinearMap.det_conj, hd, hdet]
  ring

/-- **Integrability in coordinates with a scale.** -/
theorem integrableOn_image_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : |s| = 1)
    (hdet : (configurationBasis n k m).det (polarFrame L h ⇑(configurationBasis n kU mU)) = s)
    {S : Set (PolarModel n kB mB kU mU)} (hS : MeasurableSet S) (hS0 : ∀ z ∈ S, z.1 ≠ 0)
    (f : ConfigurationVector n k m → E) :
    IntegrableOn f ((fun z => L (polarScale z)) '' S) ↔
      IntegrableOn (fun z => |z.1| ^ (kU * (n + 1) + mU * n) • f (L (polarScale z))) S := by
  have hb := bijective_of_det_polarFrame (s := s) (fun h0 => by simp [h0] at hs) hdet
  let e : PolarModel n kB mB kU mU ≃L[ℝ] ConfigurationVector n k m :=
    (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have hinj : InjOn polarScale S := fun z hz z' _ hzz => by
    have h1 : z.1 = z'.1 := (congrArg Prod.fst hzz :)
    have h2 : z.2.1 = z'.2.1 := (congrArg (fun z : PolarModel n kB mB kU mU => z.2.1) hzz :)
    have h3 : z.1 • z.2.2 = z'.1 • z'.2.2 :=
      (congrArg (fun z : PolarModel n kB mB kU mU => z.2.2) hzz :)
    rw [← h1] at h3
    exact Prod.ext h1 (Prod.ext h2 (smul_right_injective _ (hS0 z hz) h3))
  have hmeas : Measure.IsAddHaarMeasure (volume : Measure (PolarModel n kB mB kU mU)) := by
    rw [← addHaar_polarBasis]
    infer_instance
  rw [show (fun z => L (polarScale z)) '' S = L '' (polarScale '' S) from (image_image _ _ _).symm,
    (measurePreserving_polar hs hdet).integrableOn_image e.toHomeomorph.measurableEmbedding,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS
      (fun z _ => (hasFDerivAt_polarScale z).hasFDerivWithinAt) hinj]
  simp only [det_polarScaleDeriv, abs_pow, Function.comp_apply]

/-- **The limit of integrals concentrating on a face.** -/
theorem tendsto_integral_polar (hs : |s| = 1)
    (hdet : (configurationBasis n k m).det (polarFrame L h ⇑(configurationBasis n kU mU)) = s)
    {H : ℝ → ConfigurationVector n k m → ℝ} {D : ConfigurationVector n k m → ℝ}
    (hD : Integrable D) (hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (H ε))
    (hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v, |H ε v| ≤ D v)
    {G q : ConfigurationVector n kB mB × ConfigurationVector n kU mU → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hq : ∀ x, G x ≠ 0 → 0 < q x)
    (hout : ∀ v, v ∉ (fun z => L (polarScale z)) '' {z | 0 < z.1} →
      Tendsto (fun ε => H ε v) (𝓝[>] 0) (𝓝 0))
    (hin : ∀ z : PolarModel n kB mB kU mU, 0 < z.1 →
      Tendsto (fun ε => z.1 ^ (kU * (n + 1) + mU * n) * H ε (L (polarScale z))) (𝓝[>] 0)
        (𝓝 (c * (cutoffSlope (z.1 ^ 2 * q z.2) * (2 * z.1 * q z.2) * G z.2)))) :
    Integrable G ∧ Tendsto (fun ε => ∫ v, H ε v) (𝓝[>] 0) (𝓝 (c * ∫ x, G x)) := by
  set S : Set (PolarModel n kB mB kU mU) := {z | 0 < z.1}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_fst
  have hlim : ∀ v, ∃ l, Tendsto (fun ε => H ε v) (𝓝[>] 0) (𝓝 l) := fun v => by
    by_cases hv : v ∈ (fun z => L (polarScale z)) '' S
    · obtain ⟨z, hz, rfl⟩ := hv
      refine ⟨_, ((hin z hz).const_mul (z.1 ^ (kU * (n + 1) + mU * n))⁻¹).congr fun ε => ?_⟩
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hz)), one_mul]
    · exact ⟨0, hout v hv⟩
  choose H₀ hH₀ using hlim
  have hH₀m : AEStronglyMeasurable H₀ := by
    obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually hmeas)
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun i => hN (i + N) (Nat.le_add_left N i))
      (Eventually.of_forall fun v => ((hH₀ v).comp ht).comp (tendsto_add_atTop_nat N))
  have hint : Integrable H₀ := hD.mono' hH₀m (Eventually.of_forall fun v =>
    le_of_tendsto (hH₀ v).norm (hle.mono fun ε h => (Real.norm_eq_abs _).trans_le (h v)))
  have hdom : Tendsto (fun ε => ∫ v, H ε v) (𝓝[>] 0) (𝓝 (∫ v, H₀ v)) :=
    tendsto_integral_filter_of_dominated_convergence D hmeas
      (hle.mono fun ε h => Eventually.of_forall fun v => (Real.norm_eq_abs _).trans_le (h v)) hD
      (Eventually.of_forall hH₀)
  set F : PolarModel n kB mB kU mU → ℝ := fun z =>
    c * (cutoffSlope (z.1 ^ 2 * q z.2) * (2 * z.1 * q z.2) * G z.2)
  have hF : EqOn (fun z => |z.1| ^ (kU * (n + 1) + mU * n) • H₀ (L (polarScale z))) F S :=
    fun z (hz : 0 < z.1) => by
      show |z.1| ^ _ • H₀ (L (polarScale z)) = F z
      rw [smul_eq_mul, abs_of_pos hz]
      exact tendsto_nhds_unique ((hH₀ _).const_mul _) (hin z hz)
  have hS0 : ∀ z ∈ S, z.1 ≠ 0 := fun z hz => ne_of_gt hz
  have h1 : IntegrableOn F S :=
    (integrableOn_congr_fun hF hSm).1
      ((integrableOn_image_polar hs hdet hSm hS0 H₀).1 hint.integrableOn)
  have h2 : ∫ v, H₀ v = ∫ z in S, F z := by
    rw [← setIntegral_congr_fun hSm hF, ← setIntegral_image_polar hs hdet hSm hS0 H₀]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    exact tendsto_nhds_unique (hH₀ v) (hout v hv)
  have hprod : (volume : Measure (PolarModel n kB mB kU mU)).restrict S =
      (volume.restrict (Ioi (0 : ℝ))).prod volume := by
    rw [show S = Ioi (0 : ℝ) ×ˢ univ by ext z; simp [S],
      show (volume : Measure (PolarModel n kB mB kU mU)) = volume.prod volume from rfl,
      ← Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, hprod] at h1
  have hrad : (fun x => ∫ r in Ioi (0 : ℝ), F (r, x)) = fun x => c * G x := funext fun x => by
    simp only [F, integral_const_mul, integral_mul_const]
    by_cases hx : G x = 0
    · simp [hx]
    · rw [(integral_cutoffSlope_radial (hq x hx)).2, one_mul]
  have h3 : Integrable fun x => c * G x := hrad ▸ h1.integral_prod_right
  refine ⟨?_, ?_⟩
  · have h4 := h3.const_mul c⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ hc] using h4
  · rw [hprod, integral_prod_symm F h1, hrad, integral_const_mul] at h2
    rwa [← h2]

end BVBFV
