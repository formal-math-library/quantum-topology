/-
Tests for the Weil–Petersson form.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.CoMetric
import Canon.Lemmas.FurtherNotions.WeilPetersson.EtaEight
import Canon.Lemmas.FurtherNotions.WeilPetersson.Family
import Canon.Lemmas.FurtherNotions.WeilPetersson.InvariantField
import Canon.Lemmas.FurtherNotions.WeilPetersson.LambdaForm
import Canon.Lemmas.FurtherNotions.WeilPetersson.LevelForms
import Canon.Lemmas.FurtherNotions.WeilPetersson.Potential
import Canon.Lemmas.FurtherNotions.WeilPetersson.TorusForm
import Canon.Lemmas.FurtherNotions.WeilPetersson.Transport
import Canon.Lemmas.FurtherNotions.WeilPetersson.Unique
import Canon.Lemmas.Teichmuller.Penner.IdealArea
import Canon.NumberTheory.ModularForms.PoincareSeries
import Canon.FurtherNotions.WeilPetersson
import Canon.Teichmuller.LambdaLength
import Canon.Teichmuller.Uniformization.Sanity
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Tests for the Weil–Petersson form

Quadratic differentials: on the punctured disc, the quotient of the hyperbolic plane by
`z ↦ z + 1`, the function `q = exp (2 π i z)` is a quadratic differential, with a simple pole at the
puncture; the constant `1`, with a pole of order two, is none.  On the modular curve of level three,
a sphere with four punctures and a metric of finite area, the quadratic differentials are the
multiples of the eighth power of Dedekind's eta function.  The sphere with three punctures has none
but zero.

The co-metric is the integral `∫ φ ψ̄ y² dx dy` over every measurable set with one point over
each point of the surface, does not depend on the covering of the metric, and is an inner product on
a punctured surface with a metric of finite area.  On the punctured disc the square of the norm of
`q` is `1 / (32 π³)`.

Deformations: if homeomorphisms `f t` of the hyperbolic plane carry one covering to the coverings of
a family of metrics, then their velocity `W` is a deformation with the velocity of the family.
Infinitesimal isometries change no metric.  Fields with a pole at `∞`, with an unbounded Beltrami
differential, or that differ from a translate by more than an infinitesimal isometry are no
deformations.  A field with the harmonic Beltrami differential `(i / 2) y² ψ̄` has the dual `ψ`.
On a surface with punctures a tangent vector has exactly one dual.  On the once-punctured torus the
coordinate vectors have duals that are not zero.
-/

namespace FurtherNotions.WeilPetersson.Sanity

open UpperHalfPlane MeasureTheory Teichmuller
open scoped MatrixGroups ModularForm ComplexConjugate Manifold

section CoMetric

variable {S : Type*} {p : ℍ → S}

/-- The co-metric is Hermitian. -/
theorem conj_coMetric (φ ψ : QuadraticDifferential p) :
    conj (coMetric p φ ψ) = coMetric p ψ φ := by
  rw [coMetric_eq, coMetric_eq, ← integral_conj]
  exact integral_congr_ae (.of_forall fun z => (petersson_symm 4 ψ φ z).symm)

/-- It is linear in the first quadratic differential. -/
theorem coMetric_smul (c : ℂ) (φ ψ : QuadraticDifferential p) :
    coMetric p (c • φ) ψ = c * coMetric p φ ψ := by
  rw [coMetric, coMetric, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp [mul_assoc]

variable [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)}

/-- **The integral over the surface**: the set `sheet p` is measurable and has one point over each
point of the surface. -/
theorem measurableSet_sheet_and_bijOn (hu : IsUniformization Δ p) :
    MeasurableSet (sheet p) ∧ Set.BijOn p (sheet p) Set.univ :=
  sheet_spec hu

/-- The co-metric is the Petersson inner product over any measurable set with one point over each
point of the surface. -/
theorem coMetric_eq_peterssonInner (hu : IsUniformization Δ p) {D : Set ℍ} (hD : MeasurableSet D)
    (hb : Set.BijOn p D Set.univ) (φ ψ : QuadraticDifferential p) :
    coMetric p φ ψ = peterssonInner 4 D φ ψ :=
  (coMetric_eq φ ψ).trans <| setIntegral_eq (isUniformization_deckGroup hu) (sheet_spec hu).1
    (sheet_spec hu).2 hD hb fun _ hγ => petersson_smul φ ψ hγ

/-- It is the integral `∫ φ ψ̄ y² dx dy`. -/
theorem coMetric_eq_integral (hu : IsUniformization Δ p) {D : Set ℍ} (hD : MeasurableSet D)
    (hb : Set.BijOn p D Set.univ) (φ ψ : QuadraticDifferential p) :
    coMetric p φ ψ = ∫ w in ((↑) '' D : Set ℂ),
      φ (ofComplex w) * conj (ψ (ofComplex w)) * w.im ^ 2 := by
  have hm : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (.range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
  have h := hm.setIntegral_image_emb measurableEmbedding_coe
    (fun w => φ (ofComplex w) * conj (ψ (ofComplex w)) * w.im ^ 2) D
  rw [Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at h
  rw [coMetric_eq_peterssonInner hu hD hb, h, peterssonInner, volume_def,
    setIntegral_withDensity_eq_setIntegral_smul _ _ hD]
  · refine setIntegral_congr_fun hD fun z _ => ?_
    have hz : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_ne_zero
    simp [petersson, NNReal.smul_def]
    field_simp
  · have : Measurable fun z : ℍ => NNReal.mk z.im z.im_pos.le :=
      (continuous_im.subtype_mk _).measurable
    fun_prop

/-- The co-metric does not depend on the covering of the metric: it is the same for `p ∘ g`, where
the coefficients of the quadratic differentials are taken in the new coordinate. -/
theorem coMetric_comp_smul (hu : IsUniformization Δ p) (g : SL(2, ℝ))
    {φ ψ : QuadraticDifferential p} {φ' ψ' : QuadraticDifferential fun z => p (g • z)}
    (hφ : φ' = ⇑φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) (hψ : ψ' = ⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) :
    coMetric (fun z => p (g • z)) φ' ψ' = coMetric p φ ψ := by
  obtain ⟨hD, hDb⟩ : MeasurableSet (sheet fun z => p (g • z)) ∧
      Set.BijOn (fun z => p (g • z)) (sheet fun z => p (g • z)) Set.univ :=
    Classical.epsilon_spec (exists_measurableSet_bijOn
      (hu.2.2.1.comp (Homeomorph.smul g).isLocalHomeomorph)
      (hu.2.1.surjective.comp (MulAction.surjective g)))
  have hm : MeasurableEmbedding (g • · : ℍ → ℍ) := measurableEmbedding_const_smul g
  rw [coMetric_eq, coMetric_eq_peterssonInner hu (hm.measurableSet_image.2 hD)
    ⟨fun _ _ => Set.mem_univ _, hDb.injOn.image_of_comp, by
      rw [Set.SurjOn, Set.image_image]; exact hDb.surjOn⟩,
    peterssonInner, (measurePreserving_smul g volume).setIntegral_image_emb hm]
  refine setIntegral_congr_fun hD fun z _ => ?_
  simp only [hφ, hψ]
  rw [petersson_slash]
  simp [σ]
  rfl

/-- On a punctured surface with a metric of finite area the co-metric is an inner product. -/
theorem exists_innerProductSpaceCore {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar}
    {g n : ℕ} (hp : IsFiniteAreaUniformization p) (hι : Surface.IsPuncturedSurface ι g n) :
    ∃ c : InnerProductSpace.Core ℂ (QuadraticDifferential p),
      ∀ φ ψ, c.inner φ ψ = coMetric p ψ φ := by
  have hpos {φ : QuadraticDifferential p} (hφ : φ ≠ 0) : 0 < (coMetric p φ φ).re :=
    (exists_bound hp hι φ).elim fun _ hC => coMetric_self_pos hp hC hφ
  have hint (φ ψ : QuadraticDifferential p) : IntegrableOn (petersson 4 ψ φ) (sheet p) :=
    (exists_bound hp hι φ).elim fun _ hA =>
      (exists_bound hp hι ψ).elim fun _ hB => integrableOn_petersson hp hA hB
  refine ⟨{ inner := fun φ ψ => coMetric p ψ φ
            conj_inner_symm := fun φ ψ => conj_coMetric φ ψ
            re_inner_nonneg := fun φ => ?_
            add_left := fun φ₁ φ₂ ψ => ?_
            smul_left := fun φ ψ r => ?_
            definite := fun φ h => ?_ }, fun _ _ => rfl⟩
  · by_cases hφ : φ = 0
    · simp [hφ, coMetric]
    · exact (hpos hφ).le
  · rw [coMetric_eq, coMetric_eq, coMetric_eq, ← integral_add (hint _ _) (hint _ _)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [petersson]
    ring
  · rw [← conj_coMetric, coMetric_smul, map_mul, conj_coMetric]
  · by_contra hφ
    exact (hpos hφ).ne' (by rw [h]; rfl)

end CoMetric

section PuncturedDisc

/-- The covering of the punctured disc, the quotient of the hyperbolic plane by `z ↦ z + 1`. -/
noncomputable abbrev discProj : ℍ → Quotient (MulAction.orbitRel (Subgroup.zpowers (trans 1)) ℍ) :=
  Quotient.mk _

/-- The deck transformations are the translations by integers. -/
theorem mem_deckGroup_discProj {γ : SL(2, ℝ)} (hγ : γ ∈ deckGroup discProj) :
    ∃ n : ℤ, γ = trans n ∨ γ = -trans n := by
  rcases UniformizationSanity.mem_or_neg_mem _ _ UniformizationSanity.isUniformization_cusp γ hγ
    with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact ⟨n, .inl (by simpa [trans_zpow] using hn.symm)⟩
  · exact ⟨n, .inr (by simpa [trans_zpow, neg_eq_iff_eq_neg, eq_comm] using hn.symm)⟩

/-- A holomorphic function of period `1` that vanishes at the puncture is a quadratic differential
on the punctured disc. -/
theorem exists_quadraticDifferential_discProj {f : ℍ → ℂ} (hf : MDiff f)
    (h1 : ∀ (n : ℤ) (z : ℍ), f (trans n • z) = f z) (h0 : IsZeroAtImInfty f) :
    ∃ φ : QuadraticDifferential discProj, ⇑φ = f := by
  refine ⟨⟨⟨f, ?_⟩, hf, ?_⟩, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    ext z
    refine (slash_coe_apply γ f 4 z).trans ?_
    obtain ⟨n, rfl | rfl⟩ := mem_deckGroup_discProj hγ
    · rw [h1]
      simp [denom, trans_apply]
    · rw [neg_smul_eq, h1]
      norm_num [denom, trans_apply]
  · rintro c ⟨_, ⟨γ, hγ, rfl⟩, hp, hc⟩
    obtain ⟨n, hn⟩ := mem_deckGroup_discProj hγ
    have h10 : γ 1 0 = 0 := by
      rcases hn with rfl | rfl <;> simp [trans_apply]
    rw [hp.smul_eq_self_iff.1 hc, Matrix.GeneralLinearGroup.parabolicFixedPoint]
    simpa [h10] using OnePoint.isZeroAt_infty_iff.2 h0

/-- The integral of a function of the height over the strip of width one. -/
theorem integral_strip (f : ℝ → ℝ) :
    ∫ w in Set.Ico 0 1 ×ℂ Set.Ioi 0, f w.im = ∫ y in Set.Ioi 0, f y := by
  refine (Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun w => f w.2) (Set.Ico 0 1 ×ˢ Set.Ioi 0)).trans ?_
  rw [Measure.volume_eq_prod]
  simpa using setIntegral_prod_mul (μ := volume) (ν := volume) (fun _ : ℝ => 1) f (Set.Ico 0 1)
    (Set.Ioi 0)

/-- The integral of `exp (- 4 π y) y²`. -/
theorem integral_exp_mul_sq : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y)) ^ 2 * y ^ 2 =
    1 / (32 * Real.pi ^ 3) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := 4 * Real.pi) (by norm_num)
    (by positivity)
  have h3 : Real.Gamma 3 = 2 := by simp
  have h4 : (1 / (4 * Real.pi)) ^ (3 : ℝ) * 2 = 1 / (32 * Real.pi ^ 3) := by
    norm_cast
    field_simp
    norm_num
  rw [h3, h4] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  have hy : y ^ ((3 : ℝ) - 1) = y ^ 2 := by
    norm_num
  rw [hy, ← Real.exp_nat_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- The strip of width one has one point over each point of the punctured disc. -/
theorem bijOn_discProj : Set.BijOn discProj {z | z.re ∈ Set.Ico 0 1} Set.univ := by
  have h (z : ℍ) (n : ℤ) : discProj (trans n • z) = discProj z :=
    UniformizationSanity.apply_smul _ _ UniformizationSanity.isUniformization_cusp _
      ⟨n, by simp [trans_zpow]⟩ z
  have hre (z : ℍ) (n : ℤ) : (trans n • z).re = z.re + n := by
    simpa using congr_arg Complex.re (trans_smul_coe n z)
  refine ⟨fun _ _ => Set.mem_univ _, fun z hz w hw hzw => ?_, fun s _ => ?_⟩
  · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (UniformizationSanity.isUniformization_cusp.2.2.2 z w).1 hzw
    simp only [trans_zpow, mul_one] at hn
    subst hn
    rw [Set.mem_ofPred_eq, hre] at hw
    have h1 : (n : ℝ) < 1 := by linarith [hw.2, hz.1]
    have h2 : (-1 : ℝ) < n := by linarith [hw.1, hz.2]
    have h0 : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    simp [h0, trans_zero]
  · obtain ⟨z, rfl⟩ := Quotient.exists_rep s
    refine ⟨trans (-⌊z.re⌋ : ℤ) • z, ?_, h z _⟩
    rw [Set.mem_ofPred_eq, hre]
    push_cast
    exact ⟨by linarith [Int.floor_le z.re], by linarith [Int.lt_floor_add_one z.re]⟩

/-- On the punctured disc with the coordinate `q = exp (2 π i z)` the function `q` is a quadratic
differential. The square of its norm is `1 / (32 π³)`. -/
theorem exists_coMetric_discProj : ∃ φ : QuadraticDifferential discProj,
    (∀ z : ℍ, φ z = Complex.exp (2 * Real.pi * Complex.I * z)) ∧
      coMetric discProj φ φ = 1 / (32 * Real.pi ^ 3) := by
  have hq (z : ℍ) : Function.Periodic.qParam 1 z = Complex.exp (2 * Real.pi * Complex.I * z) := by
    simp [Function.Periodic.qParam]
  obtain ⟨φ, hφ⟩ := exists_quadraticDifferential_discProj
    (f := fun z : ℍ => Function.Periodic.qParam 1 z)
    (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe)
    (fun n z => by
      rw [hq, hq, trans_smul_coe, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by push_cast; ring⟩)
    (qParam_tendsto_atImInfty one_pos)
  refine ⟨φ, fun z => (congr_fun hφ z).trans (hq z), ?_⟩
  have hD : ((↑) '' (re ⁻¹' Set.Ico 0 1) : Set ℂ) = Set.Ico 0 1 ×ℂ Set.Ioi 0 := by
    ext w
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨hz, z.im_pos⟩, fun hw => ⟨⟨w, hw.2⟩, hw.1, rfl⟩⟩
  rw [coMetric_eq_integral UniformizationSanity.isUniformization_cusp
    (measurableSet_Ico.preimage continuous_re.measurable) bijOn_discProj, hD]
  refine (setIntegral_congr_fun (g := fun w => ((Real.exp (-(2 * Real.pi * w.im)) ^ 2 * w.im ^ 2 :
    ℝ) : ℂ)) ((measurableSet_Ico.preimage Complex.measurable_re).inter
      (measurableSet_Ioi.preimage Complex.measurable_im)) fun w hw => ?_).trans ?_
  · have h := Function.Periodic.norm_qParam 1 w
    rw [div_one, neg_mul, neg_mul] at h
    simp [hφ, ofComplex_apply_of_im_pos hw.2, Complex.mul_conj', h]
  · have h := (integral_strip fun y => Real.exp (-(2 * Real.pi * y)) ^ 2 * y ^ 2).trans
      integral_exp_mul_sq
    exact integral_complex_ofReal.trans ((congr_arg _ h).trans (by simp))

/-- The constant `1` is no quadratic differential on the punctured disc: at the puncture it has a
pole of order two. -/
theorem not_exists_quadraticDifferential_one :
    ¬ ∃ φ : QuadraticDifferential discProj, ∀ z, φ z = 1 := by
  rintro ⟨φ, hφ⟩
  have hc : IsCusp OnePoint.infty ((deckGroup discProj).map Matrix.SpecialLinearGroup.toGL) :=
    ⟨_, ⟨trans 1, fun z => UniformizationSanity.apply_smul _ _
      UniformizationSanity.isUniformization_cusp _ (Subgroup.mem_zpowers _) z, rfl⟩,
      isParabolic_trans_one⟩
  have h := OnePoint.isZeroAt_infty_iff.1 (φ.zero_at_cusps' hc)
  have h1 : IsZeroAtImInfty fun _ : ℍ => (1 : ℂ) := (funext hφ : ⇑φ = fun _ => 1) ▸ h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end PuncturedDisc

section LevelThree

/-- The congruence group of level three, as a group of real matrices. -/
noncomputable abbrev gammaThree : Subgroup SL(2, ℝ) :=
  (CongruenceSubgroup.Gamma 3).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))

/-- The congruence group of level three acts freely: the trace of its elements is `2` modulo `9`. -/
theorem gammaThree_free {g : SL(2, ℝ)} (hg : g ∈ gammaThree) (z : ℍ) (hz : g • z = z) :
    g = 1 ∨ g = -1 := by
  obtain ⟨γ, hγ, rfl⟩ := hg
  rcases sl2_trace_sq_lt_of_fix _ z hz with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  exfalso
  have ht : (γ 0 0 + γ 1 1) ^ 2 < 4 := by
    have h' : (((γ 0 0 + γ 1 1 : ℤ) : ℝ)) ^ 2 < 4 := by simpa using h
    exact_mod_cast h'
  obtain ⟨h00, h01, h10, h11⟩ := CongruenceSubgroup.Gamma_mem.1 hγ
  obtain ⟨k, hk⟩ : (3 : ℤ) ∣ γ 0 0 - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by simp [h00])
  obtain ⟨l, hl⟩ : (3 : ℤ) ∣ γ 1 1 - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by simp [h11])
  obtain ⟨b, hb⟩ : (3 : ℤ) ∣ γ 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h01
  obtain ⟨c, hc⟩ : (3 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h10
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hb, hc, show γ 0 0 = 3 * k + 1 by lia,
    show γ 1 1 = 3 * l + 1 by lia] at hdet
  have hm : k + l = -3 * (k * l - b * c) := by linarith
  have h1 : -2 < γ 0 0 + γ 1 1 := by nlinarith
  have h2 : γ 0 0 + γ 1 1 < 2 := by nlinarith
  generalize k * l - b * c = m at hm
  omega

/-- The projection to the modular curve of level three, a sphere with four punctures. -/
noncomputable abbrev levelThreeProj : ℍ → Quotient (MulAction.orbitRel gammaThree ℍ) :=
  Quotient.mk _

/-- The projection is a covering. -/
theorem isUniformization_levelThreeProj : IsUniformization gammaThree levelThreeProj := by
  have hd : DiscreteTopology gammaThree :=
    (Matrix.SpecialLinearGroup.discreteSpecialLinearGroupIntRangeSL (n := Fin 2)).of_subset
      (Subgroup.map_le_range _ _)
  exact UniformizationSanity.isUniformization_quotient_of_free _ fun g hg => gammaThree_free hg

/-- Every point of the hyperbolic plane is carried into a half-strip by the modular group. -/
theorem exists_smul_mem_halfStrip (z : ℍ) :
    ∃ g : SL(2, ℤ), (g • z).re ∈ Set.Icc (-1) 0 ∧ 1 / 2 ≤ (g • z).im := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have him : 1 / 2 ≤ (g • z).im := by
    have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
    have := (g • z).im_pos
    nlinarith
  have hre := abs_le.1 hg.2
  rcases le_total (g • z).re 0 with h | h
  · exact ⟨g, ⟨by linarith [hre.1], h⟩, him⟩
  · refine ⟨ModularGroup.T⁻¹ * g, ?_⟩
    rw [mul_smul, ModularGroup.re_T_inv_smul, ModularGroup.im_T_inv_smul]
    exact ⟨⟨by linarith, by linarith [hre.2]⟩, him⟩

/-- The modular curve of level three has finite area. -/
theorem isFiniteAreaUniformization_levelThreeProj : IsFiniteAreaUniformization levelThreeProj := by
  refine ⟨⟨_, isUniformization_levelThreeProj⟩,
    ⋃ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma 3,
      (fun z : ℍ => (q.out⁻¹ : SL(2, ℤ)) • z) '' {z : ℍ | z.re ∈ Set.Icc (-1) 0 ∧ 1 / 2 ≤ z.im},
    Set.eq_univ_of_forall fun s => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := Quotient.exists_rep s
    obtain ⟨g, hg⟩ := exists_smul_mem_halfStrip z
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma 3) g
    refine ⟨(h : SL(2, ℤ))⁻¹ • z, Set.mem_iUnion.2 ⟨g, g • z, hg, ?_⟩, ?_⟩
    · simp only [hh, mul_inv_rev, mul_smul, inv_smul_smul]
    · exact UniformizationSanity.apply_smul _ _ isUniformization_levelThreeProj _
        (Subgroup.mem_map_of_mem _ (inv_mem h.2)) z
  · change volume _ < ⊤
    rw [← Set.biUnion_univ]
    exact measure_biUnion_lt_top Set.finite_univ fun q _ =>
      (measure_smul (μ := (volume : Measure ℍ)) ((q.out⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) _).trans_lt
        volume_halfStrip_lt_top

/-- The deck transformations are matrices with integer entries that preserve `η⁸`. -/
theorem exists_of_mem_deckGroup_levelThreeProj {g : SL(2, ℝ)} (hg : g ∈ deckGroup levelThreeProj) :
    ∃ γ : SL(2, ℤ), etaEight ∣[(4 : ℤ)] γ = etaEight ∧
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ = g := by
  rcases UniformizationSanity.mem_or_neg_mem _ _ isUniformization_levelThreeProj g hg
    with ⟨γ, hγ, h⟩ | ⟨γ, hγ, h⟩
  · exact ⟨γ, etaEight_slash_gamma hγ, h⟩
  · refine ⟨-γ, ?_, ?_⟩
    · have h1 : cubicExponent (-γ) = cubicExponent γ := by
        simp [cubicExponent]
        ring
      rw [etaEight_slash, h1, ← etaEight_slash, etaEight_slash_gamma hγ]
    · rw [← neg_neg g, ← h]
      ext i j
      simp

/-- **A quadratic differential on a surface of finite area**: the eighth power of Dedekind's eta
function. Its norm is positive. -/
theorem exists_quadraticDifferential_levelThreeProj :
    ∃ φ : QuadraticDifferential levelThreeProj, (∀ z : ℍ, φ z = ModularForm.eta z ^ 8) ∧
      0 < (coMetric levelThreeProj φ φ).re := by
  obtain ⟨C, hC⟩ := exists_etaEight_bound
  suffices ∃ φ : QuadraticDifferential levelThreeProj, ⇑φ = etaEight by
    obtain ⟨φ, hφ⟩ := this
    refine ⟨φ, fun z => congr_fun hφ z, coMetric_self_pos isFiniteAreaUniformization_levelThreeProj
      (hφ ▸ hC) fun h0 => ?_⟩
    have h := congr_fun hφ I
    rw [h0] at h
    exact etaEight_ne_zero I h.symm
  refine ⟨⟨⟨etaEight, ?_⟩, mdifferentiable_etaEight, fun {c} hc => ?_⟩, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := exists_of_mem_deckGroup_levelThreeProj hg
    exact hγ
  · have hc' : IsCusp c 𝒮ℒ := hc.mono (by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨γ, hγ, rfl⟩ := exists_of_mem_deckGroup_levelThreeProj hg
      exact ⟨γ, rfl⟩)
    refine (OnePoint.isZeroAt_iff_forall_SL2Z hc').2 fun γ _ => ?_
    rw [etaEight_slash]
    simpa using! isZeroAtImInfty_etaEight.const_smul (ZMod.stdAddChar (cubicExponent γ))

/-- **The sphere with four punctures** has one quadratic differential, up to a factor. -/
theorem exists_eq_mul_eta_pow (φ : QuadraticDifferential levelThreeProj) :
    ∃ c : ℂ, ∀ z : ℍ, φ z = c * ModularForm.eta z ^ 8 :=
  exists_eq_mul_etaEight le_rfl (fun _ hγ => UniformizationSanity.apply_smul _ _
    isUniformization_levelThreeProj _ (Subgroup.mem_map_of_mem _ hγ)) φ

/-- **The sphere with three punctures**, the modular curve of level two, is rigid: it has no
quadratic differential but zero. -/
theorem eq_zero_of_levelTwo {S : Type*} [TopologicalSpace S] {p : ℍ → S}
    (hp : IsUniformization ((CongruenceSubgroup.Gamma 2).map
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) p) (φ : QuadraticDifferential p) :
    φ = 0 :=
  eq_zero_of_gamma_two (fun _ hγ => UniformizationSanity.apply_smul _ _ hp _
    (Subgroup.mem_map_of_mem _ hγ)) φ

end LevelThree

section QuadraticDifferential

open Filter Topology OnePoint Matrix

variable {S : Type*}

/-- The weight action of a matrix of determinant one. -/
theorem slash_eq (k : ℤ) (f : ℍ → ℂ) (g : SL(2, ℝ)) (z : ℍ) :
    (f ∣[k] (g : GL (Fin 2) ℝ)) z = f (g • z) * ((g 1 0 : ℂ) * z + g 1 1) ^ (-k) :=
  slash_coe_apply g f k z

/-- The coefficient of a vector field in another coordinate. -/
theorem slash_neg_two (W : ℍ → ℂ) (g : SL(2, ℝ)) (z : ℍ) :
    (W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) z = W (g • z) * ((g 1 0 : ℂ) * z + g 1 1) ^ 2 :=
  slash_neg_two_apply W g z

/-- A quadratic differential in the coordinate of a deck transformation. -/
theorem quadraticDifferential_smul {p : ℍ → S} (φ : QuadraticDifferential p) {γ : SL(2, ℝ)}
    (hγ : ∀ z, p (γ • z) = p z) (z : ℍ) :
    φ (γ • z) = ((γ 1 0 : ℂ) * z + γ 1 1) ^ 4 * φ z := by
  have h := congrFun (SlashInvariantFormClass.slash_action_eq φ _
    (Subgroup.mem_map_of_mem Matrix.SpecialLinearGroup.toGL (show γ ∈ deckGroup p from hγ))) z
  have hd : ((γ 1 0 : ℂ) * z + γ 1 1) ≠ 0 := denom_ne_zero (γ : GL (Fin 2) ℝ) z
  rw [slash_eq] at h
  rw [← h]
  field_simp

/-- **Quadratic differentials**: a function on `ℍ` is the coefficient of a quadratic differential
when it is holomorphic, changes under deck transformations as a differential `φ(z) dz²` does, and
has at most a simple pole in the coordinate `q` at each puncture: there `φ dz²` is a multiple of
`q F(q) dz²`, that is of `F(q) dq² / q`. -/
theorem exists_quadraticDifferential_iff (p : ℍ → S) (φ : ℍ → ℂ) :
    (∃ ψ : QuadraticDifferential p, ⇑ψ = φ) ↔
      DifferentiableOn ℂ (φ ∘ ofComplex) {z | 0 < z.im} ∧
      (∀ γ : SL(2, ℝ), (∀ z, p (γ • z) = p z) → ∀ z,
        φ (γ • z) = ((γ 1 0 : ℂ) * z + γ 1 1) ^ 4 * φ z) ∧
      ∀ (g : SL(2, ℝ)) (h : ℝ), 0 < h → (∀ z, p (g • (h +ᵥ z)) = p (g • z)) →
        ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) ∧ ∀ z : ℍ,
          φ (g • z) / ((g 1 0 : ℂ) * z + g 1 1) ^ 4 =
            Function.Periodic.qParam h z * F (Function.Periodic.qParam h z) := by
  have hT : ∀ (h : ℝ) (z : ℍ), h +ᵥ z = trans h • z := fun h z => by
    ext
    simp [trans_smul_coe, add_comm]
  have hslash : ∀ (g : SL(2, ℝ)) (z : ℍ), (φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) z =
      φ (g • z) / ((g 1 0 : ℂ) * z + g 1 1) ^ 4 := fun g z => by
    rw [slash_eq, _root_.zpow_neg, div_eq_mul_inv]
    rfl
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨UpperHalfPlane.mdifferentiable_iff.1 (CuspFormClass.holo ψ),
      fun γ hγ z => quadraticDifferential_smul ψ hγ z, fun g h hh hp => ?_⟩
    have hγ : g * trans h * g⁻¹ ∈ deckGroup p := fun z => by
      rw [mul_smul, mul_smul, ← hT, hp, smul_inv_smul]
    have hcusp : IsCusp ((g : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ))
        ((deckGroup p).map Matrix.SpecialLinearGroup.toGL) := by
      refine ⟨_, Subgroup.mem_map_of_mem _ hγ, ?_, ?_⟩
      · rw [map_mul, map_mul, map_inv, GeneralLinearGroup.isParabolic_conj_iff]
        exact (GeneralLinearGroup.isParabolic_iff_of_upperTriangular (by simp [trans_apply])).2
          ⟨by simp [trans_apply], by simpa [trans_apply] using hh.ne'⟩
      · rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul,
          OnePoint.smul_infty_eq_self_iff.2 (by simp [trans_apply])]
    have hz : IsZeroAtImInfty (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) :=
      CuspFormClass.zero_at_cusps ψ hcusp _ rfl
    have hper : Function.Periodic ((⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) ∘ ofComplex) h := by
      intro w
      by_cases hw : 0 < w.im
      · have hw' : 0 < (w + h).im := by simpa using hw
        have h1 : (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) ∣[(4 : ℤ)] (trans h : GL (Fin 2) ℝ) =
            ⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ) := by
          rw [← SlashAction.slash_mul, ← map_mul, ← inv_mul_cancel_right (g * trans h) g, map_mul,
            SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq ψ _
              (Subgroup.mem_map_of_mem _ hγ)]
        have h2 := congrFun h1 ⟨w, hw⟩
        rw [slash_eq] at h2
        simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw']
        rw [← h2, trans_apply]
        have h3 : trans h • (⟨w, hw⟩ : ℍ) = ⟨w + h, hw'⟩ := by
          ext
          exact trans_smul_coe h ⟨w, hw⟩
        rw [h3]
        simp
      · have hw' : (w + h).im ≤ 0 := by simpa using hw
        simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw',
          ofComplex_apply_of_im_nonpos (not_lt.1 hw)]
    have hol : MDiff (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) := (CuspFormClass.holo ψ).slash _ _
    have hF := differentiableOn_cuspFunction_ball hh hper hol hz.isBoundedAtImInfty
    refine ⟨dslope (cuspFunction h (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ))) 0,
      (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 one_pos)).2 hF, fun z => ?_⟩
    rw [← hslash, ← eq_cuspFunction z hh.ne' hper]
    have h0 := sub_smul_dslope (cuspFunction h (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ))) 0
      (Function.Periodic.qParam h z)
    rw [hz.cuspFunction_apply_zero hh, sub_zero, sub_zero, smul_eq_mul] at h0
    exact h0.symm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨φ, fun γ hγ => ?_⟩, UpperHalfPlane.mdifferentiable_iff.2 h1, fun {c} hc => ?_⟩, rfl⟩
    · obtain ⟨γ, hγ, rfl⟩ := hγ
      funext z
      have hd : ((γ 1 0 : ℂ) * z + γ 1 1) ≠ 0 := denom_ne_zero (γ : GL (Fin 2) ℝ) z
      rw [hslash, h2 γ hγ, mul_div_cancel_left₀ _ (pow_ne_zero 4 hd)]
    · obtain ⟨γ', ⟨γ, hγ, rfl⟩, hpar, hfix⟩ := hc
      obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℝ), (g : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ) = c := by
        obtain ⟨g, hg⟩ := c.exists_mem_SL2 ℝ
        have hid : Matrix.SpecialLinearGroup.map (RingHom.id ℝ) g = g := by ext; simp
        exact ⟨g, by simpa [Matrix.SpecialLinearGroup.mapGL, hid] using hg⟩
      rw [OnePoint.isZeroAt_iff rfl]
      obtain ⟨h, hh, hp⟩ : ∃ h : ℝ, 0 < h ∧ ∀ z : ℍ, p (g • (h +ᵥ z)) = p (g • z) := by
        set m : SL(2, ℝ) := g⁻¹ * γ * g with hm
        have hm' : (m : GL (Fin 2) ℝ) = (g : GL (Fin 2) ℝ)⁻¹ * γ * g := by simp [hm]
        have h10 : m 1 0 = 0 := by
          have := (OnePoint.smul_infty_eq_self_iff (g := (m : GL (Fin 2) ℝ))).1 (by
            rw [hm', mul_smul, mul_smul, hfix, inv_smul_smul])
          simpa using this
        have hpar' : (m : GL (Fin 2) ℝ).IsParabolic := by
          rw [hm']
          simpa using hpar
        obtain ⟨h1', h2'⟩ :=
          (GeneralLinearGroup.isParabolic_iff_of_upperTriangular (by simpa using h10)).1 hpar'
        have hdet := sl2_det m
        replace h1' : m 0 0 = m 1 1 := by simpa using h1'
        replace h2' : m 0 1 ≠ 0 := by simpa using h2'
        have h00 : m 1 1 ≠ 0 := fun h => by simp [h10, h] at hdet
        have key : ∀ z : ℍ, p (g • ((m 0 1 / m 1 1) +ᵥ z)) = p (g • z) := fun z => by
          have : (m 0 1 / m 1 1) +ᵥ z = m • z := by
            ext
            have h11 : ((m 1 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h00
            rw [sl2_smul_coe, h10, h1', coe_vadd, Complex.ofReal_zero, zero_mul, zero_add, add_div,
              mul_div_cancel_left₀ _ h11, Complex.ofReal_div, add_comm]
          rw [this, ← mul_smul, hm, ← mul_assoc, mul_inv_cancel_left, mul_smul]
          exact hγ _
        rcases lt_or_gt_of_ne (div_ne_zero h2' h00) with h | h
        · refine ⟨-(m 0 1 / m 1 1), by linarith, fun z => ?_⟩
          rw [← key, vadd_vadd, add_neg_cancel, zero_vadd]
        · exact ⟨_, h, key⟩
      obtain ⟨F, hF, hφ⟩ := h3 g h hh hp
      have hc : ContinuousAt F 0 :=
        (hF.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt
      have hlim : Tendsto (fun z : ℍ => Function.Periodic.qParam h z *
          F (Function.Periodic.qParam h z)) atImInfty (𝓝 (0 * F 0)) :=
        (qParam_tendsto_atImInfty hh).mul (hc.tendsto.comp (qParam_tendsto_atImInfty hh))
      rw [zero_mul] at hlim
      exact hlim.congr fun z => (hφ z).symm.trans (hslash g z).symm

/-- **The differential `dz² / z²`**: a surface whose deck transformations preserve the geodesic from
`0` to `∞` has a quadratic differential that is not zero. -/
theorem nontrivial_quadraticDifferential {p : ℍ → S}
    (h : ∀ γ ∈ deckGroup p, γ 0 1 = 0 ∧ γ 1 0 = 0 ∨ γ 0 0 = 0 ∧ γ 1 1 = 0) :
    Nontrivial (QuadraticDifferential p) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : QuadraticDifferential p, ∀ z : ℍ, φ z = (z ^ 2 : ℂ)⁻¹ := by
    refine ⟨⟨⟨fun z => (z ^ 2 : ℂ)⁻¹, ?_⟩, UpperHalfPlane.mdifferentiable_iff.2 ?_, ?_⟩,
      fun _ => rfl⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      funext z
      refine (slash_coe_apply γ (fun z => (z ^ 2 : ℂ)⁻¹) 4 z).trans ?_
      have hD := denom_ne_zero (γ : GL (Fin 2) ℝ) z
      have hdet : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast sl2_det γ
      have h1 : ((γ • z : ℍ) : ℂ) * denom (γ : GL (Fin 2) ℝ) z = γ 0 0 * z + γ 0 1 :=
        coe_smul_mul_denom γ z
      have h2 : (((γ • z : ℍ) : ℂ) * denom (γ : GL (Fin 2) ℝ) z * denom (γ : GL (Fin 2) ℝ) z) ^ 2 =
          z ^ 2 := by
        rw [h1, show denom (γ : GL (Fin 2) ℝ) z = γ 1 0 * z + γ 1 1 from rfl]
        rcases h γ hγ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only [h3, h4] at hdet ⊢ <;>
          push_cast at hdet ⊢
        · linear_combination (z : ℂ) ^ 2 * ((γ 0 0 : ℂ) * γ 1 1 + 1) * hdet
        · linear_combination (z : ℂ) ^ 2 * (1 - (γ 0 1 : ℂ) * γ 1 0) * hdet
      rw [← h2, _root_.zpow_neg, ← mul_inv, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
      ring
    · refine DifferentiableOn.congr (f := fun z : ℂ => (z ^ 2)⁻¹) (fun z hz => ?_) fun z hz => ?_
      · have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
        exact ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hz0)).differentiableWithinAt
      · simp [ofComplex_apply_of_im_pos hz]
    · rintro d ⟨_, ⟨γ, hγ, rfl⟩, ⟨hs, hp⟩, -⟩
      have hdet := sl2_det γ
      replace hp : (γ 0 0 + γ 1 1) ^ 2 - 4 = 0 := by
        simpa [Matrix.discr_fin_two, Matrix.trace_fin_two] using hp
      rcases h γ hγ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only [h3, h4] at hdet hp
      · refine (hs ⟨γ 0 0, ?_⟩).elim
        have h5 : γ 0 0 = γ 1 1 := by nlinarith [sq_nonneg (γ 0 0 - γ 1 1)]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h3, h4, h5]
      · norm_num at hp
  refine ⟨φ, 0, fun h0 => ?_⟩
  have h1 := hφ I
  rw [h0] at h1
  simp at h1

/-- If every translation is a deck transformation, there is only the quadratic differential zero:
the coefficient is constant and vanishes at the cusp. -/
theorem subsingleton_quadraticDifferential {p : ℍ → S}
    (h : ∀ (t : ℝ) (z : ℍ), p (t +ᵥ z) = p z) : Subsingleton (QuadraticDifferential p) := by
  suffices ∀ φ : QuadraticDifferential p, φ = 0 from ⟨fun φ ψ => (this φ).trans (this ψ).symm⟩
  intro φ
  have hT (t : ℝ) (z : ℍ) : trans t • z = t +ᵥ z := by
    ext
    simp [trans_smul_coe, add_comm]
  have hd (t : ℝ) : trans t ∈ deckGroup p := fun z => by rw [hT, h]
  have hφ (t : ℝ) (z : ℍ) : φ (t +ᵥ z) = φ z := by
    simpa [trans_apply, hT] using quadraticDifferential_smul φ (hd t) z
  have h0 : IsZeroAtImInfty φ := by
    refine OnePoint.isZeroAt_infty_iff.1 (CuspFormClass.zero_at_cusps φ
      ⟨_, Subgroup.mem_map_of_mem _ (hd 1), ?_, ?_⟩)
    · exact (GeneralLinearGroup.isParabolic_iff_of_upperTriangular (by simp [trans_apply])).2
        (by simp [trans_apply])
    · exact OnePoint.smul_infty_eq_self_iff.2 (by simp [trans_apply])
  have hF := UpperHalfPlane.mdifferentiable_iff.1 (CuspFormClass.holo φ)
  have hc (z w : ℍ) : φ z = φ w := by
    have h1 := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected hF (fun u hu => ?_) z.2 w.2
    · simpa using h1
    · have h2 := (hF.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hu)).hasDerivAt.scomp_of_eq
        (0 : ℝ) ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add u) (by simp)
      have h3 : ((⇑φ ∘ ofComplex) ∘ fun t : ℝ => u + Complex.ofRealCLM t) = fun _ => φ ⟨u, hu⟩ := by
        funext t
        have h4 : 0 < (u + t).im := by simpa using hu
        have h5 : t +ᵥ (⟨u, hu⟩ : ℍ) = ⟨u + t, h4⟩ := by
          ext
          simp [add_comm]
        simpa [Function.comp_apply, ofComplex_apply_of_im_pos h4, h5] using hφ t ⟨u, hu⟩
      rw [h3] at h2
      simpa using h2.unique (hasDerivAt_const (0 : ℝ) _)
  ext z
  have h1 := h0.congr fun w => hc w z
  simpa using (tendsto_nhds_unique h1 tendsto_const_nhds).symm

/-- **Harmonic Beltrami differentials**: if the Beltrami differential of a field is `(i / 2) y² ψ̄`,
then a quadratic differential `φ` has the value `⟨φ, ψ⟩` on it. -/
theorem pairing_eq_coMetric {p : ℍ → S} {W : ℍ → ℂ} {ψ : QuadraticDifferential p}
    (h : ∀ z, beltrami W z = Complex.I / 2 * z.im ^ 2 * conj (ψ z)) (φ : QuadraticDifferential p) :
    pairing p W φ = coMetric p φ ψ := by
  rw [pairing, coMetric, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [h]
  linear_combination -φ z * conj (ψ z) * (z.im : ℂ) ^ 2 * Complex.I_mul_I

end QuadraticDifferential

section Deformation

open Filter Topology

variable {S : Type*} [TopologicalSpace S] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {X : V → FiniteAreaSpace S} {y v : V} {p : ℍ → S} {W : ℍ → ℂ}

/-- The Beltrami differential of the restriction of a differentiable function of the plane. -/
theorem beltrami_coe {F : ℂ → ℂ} {F' : ℂ →L[ℝ] ℂ} {z : ℍ} (h : HasFDerivAt F F' z) :
    beltrami (fun w => F w) z = (F' 1 + Complex.I * F' Complex.I) / 2 := by
  have e : (fun w : ℍ => F w) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] F := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hw]
  rw [beltrami, e.fderiv_eq, h.fderiv]

/-- The Beltrami differential of the field `z̄ ∂/∂z` is `1`. -/
theorem beltrami_conj (z : ℍ) : beltrami (fun w => conj (w : ℂ)) z = 1 := by
  rw [beltrami_coe (F := conj) Complex.conjCLE.hasFDerivAt]
  simp

/-- The field `W` is holomorphic where its Beltrami differential is zero. -/
theorem beltrami_eq_zero_iff {W : ℍ → ℂ} {z : ℍ}
    (hW : DifferentiableAt ℝ (W ∘ ofComplex) z) :
    beltrami W z = 0 ↔ DifferentiableAt ℂ (W ∘ ofComplex) z := by
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right hW, beltrami,
    div_eq_zero_iff, or_iff_left two_ne_zero, smul_eq_mul]
  constructor <;> intro h
  · linear_combination -Complex.I * h + fderiv ℝ (W ∘ ofComplex) z Complex.I * Complex.I_mul_I
  · rw [h]
    linear_combination fderiv ℝ (W ∘ ofComplex) z 1 * Complex.I_mul_I

/-- An infinitesimal isometry in another coordinate is an infinitesimal isometry. -/
theorem exists_killing_slash (g : SL(2, ℝ)) (a b c : ℝ) : ∃ a' b' c' : ℝ, ∀ z : ℍ,
    ((fun w : ℍ => a * (w : ℂ) ^ 2 + b * w + c) ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) z =
      a' * (z : ℂ) ^ 2 + b' * z + c' := by
  refine ⟨a * g 0 0 ^ 2 + b * g 0 0 * g 1 0 + c * g 1 0 ^ 2,
    2 * a * g 0 0 * g 0 1 + b * (g 0 0 * g 1 1 + g 0 1 * g 1 0) + 2 * c * g 1 0 * g 1 1,
    a * g 0 1 ^ 2 + b * g 0 1 * g 1 1 + c * g 1 1 ^ 2, fun z => ?_⟩
  have h : ((g • z : ℍ) : ℂ) * (g 1 0 * z + g 1 1) = g 0 0 * z + g 0 1 := coe_smul_mul_denom g z
  have e (u d : ℂ) : (a * u ^ 2 + b * u + c) * d ^ 2 =
      a * (u * d) ^ 2 + b * (u * d) * d + c * d ^ 2 := by ring
  rw [slash_neg_two, e, h]
  push_cast
  ring

/-- Infinitesimal isometries change no length. -/
theorem isDeformation_killing (m : FiniteAreaSpace S) (y v : V) (p : ℍ → S) (a b c : ℝ) :
    IsDeformation (fun _ => m) y v p fun z => a * (z : ℂ) ^ 2 + b * z + c := by
  have hhol : Differentiable ℂ fun z : ℂ => a * z ^ 2 + b * z + c := by fun_prop
  have hev (z : ℍ) : (fun w : ℍ => a * (w : ℂ) ^ 2 + b * w + c) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      fun z : ℂ => a * z ^ 2 + b * z + c := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hw]
  refine ⟨?_, ⟨|a| + |b| + |c|, fun z => ⟨?_, ?_⟩⟩, fun γ _ => ?_, fun d g L hL h => ?_⟩
  · have h : ContDiff ℝ 1 fun z : ℂ => a * z ^ 2 + b * z + c := by fun_prop
    refine h.contDiffOn.congr fun z hz => ?_
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]
  · rw [beltrami_eq_zero ((hhol _).congr_of_eventuallyEq (hev z)), norm_zero]
    positivity
  · refine (norm_add₃_le).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, norm_nonneg (z : ℂ),
      mul_nonneg (abs_nonneg b) (sq_nonneg (‖(z : ℂ)‖ - 1)), mul_nonneg (abs_nonneg b)
        (sq_nonneg ‖(z : ℂ)‖), mul_nonneg (abs_nonneg c) (sq_nonneg ‖(z : ℂ)‖)]
  · obtain ⟨a', b', c', h⟩ := exists_killing_slash γ a b c
    refine ⟨a' - a, b' - b, c' - c, fun z => ?_⟩
    rw [h]
    push_cast
    ring
  · obtain ⟨a', b', c', h⟩ := exists_killing_slash g a b c
    have h1 (r : {r : ℝ // 0 < r}) :
        alongGeodesic (fun z => a * (z : ℂ) ^ 2 + b * z + c) g r = b' := by
      have hr := r.2.ne'
      rw [alongGeodesic, h, div_eq_iff hr]
      simp [pow_two]
    rw [h1, h1, sub_self]
    exact hasDerivAt_const _ _

/-- **Infinitesimal isometries change no metric**: they have the velocity zero. -/
theorem isVelocity_killing (hp : IsFiniteAreaUniformization p) (y v : V) (a b c : ℝ) :
    IsVelocity (fun _ => FiniteAreaSpace.mk p hp) y v p fun z => a * (z : ℂ) ^ 2 + b * z + c :=
  ⟨⟨hp, rfl⟩, isDeformation_killing _ y v p a b c⟩

/-- The covering determines the point: it carries velocities at one point only. -/
theorem eq_of_isVelocity {y' v' : V} {W' : ℍ → ℂ} (h : IsVelocity X y v p W)
    (h' : IsVelocity X y' v' p W') : X y = X y' := by
  obtain ⟨⟨_, h⟩, -⟩ := h
  obtain ⟨⟨_, h'⟩, -⟩ := h'
  exact h.symm.trans h'

/-- The field `z³ ∂/∂z` is no deformation: it has a pole at `∞`. -/
theorem not_isDeformation_cube : ¬ IsDeformation X y v p fun z => (z : ℂ) ^ 3 := fun h => by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  have h1 := (hC ⟨(2 * |C| + 1 : ℝ) * Complex.I, by simp; positivity⟩).2
  have h2 : ‖((2 * |C| + 1 : ℝ) : ℂ) * Complex.I‖ = 2 * |C| + 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_pow, coe_mk, h2] at h1
  nlinarith [le_abs_self C, abs_nonneg C, mul_nonneg (abs_nonneg C) (abs_nonneg C),
    mul_nonneg (sub_nonneg.2 (le_abs_self C)) (sq_nonneg (2 * |C| + 1)),
    mul_nonneg (mul_nonneg (abs_nonneg C) (abs_nonneg C)) (abs_nonneg C)]

/-- The field `z̄² ∂/∂z` is no deformation: its Beltrami differential `2 z̄` is not bounded. -/
theorem not_isDeformation_conj_sq :
    ¬ IsDeformation X y v p fun z => conj (z : ℂ) ^ 2 := fun h => by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  have hb (z : ℍ) : beltrami (fun w => conj (w : ℂ) ^ 2) z = 2 * conj (z : ℂ) := by
    have h1 : HasFDerivAt (fun w : ℂ => conj w ^ 2) _ (z : ℂ) := Complex.conjCLE.hasFDerivAt.pow 2
    rw [beltrami_coe h1]
    simp
    linear_combination -conj (z : ℂ) * Complex.I_mul_I
  have h1 := (hC ⟨(|C| + 1 : ℝ) * Complex.I, by simp; positivity⟩).1
  rw [hb, coe_mk, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at h1
  norm_num at h1
  nlinarith [le_abs_self C, abs_nonneg C]

/-- The field `i ∂/∂z` is no deformation, unless all deck transformations fix `∞`: it differs from
its translates by no infinitesimal isometries. -/
theorem not_isDeformation_I {γ : SL(2, ℝ)} (hγ : γ ∈ deckGroup p) (h0 : γ 1 0 ≠ 0) :
    ¬ IsDeformation X y v p fun _ => Complex.I := fun h => by
  obtain ⟨a, b, c, hk⟩ := h.2.2.1 γ hγ
  have h1 (t : ℝ) (ht : 0 < t) : γ 1 1 ^ 2 - γ 1 0 ^ 2 * t ^ 2 - 1 = b * t := by
    have h2 := congrArg Complex.im (hk ⟨t * Complex.I, by simpa using ht⟩)
    rw [slash_neg_two] at h2
    simp [pow_two] at h2
    linarith
  have h2 := h1 1 one_pos
  have h3 := h1 2 two_pos
  have h4 := h1 3 three_pos
  exact h0 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

/-- Deformations are continuous. -/
theorem continuous_of_isDeformation (h : IsDeformation X y v p W) : Continuous W := by
  have h1 := h.1.continuousOn.comp_continuous continuous_coe fun z => z.im_pos
  exact h1.congr fun z => by simp

/-- The Beltrami differential of a deformation is continuous. -/
theorem continuous_beltrami_of_isDeformation (h : IsDeformation X y v p W) :
    Continuous (beltrami W) := by
  have h1 : Continuous fun z : ℍ => fderiv ℝ (W ∘ ofComplex) z :=
    (h.1.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet le_rfl).comp_continuous
      continuous_coe fun z => z.im_pos
  exact ((h1.clm_apply continuous_const).add
    (continuous_const.mul (h1.clm_apply continuous_const))).div_const 2

/-- A moving point in another coordinate. -/
theorem hasDerivAt_sl2_inv_smul {g : SL(2, ℝ)} {c : ℝ → ℍ} {W : ℍ → ℂ} {z : ℍ} (h0 : c 0 = g • z)
    (h : HasDerivAt (fun t => (c t : ℂ)) (W (c 0)) 0) :
    HasDerivAt (fun t => ((g⁻¹ • c t : ℍ) : ℂ)) ((W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) z) 0 :=
  WeilPetersson.hasDerivAt_sl2_inv_smul h0 h

/-- **The first variation of the length of a closed geodesic.**  Let maps `f t` of the half-plane
carry a hyperbolic transformation to transformations `γ t`, and let `W` be their velocity at
`t = 0`.  Then the translation length of `γ t` changes at the rate that `IsVelocity` asks for. -/
theorem hasDerivAt_length_of_deformation {f : ℝ → ℍ → ℍ} {γ : ℝ → SL(2, ℝ)} {W : ℍ → ℂ}
    {g : SL(2, ℝ)} {L : ℝ} (hL : 0 < L) (hf0 : ∀ z, f 0 z = z)
    (hf : ∀ t z, f t (γ 0 • z) = γ t • f t z)
    (hW : ∀ z, HasDerivAt (fun t => (f t z : ℂ)) (W z) 0)
    (hγ : ∀ i j, DifferentiableAt ℝ (fun t => γ t i j) 0)
    (h0 : γ 0 = g * dil (L / 2) * g⁻¹) :
    HasDerivAt (fun t => 2 * Real.arcosh (max 1 (|γ t 0 0 + γ t 1 1| / 2)))
      (alongGeodesic W g ⟨Real.exp L, Real.exp_pos L⟩ - alongGeodesic W g ⟨1, one_pos⟩) 0 :=
  WeilPetersson.hasDerivAt_length_of_deformation hL hf0 hf hW hγ h0

/-- A matrix that moves a vertical half-line along itself. -/
theorem smul_eq_dil_smul {N : SL(2, ℝ)} {L : ℝ} (hL : 0 < L)
    (h : ∀ s : ℝ, N • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I =
      (⟨Real.exp (L * (s + 1)), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I) (w : ℍ) :
    N • w = dil (L / 2) • w :=
  WeilPetersson.smul_eq_dil_smul hL h w

/-- The derivative of a family of conjugates: the velocity of maps that carry the deck
transformations along changes by infinitesimal isometries. -/
theorem exists_killing_of_family {f : ℝ → ℍ → ℍ} {W : ℍ → ℂ} (hf0 : ∀ z, f 0 z = z)
    (hW : ∀ z, HasDerivAt (fun t => (f t z : ℂ)) (W z) 0) {δ : ℝ → SL(2, ℝ)}
    (hδ : ∀ i j, DifferentiableAt ℝ (fun t => δ t i j) 0)
    (hf : ∀ t z, f t (δ 0 • z) = δ t • f t z) :
    ∃ a b c : ℝ, ∀ z : ℍ,
      (W ∣[(-2 : ℤ)] (δ 0 : GL (Fin 2) ℝ)) z - W z = a * (z : ℂ) ^ 2 + b * z + c :=
  WeilPetersson.exists_killing_of_family hf0 hW hδ hf

/-- **The velocity of a family of metrics**: let `f t` be homeomorphisms of the half-plane that
carry the covering `q 0` to coverings `q t`, and the deck transformations along differentiably.
Then the derivative of `f t` at `t = 0` is a deformation with the velocity of the family. -/
theorem isVelocity_of_family [T2Space S] {q : ℝ → ℍ → S}
    (hq : ∀ t, IsFiniteAreaUniformization (q t)) {f : ℝ → ℍ ≃ₜ ℍ} {W : ℍ → ℂ}
    (hf0 : ∀ z, f 0 z = z) (hqf : ∀ t z, q t (f t z) = q 0 z)
    (hf : ∀ γ ∈ deckGroup (q 0), ∃ δ : ℝ → SL(2, ℝ), δ 0 = γ ∧
      (∀ i j, DifferentiableAt ℝ (fun t => δ t i j) 0) ∧ ∀ t z, f t (γ • z) = δ t • f t z)
    (hW : ∀ z, HasDerivAt (fun t => (f t z : ℂ)) (W z) 0)
    (hWc : ContDiffOn ℝ 1 (W ∘ ofComplex) {z | 0 < z.im})
    (hWb : ∃ C : ℝ, ∀ z : ℍ, ‖beltrami W z‖ ≤ C ∧ ‖W z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2)) :
    IsVelocity (fun t => FiniteAreaSpace.mk (q t) (hq t)) 0 1 (q 0) W :=
  WeilPetersson.isVelocity_of_family hq hf0 hqf hf hW hWc hWb

/-- The chain rule: a linear map of the parameters carries velocities to velocities. -/
theorem isVelocity_comp_iff {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (A : U →ₗ[ℝ] V)
    (y v : U) : IsVelocity (X ∘ A) y v p W ↔ IsVelocity X (A y) (A v) p W := by
  constructor <;> rintro ⟨h0, h1, h2, h3, h4⟩ <;> refine ⟨h0, h1, h2, h3, ?_⟩ <;>
    simpa only [Function.comp_apply, map_add, map_smul] using h4

/-- If the zero field is a deformation with the velocity of `X`, then the lengths of closed
geodesics are stationary. -/
theorem hasDerivAt_length_of_isDeformation_zero (h : IsDeformation X y v p 0) {c : C(Circle, S)}
    {g : SL(2, ℝ)} {L : ℝ} (hL : 0 < L) (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      p (g • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I)) :
    HasDerivAt (fun t : ℝ => FiniteAreaSpace.lengthFunction c (X (y + t • v))) 0 0 := by
  have h0 (r : {r : ℝ // 0 < r}) : alongGeodesic 0 g r = 0 := by
    rw [alongGeodesic, SlashAction.zero_slash]
    simp
  simpa [h0] using h.2.2.2 c g L hL hc

/-- A stretch of the hyperbolic plane along the imaginary axis changes the length of a closed
geodesic there, so it has not the velocity zero. -/
theorem not_isDeformation_stretch {m : FiniteAreaSpace S} {c : C(Circle, S)} {L : ℝ} (hL : 0 < L)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      p ((⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I)) :
    ¬ IsDeformation (fun _ => m) y v p fun z => Real.log ‖(z : ℂ)‖ * (z : ℂ) := fun h => by
  have h1 := (h.2.2.2 c 1 L hL fun s => by rw [hc, one_smul]).unique (hasDerivAt_const _ _)
  have h2 (r : {r : ℝ // 0 < r}) :
      alongGeodesic (fun z => Real.log ‖(z : ℂ)‖ * (z : ℂ)) 1 r = Real.log r := by
    rw [alongGeodesic, slash_neg_two, div_eq_iff r.2.ne']
    simp [abs_of_pos r.2]
  rw [h2, h2] at h1
  simp [hL.ne'] at h1

/-- So a metric that does not change has not this stretch as its velocity. -/
theorem not_isVelocity_stretch {m : FiniteAreaSpace S} {c : C(Circle, S)} {L : ℝ} (hL : 0 < L)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      p ((⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I)) :
    ¬ IsVelocity (fun _ => m) y v p fun z => Real.log ‖(z : ℂ)‖ * (z : ℂ) :=
  fun h => not_isDeformation_stretch hL hc h.2

/-- The fields `z³ ∂/∂z` and `z̄² ∂/∂z` are the velocity of no family of metrics, nor is `i ∂/∂z`,
unless all deck transformations fix `∞`. -/
theorem not_isVelocity :
    (¬ IsVelocity X y v p fun z => (z : ℂ) ^ 3) ∧ (¬ IsVelocity X y v p fun z => conj (z : ℂ) ^ 2) ∧
      ((∃ γ ∈ deckGroup p, γ 1 0 ≠ 0) → ¬ IsVelocity X y v p fun _ => Complex.I) :=
  ⟨fun h => not_isDeformation_cube h.2, fun h => not_isDeformation_conj_sq h.2,
    fun ⟨_, hγ, h0⟩ h => not_isDeformation_I hγ h0 h.2⟩

/-- **A velocity that is not zero**: if the length of a closed geodesic changes along `v`, then no
infinitesimal isometry has the velocity of `X`. -/
theorem not_isVelocity_killing {c : C(Circle, S)} {g : SL(2, ℝ)} {L l : ℝ} (hL : 0 < L)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      p (g • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I)) (hl : l ≠ 0)
    (h : HasDerivAt (fun t : ℝ => FiniteAreaSpace.lengthFunction c (X (y + t • v))) l 0)
    (a b d : ℝ) : ¬ IsVelocity X y v p fun z => a * (z : ℂ) ^ 2 + b * z + d := fun hW =>
  hl <| (h.unique (hW.2.2.2.2 c g L hL hc)).trans
    (((isDeformation_killing (X y) y v p a b d).2.2.2 c g L hL hc).unique (hasDerivAt_const _ _))

end Deformation

section Dual

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : V → FiniteAreaSpace S} {y v : V}
variable {p : ℍ → S}

/-- The quadratic differential zero is dual to the velocity zero. -/
theorem isDual_const (hp : IsFiniteAreaUniformization p) :
    IsDual (fun _ => FiniteAreaSpace.mk p hp) y v p 0 := by
  refine ⟨_, isVelocity_killing hp y v 0 0 0, fun φ => ?_⟩
  have h0 (z : ℍ) :
      beltrami (fun w => ((0 : ℝ) : ℂ) * (w : ℂ) ^ 2 + (0 : ℝ) * w + (0 : ℝ)) z = 0 := by
    rw [beltrami_coe (F := fun w => ((0 : ℝ) : ℂ) * w ^ 2 + (0 : ℝ) * w + (0 : ℝ)) (F' := 0)
      (by simpa using hasFDerivAt_const (0 : ℂ) (z : ℂ))]
    simp
  exact pairing_eq_coMetric (fun z => by rw [h0]; simp) φ

/-- A deformation with the harmonic Beltrami differential `(i / 2) y² ψ̄` has the dual `ψ`. -/
theorem isDual_of_beltrami {W : ℍ → ℂ} {ψ : QuadraticDifferential p} (hW : IsVelocity X y v p W)
    (h : ∀ z, beltrami W z = Complex.I / 2 * z.im ^ 2 * conj (ψ z)) : IsDual X y v p ψ :=
  ⟨W, hW, pairing_eq_coMetric h⟩

/-- **A tangent vector has at most one dual**, on a surface with punctures. -/
theorem isDual_unique (hS : Surface.IsPuncturedSurface ι g n) (hp : IsFiniteAreaUniformization p)
    {ψ ψ' : QuadraticDifferential p} (h : IsDual X y v p ψ) (h' : IsDual X y v p ψ') : ψ = ψ' :=
  h.unique hp hS h'

/-- The covering determines the point: it carries duals of tangent vectors at one point only. -/
theorem eq_of_isDual {y' v' : V} {ψ ψ' : QuadraticDifferential p} (h : IsDual X y v p ψ)
    (h' : IsDual X y' v' p ψ') : X y = X y' := by
  obtain ⟨_, h, -⟩ := h
  obtain ⟨_, h', -⟩ := h'
  exact eq_of_isVelocity h h'

/-- **Every tangent vector has a dual**: the velocities of Penner's coordinates. -/
theorem exists_isDual {F E : Type*} [Fintype F] [Fintype E] (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) {X : (E → ℝ) → FiniteAreaSpace S}
    (hX : ∀ x : DecoratedSpace ι, X (fun e => x.pennerCoordinate (T.edgeSet e)) = x.forget)
    {y : E → ℝ} (hy : ∀ e, 0 < y e) :
    ∃ p hp, FiniteAreaSpace.mk p hp = X y ∧
      ∀ v, ∃ ψ : QuadraticDifferential p, IsDual X y v p ψ := by
  obtain ⟨p, hp, ψ, h1, -, h2, -⟩ := exists_dual_of_forget hS T one_pos (X := X)
    (fun x => by simpa [DecoratedSpace.pennerCoordinate] using hX x) hy
  exact ⟨p, hp, h1, fun v => ⟨ψ v, h2 v⟩⟩

/-- **Duals that are not zero**: on the once-punctured torus with the lambda lengths of the three
arcs of an ideal triangulation as coordinates, at the point where they are `1`, the duals of the
first two coordinate vectors have a product with the imaginary part `8`. -/
theorem exists_isDual_puncturedTorus :
    ∃ (X : (Fin 3 → ℝ) → FiniteAreaSpace Surface.puncturedTorus) (p : ℍ → Surface.puncturedTorus)
      (ψ₀ ψ₁ : QuadraticDifferential p),
      (∀ x : DecoratedSpace (Subtype.val : Surface.puncturedTorus → Circle × Circle),
        X (fun e => x.pennerCoordinate (Surface.IdealTriangulation.puncturedTorus.edgeSet e)) =
          x.forget) ∧
      IsDual X 1 (Pi.single 0 1) p ψ₀ ∧ IsDual X 1 (Pi.single 1 1) p ψ₁ ∧
        (coMetric p ψ₁ ψ₀).im = 8 := by
  obtain ⟨X, p, -, ψ, hX, -, -, -, hψ, h⟩ := exists_dual_puncturedTorus
  exact ⟨X, p, _, _, hX, hψ _, hψ _, h⟩

/-- The value of a quadratic differential on a deformation is the integral `∫ μ φ dz ∧ dz̄` over any
measurable set with one point over each point of the surface. -/
theorem pairing_eq_integral (hp : IsFiniteAreaUniformization p) {W : ℍ → ℂ}
    (hW : IsVelocity X y v p W) {D : Set ℍ} (hD : MeasurableSet D) (hb : Set.BijOn p D Set.univ)
    (φ : QuadraticDifferential p) :
    pairing p W φ = -2 * Complex.I * ∫ z in D, beltrami W z * φ z * z.im ^ 2 :=
  (pairing_eq W φ).trans
    (congrArg _ (setIntegral_sheet hp hD hb fun _ hγ z => hW.2.beltrami_mul_smul φ hγ z))

/-- **The dual by integrals over any fundamental set**: the value `∫ μ φ dz ∧ dz̄` is the product
`∫ φ ψ̄ y² dx dy`, both over any measurable set with one point over each point of the surface. -/
theorem isDual_iff_integral {D : Set ℍ} (hD : MeasurableSet D) (hb : Set.BijOn p D Set.univ)
    {ψ : QuadraticDifferential p} :
    IsDual X y v p ψ ↔ ∃ W, IsVelocity X y v p W ∧ ∀ φ : QuadraticDifferential p,
      -2 * Complex.I * ∫ z in D, beltrami W z * φ z * z.im ^ 2 =
        ∫ z in D, conj (ψ z) * φ z * z.im ^ 4 :=
  exists_congr fun W => and_congr_right fun hW => forall_congr' fun φ => by
    obtain ⟨⟨hp, -⟩, -⟩ := id hW
    rw [pairing_eq_integral hp hW hD hb, coMetric_eq,
      setIntegral_sheet hp hD hb fun _ hγ z => petersson_smul φ ψ hγ z]
    rfl

/-- **The dual does not depend on the covering of the metric**: for `p ∘ g` it is the same quadratic
differential, with its coefficient in the new coordinate. -/
theorem isDual_comp_smul (g : SL(2, ℝ)) (hp : IsFiniteAreaUniformization p)
    {hg : IsFiniteAreaUniformization fun z => p (g • z)}
    (hpg : FiniteAreaSpace.mk _ hg = FiniteAreaSpace.mk p hp) {ψ : QuadraticDifferential p}
    {ψ' : QuadraticDifferential fun z => p (g • z)} (h : IsDual X y v p ψ)
    (hψ : ψ' = ⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) : IsDual X y v (fun z => p (g • z)) ψ' :=
  h.slash (k := .refl S) (fun _ => rfl) (.refl _) hpg hψ

end Dual

end FurtherNotions.WeilPetersson.Sanity
