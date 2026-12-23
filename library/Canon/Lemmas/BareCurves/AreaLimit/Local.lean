/-
Weighted areas of maps that are close to each other.
-/
import Canon.Lemmas.BareCurves.AreaLimit.Chart

/-!
# Weighted areas of maps that are close to each other

## Main definition

* `BareCurves.HasEnergyLe`: the energy in a chart is bounded.

## Main results

* `BareCurves.IsPartOf.abs_integral_sub_le`: the weighted areas of maps of bounded energy that are
  close to each other.
* `BareCurves.IsPartOf.abs_integral_le`: the weighted area is small compared with the energy.
* `BareCurves.IsTameMap.hasEnergyLe`: the energy of a tame map.
-/

open Filter Function Manifold MeasureTheory Module Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {v v' : BareMap L} {w : X → V} {C : ℝ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {ψ : S → v.carrier} {ψ' : S → v'.carrier} {p : S}
  {h : EuclideanSpace ℝ (Fin 2) → ℝ} {N : Opens S} {B : Set X} {κ : X → V →L[ℝ] ℝ}

theorem jacobian_zero (z : EuclideanSpace ℝ (Fin 2)) :
    jacobian (0 : EuclideanSpace ℝ (Fin 2) → V →L[ℝ] ℝ) 0 z = 0 := by
  simp [jacobian]

/-- If the differences of a function are bounded by those of another one, so are its derivatives. -/
theorem norm_fderiv_le_of_norm_sub_le {P W W' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {f : P → W}
    {g : P → W'} {z : P} {C : ℝ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (h : ∀ᶠ y in 𝓝 z, ‖g y - g z‖ ≤ C * ‖f y - f z‖) (x : P) :
    ‖fderiv ℝ g z x‖ ≤ C * ‖fderiv ℝ f z x‖ := by
  have h1 := hasDerivAt_iff_tendsto_slope_zero.1 (hf.hasFDerivAt.hasLineDerivAt x)
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1 (hg.hasFDerivAt.hasLineDerivAt x)
  refine le_of_tendsto_of_tendsto h2.norm (h1.norm.const_mul C) ?_
  have h3 : Tendsto (fun t : ℝ => z + t • x) (𝓝[≠] 0) (𝓝 z) := by
    have h4 : ContinuousAt (fun t : ℝ => z + t • x) 0 := by fun_prop
    simpa [ContinuousAt] using h4.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  filter_upwards [h3.eventually h] with t ht
  rw [norm_smul, norm_smul, mul_left_comm]
  simpa using mul_le_mul_of_nonneg_left ht (norm_nonneg t⁻¹)

/-- Functions with compact support have bounded derivatives. -/
theorem exists_forall_abs_fderiv_le (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) :
    ∃ M, 0 ≤ M ∧ ∀ z (j : Fin 2), |fderiv ℝ h z (EuclideanSpace.single j 1)| ≤ M := by
  obtain ⟨M, hM⟩ := (hh.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv ℝ)
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun z j => ((fderiv ℝ h z).le_opNorm _).trans ?_⟩
  rw [PiLp.norm_single, norm_one, mul_one]
  exact hM z

omit [CompactSpace S] in
/-- The weighted density of the area is integrable. -/
theorem IsPartOf.integrableOn (hψ : IsPartOf N v B ψ) (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hκ : IsPrimitiveOn σ L w κ C B) (hh : ContDiff ℝ 2 h)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ chartPart p N) :
    IntegrableOn (fun z => h z * jacobian ((κ ∘ v.toFun) ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm)
      ((w ∘ v.toFun) ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm) z) {z | 0 < z 0} planeBasis.addHaar := by
  have h1 := (setIntegral_sub_jacobian (ν := planeBasis.addHaar) (K' := 0) (F' := 0)
    (isOpen_chartPart p N.isOpen) (hψ.contDiffOn (hκ.contMDiff.comp hv)) contDiffOn_const
    (hψ.contDiffOn (hw.comp hv)) contDiffOn_const (fun z hz h0 => hψ.eq_zero hκ hz h0)
    (fun _ _ _ => rfl) hh hc (inter_subset_left.trans hs)).1
  simpa only [jacobian_zero, sub_zero] using h1

omit [CompactSpace S] in
/-- The derivatives of the primitive are bounded by those of the map. -/
theorem IsPartOf.norm_fderiv_le (hψ : IsPartOf N v B ψ) (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hκ : IsPrimitiveOn σ L w κ C B)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ chartPart p N) (h0 : 0 < z 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ ((κ ∘ v.toFun) ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm) z x‖ ≤
      C * ‖fderiv ℝ ((w ∘ v.toFun) ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm) z x‖ := by
  have h1 : {z | 0 < z 0} ∩ chartPart p N ∈ 𝓝 z :=
    (isOpen_halfPlane.inter (isOpen_chartPart p N.isOpen)).mem_nhds ⟨h0, hz⟩
  have h2 : {z | 0 ≤ z 0} ∩ chartPart p N ∈ 𝓝 z :=
    mem_of_superset h1 fun y hy => ⟨(show 0 < y 0 from hy.1).le, hy.2⟩
  refine norm_fderiv_le_of_norm_sub_le
    (((hψ.contDiffOn (hw.comp hv)).contDiffAt h2).differentiableAt (by simp))
    (((hψ.contDiffOn (hκ.contMDiff.comp hv)).contDiffAt h2).differentiableAt (by simp)) ?_ x
  filter_upwards [h2] with y hy
  exact hκ.norm_sub_le _ (hψ.mem _ ((mem_chartPart_iff hy.1).1 hy.2).2) _
    (hψ.mem _ ((mem_chartPart_iff h0.le).1 hz).2)

/-- In the chart at `p` the **energy** on the part `Z` of the half-plane is at most `K`. -/
def HasEnergyLe (w : X → V) (v : BareMap L) (ψ : S → v.carrier) (p : S)
    (Z : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin 2) → ℝ, IntegrableOn e (Z ∩ {z | 0 < z 0}) planeBasis.addHaar ∧
    ∫ z in Z ∩ {z | 0 < z 0}, e z ∂planeBasis.addHaar ≤ K ∧ ∀ z ∈ Z, 0 < z 0 →
      ‖fderiv ℝ ((w ∘ v.toFun) ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm) z
          (EuclideanSpace.single 0 1)‖ ^ 2 +
        ‖fderiv ℝ ((w ∘ v.toFun) ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm) z
          (EuclideanSpace.single 1 1)‖ ^ 2 ≤ e z

omit [IsManifold 𝓘(ℝ, E) ∞ X] [BorderedRiemannSurface S] [CompactSpace S] [ChartedSpace E X] in
/-- The energy on smaller sets. -/
theorem HasEnergyLe.mono {Z Z' : Set (EuclideanSpace ℝ (Fin 2))} {K K' : ℝ}
    (h : HasEnergyLe w v ψ p Z K) (hZ : IsClosed Z) (hZZ : Z' ⊆ Z) (hK : K ≤ K') :
    HasEnergyLe w v ψ p Z' K' := by
  obtain ⟨e, h1, h2, h3⟩ := h
  have h4 := inter_subset_inter_left {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0} hZZ
  refine ⟨e, h1.mono_set h4, (setIntegral_mono_set h1 ((ae_restrict_iff'
    (hZ.measurableSet.inter isOpen_halfPlane.measurableSet)).2 (.of_forall fun z hz => ?_))
      h4.eventuallyLE).trans (h2.trans hK), fun z hz => h3 z (hZZ hz)⟩
  exact (by positivity : (0 : ℝ) ≤ _).trans (h3 z hz.1 hz.2)

/-- **The difference of the weighted areas** of two maps. -/
theorem IsPartOf.abs_integral_sub_le (hψ : IsPartOf N v B ψ) (hψ' : IsPartOf N v' B ψ') (hp : p ∈ N)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) (hv' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v'.toFun)
    {μ : Measure v.carrier} (hμ : IsAreaMeasure v σ μ) {μ' : Measure v'.carrier}
    (hμ' : IsAreaMeasure v' σ μ') (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hκ : IsPrimitiveOn σ L w κ C B) (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ chartPart p N) {M ε K : ℝ} (hM0 : 0 ≤ M) (hε0 : 0 ≤ ε)
    (hM : ∀ z (j : Fin 2), |fderiv ℝ h z (EuclideanSpace.single j 1)| ≤ M)
    (hε : ∀ q ∈ N, ‖w (v.toFun (ψ q)) - w (v'.toFun (ψ' q))‖ ≤ ε ∧
      ‖κ (v.toFun (ψ q)) - κ (v'.toFun (ψ' q))‖ ≤ ε) (hK : HasEnergyLe w v ψ p (tsupport h) K)
    (hK' : HasEnergyLe w v' ψ' p (tsupport h) K) :
    |∫ x, pushed ψ (chartFunction p h) x ∂μ - ∫ x, pushed ψ' (chartFunction p h) x ∂μ'| ≤
      M * ε * (4 * planeBasis.addHaar.real (tsupport h ∩ {z | 0 < z 0}) + (1 + C ^ 2) * K) := by
  obtain ⟨e, h2, h3, h4⟩ := hK
  obtain ⟨e', h2', h3', h4'⟩ := hK'
  rw [hψ.integral_eq hp hv hμ hw hκ hh.continuous hc hs,
    hψ'.integral_eq hp hv' hμ' hw hκ hh.continuous hc hs,
    ← integral_sub (hψ.integrableOn hv hw hκ hh hc hs) (hψ'.integrableOn hv' hw hκ hh hc hs)]
  simp_rw [← mul_sub]
  have h1 : ∀ z ∈ tsupport h, 0 < z 0 → (extChartAt (𝓡∂ 2) p).symm z ∈ N := fun z hz h0 =>
    ((mem_chartPart_iff h0.le).1 (hs hz)).2
  refine (abs_setIntegral_sub_jacobian_le (isOpen_chartPart p N.isOpen)
    (hψ.contDiffOn (hκ.contMDiff.comp hv)) (hψ'.contDiffOn (hκ.contMDiff.comp hv'))
    (hψ.contDiffOn (hw.comp hv)) (hψ'.contDiffOn (hw.comp hv')) (fun z hz h0 => hψ.eq_zero hκ hz h0)
    (fun z hz h0 => hψ'.eq_zero hκ hz h0) hh hc (inter_subset_left.trans hs) one_pos hM
    (fun z hz h0 => hε _ (h1 z hz h0)) (h2.add (h2'.const_mul (C ^ 2))) fun z hz h0 => ?_).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · refine add_le_add (h4 z hz h0) ((add_le_add ?_ ?_).trans_eq (mul_add _ _ _).symm |>.trans
      (mul_le_mul_of_nonneg_left (h4' z hz h0) (by positivity)))
    all_goals
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hψ'.norm_fderiv_le hv' hw hκ (hs hz) h0 _) 2
  · rw [div_one, one_mul, integral_add' h2 (h2'.const_mul _), integral_const_mul]
    have := mul_le_mul_of_nonneg_left h3' (sq_nonneg C)
    linarith

/-- **The weighted area** is small compared with the energy, up to a constant. -/
theorem IsPartOf.abs_integral_le (hψ : IsPartOf N v B ψ) (hp : p ∈ N)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) {μ : Measure v.carrier} (hμ : IsAreaMeasure v σ μ)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hκ : IsPrimitiveOn σ L w κ C B) (hh : ContDiff ℝ 2 h)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ chartPart p N) {M R δ K : ℝ} (hM0 : 0 ≤ M)
    (hR0 : 0 ≤ R) (hδ : 0 < δ)
    (hM : ∀ z (j : Fin 2), |fderiv ℝ h z (EuclideanSpace.single j 1)| ≤ M)
    (hR : ∀ y ∈ B, ‖w y‖ ≤ R ∧ ‖κ y‖ ≤ R) (hK : HasEnergyLe w v ψ p (tsupport h) K) :
    |∫ x, pushed ψ (chartFunction p h) x ∂μ| ≤
      M * R * (4 / δ * planeBasis.addHaar.real (tsupport h ∩ {z | 0 < z 0}) + δ * K) := by
  obtain ⟨e, he, h3, hle⟩ := hK
  have h1 : ∀ z ∈ tsupport h, 0 < z 0 → v.toFun (ψ ((extChartAt (𝓡∂ 2) p).symm z)) ∈ B :=
    fun z hz h0 => hψ.mem _ ((mem_chartPart_iff h0.le).1 (hs hz)).2
  have h2 := abs_setIntegral_sub_jacobian_le (ν := planeBasis.addHaar) (K' := 0) (F' := 0)
    (isOpen_chartPart p N.isOpen) (hψ.contDiffOn (hκ.contMDiff.comp hv)) contDiffOn_const
    (hψ.contDiffOn (hw.comp hv)) contDiffOn_const (fun z hz h0 => hψ.eq_zero hκ hz h0)
    (fun _ _ _ => rfl) hh hc (inter_subset_left.trans hs) hδ hM
    (fun z hz h0 => by simpa using hR _ (h1 z hz h0)) he (fun z hz h0 => by
      simpa using hle z hz h0)
  rw [hψ.integral_eq hp hv hμ hw hκ hh.continuous hc hs]
  refine le_trans (by simpa only [jacobian_zero, sub_zero] using h2)
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact add_le_add_right (mul_le_mul_of_nonneg_left h3 hδ.le) _

/-- **The energy of a tame map** in the coordinates is at most a multiple of its area. -/
theorem IsTameMap.hasEnergyLe (hv : IsTameMap σ v w C) (hC : 0 ≤ C) (hψ : IsPartOf N v B ψ)
    (hp : p ∈ N) {μ : Measure v.carrier} (hμ : IsAreaMeasure v σ μ)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hκ : IsPrimitiveOn σ L w κ C B)
    (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) (hs : tsupport h ⊆ chartPart p N)
    (h01 : ∀ z, h z ∈ Icc (0 : ℝ) 1) {Z : Set (EuclideanSpace ℝ (Fin 2))} (hZ : IsClosed Z)
    (hhZ : ∀ z ∈ Z, h z = 1) :
    HasEnergyLe w v ψ p Z (2 * C * μ.real univ) := by
  set φ := extChartAt (𝓡∂ 2) p
  set j := jacobian ((κ ∘ v.toFun) ∘ ψ ∘ φ.symm) ((w ∘ v.toFun) ∘ ψ ∘ φ.symm)
  have h1 : ∀ z ∈ chartPart p N, 0 < z 0 → 0 ≤ j z ∧
      ‖fderiv ℝ ((w ∘ v.toFun) ∘ ψ ∘ φ.symm) z (EuclideanSpace.single 0 1)‖ ^ 2 +
        ‖fderiv ℝ ((w ∘ v.toFun) ∘ ψ ∘ φ.symm) z (EuclideanSpace.single 1 1)‖ ^ 2 ≤
          2 * C * j z := fun z hz h0 => by
    obtain ⟨h2, h3⟩ := (mem_chartPart_iff h0.le).1 hz
    obtain ⟨c, D, hcD, hgD⟩ := exists_hasMFDerivAt_comp_symm hψ.isHolomorphic hp h2 h0 h3
    have h4 : j z = (c.re ^ 2 + c.im ^ 2) * areaDensity σ v ((ψ ∘ φ.symm) z) :=
      jacobian_eq hw hκ.contMDiff ((hv.contMDiff _).mdifferentiableAt (by simp))
        (hκ.apply_eq _ (hψ.mem _ h3)) hcD hgD
    rw [h4]
    exact ⟨mul_nonneg (by positivity) (hv.density_nonneg _), hv.sq_norm_fderiv_le hw hcD hgD⟩
  have hZs : ∀ z ∈ Z, z ∈ chartPart p N := fun z hz =>
    hs (subset_tsupport _ (by rw [mem_support, hhZ z hz]; exact one_ne_zero))
  have hZm : MeasurableSet (Z ∩ {z | 0 < z 0}) :=
    hZ.measurableSet.inter isOpen_halfPlane.measurableSet
  have h2 := hψ.integrableOn hv.contMDiff hw hκ hh hc hs
  have h3 : IntegrableOn j (Z ∩ {z | 0 < z 0}) planeBasis.addHaar :=
    (h2.mono_set inter_subset_right).congr_fun (fun z hz => by
      show h z * j z = j z
      rw [hhZ z hz.1, one_mul]) hZm
  refine ⟨fun z => 2 * C * j z, h3.const_mul _, ?_, fun z hz h0 => (h1 z (hZs z hz) h0).2⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := hμ.1
  calc ∫ z in Z ∩ {z | 0 < z 0}, j z ∂planeBasis.addHaar
      = ∫ z in Z ∩ {z | 0 < z 0}, h z * j z ∂planeBasis.addHaar :=
        setIntegral_congr_fun hZm fun z hz => by
          show j z = h z * j z
          rw [hhZ z hz.1, one_mul]
    _ ≤ ∫ z in {z | 0 < z 0}, h z * j z ∂planeBasis.addHaar := by
        refine setIntegral_mono_set h2 ((ae_restrict_iff' isOpen_halfPlane.measurableSet).2
          (.of_forall fun z h0 => ?_)) inter_subset_right.eventuallyLE
        rcases eq_or_ne (h z) 0 with h4 | h4
        · exact (by rw [h4, zero_mul] : h z * j z = 0).ge
        · exact mul_nonneg (h01 z).1 (h1 z (hs (subset_tsupport _ h4)) h0).1
    _ = ∫ x, pushed ψ (chartFunction p h) x ∂μ :=
        (hψ.integral_eq hp hv.contMDiff hμ hw hκ hh.continuous hc hs).symm
    _ ≤ ∫ _, (1 : ℝ) ∂μ :=
        have h4 := pushed_mem (ψ := ψ) (s := Icc (0 : ℝ) 1) (by simp)
          (chartFunction_mem (p := p) (by simp) h01)
        integral_mono_of_nonneg (.of_forall fun x => (h4 x).1) (integrable_const _)
          (.of_forall fun x => (h4 x).2)
    _ = _ := by simp

end BareCurves
