/-
Holomorphic discs in immersed surfaces with complex tangent planes.
-/
import Canon.Lemmas.EmbeddedContact.Local.Coordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PlaneMaps
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.Disc
import Canon.Lemmas.Manifold.ImmersionInjOn

/-!
# Discs in complex surfaces

The tangent planes of an immersed surface may be complex lines although its parametrisation is not
holomorphic. Then they give the surface a smooth complex structure, and in isothermal parameters it
is holomorphic.

## Main results

* `EmbeddedContact.exists_holomorphic_coordinate`: surfaces in a vector space.
* `EmbeddedContact.HasComplexPlanes.exists_disc`: surfaces in a symplectisation.
-/

open Complex Filter Function Metric Set Topology
open FarFloer.Taubes
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- Changes of scale, with or without conjugation. -/
private theorem exists_similarity {σ r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) :
    ∃ c : ℂ ≃L[ℝ] ℂ, (∀ v, c (I * v) = σ • (I * c v)) ∧ ∀ v, ‖c v‖ = r * ‖v‖ := by
  let s := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ) (Units.mk0 r hr.ne')
  have hs (v : ℂ) : s v = r • v := rfl
  rcases hσ with rfl | rfl
  · exact ⟨s, fun v => by rw [hs, hs, one_smul, mul_smul_comm], fun v => by
      rw [hs, norm_smul, Real.norm_of_nonneg hr.le]⟩
  · refine ⟨conjCLE.trans s, fun v => ?_, fun v => ?_⟩
    · change s (conj (I * v)) = (-1 : ℝ) • (I * s (conj v))
      rw [hs, hs, map_mul, conj_I, mul_smul_comm, neg_mul, neg_smul, one_smul, smul_neg]
    · change ‖s (conj v)‖ = _
      rw [hs, norm_smul, Real.norm_of_nonneg hr.le, RCLike.norm_conj]

/-- **An immersed surface with complex tangent planes** has holomorphic coordinates. -/
theorem exists_holomorphic_coordinate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℂ → E} {K : ℂ → E →L[ℝ] E} {O : Set ℂ} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hK : ContDiffOn ℝ ∞ K O) (hK2 : ∀ ζ ∈ O, ∀ v, K ζ (K ζ v) = -v)
    (hi : ∀ ζ ∈ O, Injective (fderiv ℝ f ζ))
    (hc : ∀ ζ ∈ O, ∀ v, ∃ v', K ζ (fderiv ℝ f ζ v) = fderiv ℝ f ζ v') {a : ℂ} (ha : a ∈ O) :
    ∃ b : ℂ → ℂ, ContDiffOn ℝ ∞ b (ball 0 1) ∧ MapsTo b (ball 0 1) O ∧ InjOn b (ball 0 1) ∧
      b 0 = a ∧ map b (𝓝 0) = 𝓝 a ∧ ∀ ζ ∈ ball (0 : ℂ) 1, fderiv ℝ b ζ ≠ 0 ∧ ∀ v,
        fderiv ℝ f (b ζ) (fderiv ℝ b ζ (I * v)) =
          K (b ζ) (fderiv ℝ f (b ζ) (fderiv ℝ b ζ v)) := by
  obtain ⟨l, hl⟩ := (fderiv ℝ f a : ℂ →ₗ[ℝ] E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hi a ha))
  let L : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap l
  have hA : ContDiffOn ℝ ∞ (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by simp)
  let P (ζ : ℂ) : ℂ →L[ℝ] ℂ := L.comp (fderiv ℝ f ζ)
  have hP : ContDiffOn ℝ ∞ P O := contDiffOn_const.clm_comp hA
  have hPa : P a = 1 := ContinuousLinearMap.ext fun v => DFunLike.congr_fun hl v
  have hU : IsOpen (O ∩ P ⁻¹' {T | IsUnit T}) := hP.continuousOn.isOpen_inter_preimage hO
    Units.isOpen
  -- the complex structure on the plane
  let j (ζ : ℂ) : ℂ →L[ℝ] ℂ := (Ring.inverse (P ζ)).comp (L.comp ((K ζ).comp (fderiv ℝ f ζ)))
  have hj : ContDiffOn ℝ ∞ j (O ∩ P ⁻¹' {T | IsUnit T}) := by
    refine ContDiffOn.clm_comp (fun ζ hζ => ?_) (contDiffOn_const.clm_comp
      ((hK.clm_comp hA).mono inter_subset_left))
    obtain ⟨u, hu⟩ := hζ.2
    exact ((hu ▸ contDiffAt_ringInverse ℝ u).comp ζ
      (hP.contDiffAt (hO.mem_nhds hζ.1))).contDiffWithinAt
  have hjA {ζ : ℂ} (hζ : ζ ∈ O ∩ P ⁻¹' {T | IsUnit T}) (v : ℂ) :
      fderiv ℝ f ζ (j ζ v) = K ζ (fderiv ℝ f ζ v) := by
    obtain ⟨v', hv'⟩ := hc ζ hζ.1 v
    have h1 : j ζ v = (Ring.inverse (P ζ) * P ζ) v' := by
      change Ring.inverse (P ζ) (L (K ζ (fderiv ℝ f ζ v))) = _
      rw [hv']
      rfl
    rw [h1, Ring.inverse_mul_cancel _ hζ.2, hv']
    rfl
  have hj2 {ζ : ℂ} (hζ : ζ ∈ O ∩ P ⁻¹' {T | IsUnit T}) (v : ℂ) : j ζ (j ζ v) = -v :=
    hi ζ hζ.1 (by rw [hjA hζ, hjA hζ, hK2 ζ hζ.1, map_neg])
  have haU : a ∈ O ∩ P ⁻¹' {T | IsUnit T} := ⟨ha, by rw [mem_preimage, hPa]; exact isUnit_one⟩
  -- a disc for it, up to the orientation
  obtain ⟨σ, hσ, h0⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (j a 1).im := by
    have h0 : (j a 1).im ≠ 0 := fun h => by
      have h1 : j a 1 = (j a 1).re • 1 := by
        apply Complex.ext <;> simp [h]
      have h2 := hj2 haU 1
      rw [h1, map_smul, h1] at h2
      have h3 := congrArg Complex.re h2
      simp at h3
      nlinarith [sq_nonneg (j a 1).re]
    exact h0.lt_or_gt.elim (fun h => ⟨-1, Or.inr rfl, by linarith⟩)
      fun h => ⟨1, Or.inl rfl, by linarith⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hV : IsOpen ((O ∩ P ⁻¹' {T | IsUnit T}) ∩ (fun ζ => σ * (j ζ 1).im) ⁻¹' Ioi 0) :=
    ContinuousOn.isOpen_inter_preimage (continuousOn_const.mul (continuous_im.comp_continuousOn
      (hj.continuousOn.clm_apply continuousOn_const))) hU isOpen_Ioi
  obtain ⟨b, hb, hbO, hb0, hbm, hbJ⟩ := FloerAnalysis.Beltrami.exists_holomorphic_disc hV
    (j := fun ζ => σ • j ζ) ((hj.mono inter_subset_left).const_smul σ)
    (fun ζ hζ v => by
      change σ • j ζ (σ • j ζ v) = -v
      rw [map_smul, smul_smul, hσ2, one_smul, hj2 hζ.1])
    (fun ζ hζ => by simpa using hζ.2) (z₀ := a) ⟨haU, h0⟩
  have hbI {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (v : ℂ) :
      fderiv ℝ b ζ (I * v) = σ • j (b ζ) (fderiv ℝ b ζ v) := by
    have h1 : fderiv ℝ b ζ I = σ • j (b ζ) (fderiv ℝ b ζ 1) := (hbJ ζ hζ).2
    have h2 : v = v.re • (1 : ℂ) + v.im • I := by simp
    have h3 : I * v = v.re • I - v.im • (1 : ℂ) := by
      apply Complex.ext <;> simp
    rw [h3]
    nth_rewrite 3 [h2]
    simp only [map_add, map_sub, map_smul, h1, hj2 (hbO hζ).1]
    rw [smul_add, smul_comm σ, smul_comm σ v.im, smul_smul σ σ, hσ2]
    simp [sub_eq_add_neg]
  -- it is injective on a smaller disc
  have hb1 : Injective (fderiv ℝ b 0) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hv0 => (hbJ 0
      (mem_ball_self one_pos)).1 ?_
    have h1 : (1 : ℂ) = v⁻¹.re • v + v⁻¹.im • (I * v) := by
      have h1 := inv_mul_cancel₀ hv0
      rw [← re_add_im v⁻¹] at h1
      rw [real_smul, real_smul, ← h1]
      ring
    rw [h1, map_add, map_smul, map_smul, hbI (mem_ball_self one_pos), hv]
    simp
  obtain ⟨V, hV, hbV⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv (J := 𝓘(ℝ, ℂ))
    (I := 𝓘(ℝ, ℂ)) (x := b) (c := 0) (((hb.contDiffAt (ball_mem_nhds 0 one_pos)).of_le
      (by simp)).contMDiffAt) (by rwa [mfderiv_eq_fderiv])
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (ball_mem_nhds 0 one_pos))
  obtain ⟨c, hcI, hcr⟩ := exists_similarity hσ hr
  have hc : MapsTo c (ball 0 1) (ball 0 r) := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [hcr]
    exact mul_lt_of_lt_one_right hr hζ
  have hc1 : MapsTo c (ball 0 1) (ball 0 1) := fun ζ hζ => (hrV (hc hζ)).2
  have hd {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (v : ℂ) :
      fderiv ℝ (b ∘ c) ζ v = fderiv ℝ b (c ζ) (c v) := by
    have h1 : HasFDerivAt (b ∘ c) _ ζ := ((hb.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (hc1 hζ))).hasFDerivAt.comp ζ c.hasFDerivAt
    rw [h1.fderiv]
    rfl
  refine ⟨b ∘ c, hb.comp c.contDiff.contDiffOn hc1, fun ζ hζ => (hbO (hc1 hζ)).1.1,
    fun ζ hζ ζ' hζ' h => c.injective (hbV (hrV (hc hζ)).1 (hrV (hc hζ')).1 h), ?_, ?_,
    fun ζ hζ => ⟨fun h => ?_, fun v => ?_⟩⟩
  · rw [comp_apply, map_zero, hb0]
  · rw [← map_map, ← c.coe_toHomeomorph, c.toHomeomorph.map_nhds_eq]
    simpa using hbm
  · have h1 := hd hζ (c.symm 1)
    rw [h, c.apply_symm_apply] at h1
    exact (hbJ _ (hc1 hζ)).1 h1.symm
  · rw [hd hζ, hd hζ, hcI, map_smul, hbI (hc1 hζ), smul_smul, hσ2, one_smul]
    exact hjA (hbO (hc1 hζ)).1 _

/-- Holomorphic coordinates, for an invariant complex structure on a product with the line. -/
private theorem exists_coordinate_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {S : F → ℝ × F →L[ℝ] ℝ × F} {T : Set F} (hS : ContDiffOn ℝ ∞ S T)
    (hS2 : ∀ x ∈ T, ∀ v, S x (S x v) = -v) {f : ℂ → ℝ × F} {O : Set ℂ} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hfT : ∀ ζ ∈ O, (f ζ).2 ∈ T)
    (hi : ∀ ζ ∈ O, Injective (fderiv ℝ f ζ))
    (hc : ∀ ζ ∈ O, ∀ v, ∃ v', S (f ζ).2 (fderiv ℝ f ζ v) = fderiv ℝ f ζ v') {a : ℂ}
    (ha : a ∈ O) :
    ∃ b : ℂ → ℂ, ContDiffOn ℝ ∞ b (ball 0 1) ∧ MapsTo b (ball 0 1) O ∧ InjOn b (ball 0 1) ∧
      b 0 = a ∧ map b (𝓝 0) = 𝓝 a ∧ ∀ ζ ∈ ball (0 : ℂ) 1, fderiv ℝ b ζ ≠ 0 ∧ ∀ v,
        fderiv ℝ f (b ζ) (fderiv ℝ b ζ (I * v)) =
          S (f (b ζ)).2 (fderiv ℝ f (b ζ) (fderiv ℝ b ζ v)) :=
  exists_holomorphic_coordinate (K := fun ζ => S (f ζ).2) hO hf
    (hS.comp (contDiff_snd.comp_contDiffOn hf) fun _ hζ => hfT _ hζ)
    (fun _ hζ => hS2 _ (hfT _ hζ)) hi hc ha

set_option maxHeartbeats 1000000 in
/-- Holomorphic coordinates, for an invariant complex structure on the model space. -/
private theorem exists_coordinate_space {S : Space → ℝ × Space →L[ℝ] ℝ × Space} {T : Set Space}
    (hS : ContDiffOn ℝ ∞ S T) (hS2 : ∀ x ∈ T, ∀ v, S x (S x v) = -v) {f : ℂ → ℝ × Space}
    {O : Set ℂ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hfT : ∀ ζ ∈ O, (f ζ).2 ∈ T)
    (hi : ∀ ζ ∈ O, Injective (fderiv ℝ f ζ))
    (hc : ∀ ζ ∈ O, ∀ v, ∃ v', S (f ζ).2 (fderiv ℝ f ζ v) = fderiv ℝ f ζ v') {a : ℂ}
    (ha : a ∈ O) :
    ∃ b : ℂ → ℂ, ContDiffOn ℝ ∞ b (ball 0 1) ∧ MapsTo b (ball 0 1) O ∧ InjOn b (ball 0 1) ∧
      b 0 = a ∧ map b (𝓝 0) = 𝓝 a ∧ ∀ ζ ∈ ball (0 : ℂ) 1, fderiv ℝ b ζ ≠ 0 ∧ ∀ v,
        fderiv ℝ f (b ζ) (fderiv ℝ b ζ (I * v)) =
          S (f (b ζ)).2 (fderiv ℝ f (b ζ) (fderiv ℝ b ζ v)) :=
  exists_coordinate_prod hS hS2 hO hf hfT hi hc ha

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space}

set_option maxHeartbeats 1000000 in
/-- The structure in a chart is smooth. -/
private theorem contDiffOn_chartStructure (hX : IsInvariantStructure X) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target :=
  hX.contDiffOn x₀

/-- Changes of charts are injective on tangent spaces. -/
private theorem injective_lineChange {x x₀ : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) :
    Injective (lineChange x x₀ x) :=
  HasLeftInverse.injective ⟨lineChange x₀ x x, fun v => DFunLike.congr_fun
    (lineChange_comp (mem_extChartAt_source x) hx) v⟩

/-- The structure in a chart, at a point of the manifold. -/
private theorem chartStructure_lineChange {x x₀ : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
    (v : ℝ × Space) : chartStructure X x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x v) =
      lineChange x x₀ x (X x v) := by
  have h := (extChartAt (𝓡 3) x₀).left_inv hx
  have h1 : lineChange x₀ x x (lineChange x x₀ x v) = v :=
    DFunLike.congr_fun (lineChange_comp (mem_extChartAt_source x) hx) v
  unfold chartStructure
  rw [h]
  exact congrArg (fun u => lineChange x x₀ x (X x u)) h1

/-- An invariant structure is a complex structure. -/
private theorem structure_sq (hX : IsInvariantStructure X) :
    ∀ (x : M) (v : ℝ × Space), X x (X x v) = -v := by
  cases hX
  intro x v
  simp only [*]

/-- The structure in a chart is a complex structure, at a point of the manifold. -/
private theorem chartStructure_sq_extChartAt (hX : IsInvariantStructure X) {x x₀ : M}
    (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (v : ℝ × Space) :
    chartStructure X x₀ (extChartAt (𝓡 3) x₀ x)
      (chartStructure X x₀ (extChartAt (𝓡 3) x₀ x) v) = -v := by
  obtain ⟨u, rfl⟩ : ∃ u, lineChange x x₀ x u = v := ⟨lineChange x₀ x x v,
    DFunLike.congr_fun (lineChange_comp hx (mem_extChartAt_source x)) v⟩
  rw [chartStructure_lineChange hx, chartStructure_lineChange hx, structure_sq hX, map_neg]

/-- The structure in a chart is a complex structure. -/
private theorem chartStructure_sq (hX : IsInvariantStructure X) (x₀ : M) :
    ∀ y ∈ (extChartAt (𝓡 3) x₀).target, ∀ v : ℝ × Space,
      chartStructure X x₀ y (chartStructure X x₀ y v) = -v := fun y hy v => by
  have h := chartStructure_sq_extChartAt hX ((extChartAt (𝓡 3) x₀).map_target hy) v
  rwa [(extChartAt (𝓡 3) x₀).right_inv hy] at h

/-- The structure in a chart, at a point of the surface. -/
private theorem chartStructure_inCharts {w : Parametrisation M} {z : w.Domain} {x₀ : M} {ζ : ℂ}
    (hx : (w.map ((chartAt ℂ z).symm ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source) (v : ℝ × Space) :
    chartStructure X x₀ (w.inCharts z x₀ ζ).2
      (lineChange (w.map ((chartAt ℂ z).symm ζ)).2 x₀ (w.map ((chartAt ℂ z).symm ζ)).2 v) =
        lineChange (w.map ((chartAt ℂ z).symm ζ)).2 x₀ (w.map ((chartAt ℂ z).symm ζ)).2
          (X (w.map ((chartAt ℂ z).symm ζ)).2 v) :=
  chartStructure_lineChange hx v

/-- The surface is smooth at each point of its interior. -/
private theorem contMDiffAt_map {w : Parametrisation M} [T1Space w.Domain]
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior) {y : w.Domain}
    (hy : y ∈ w.interior) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map y := by
  have hwo : IsOpen w.interior := w.punctures.finite_toSet.isClosed.isOpen_compl
  exact hw.contMDiffAt (hwo.mem_nhds hy)

/-- A part of the plane on which the surface lies in charts. -/
private theorem exists_subset_chartDomain {w : Parametrisation M} [T1Space w.Domain]
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior) {z : w.Domain}
    (hz : z ∈ w.interior) {O : Set w.Domain} (hO : O ∈ 𝓝 z) :
    ∃ V ⊆ w.chartDomain z (w.map z).2 ∩ (chartAt ℂ z).symm ⁻¹' O,
      IsOpen V ∧ chartAt ℂ z z ∈ V := by
  let e := chartAt ℂ z
  let x₀ := (w.map z).2
  have hwo : IsOpen w.interior := w.punctures.finite_toSet.isClosed.isOpen_compl
  refine mem_nhds_iff.1 ?_
  have h1 : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    have h1 := e.continuousAt_symm (mem_chart_target ℂ z)
    rwa [ContinuousAt, e.left_inv (mem_chart_source ℂ z)] at h1
  have h2 : Tendsto (fun ζ => (w.map (e.symm ζ)).2) (𝓝 (e z)) (𝓝 x₀) :=
    (continuous_snd.continuousAt.comp (contMDiffAt_map hw hz).continuousAt).tendsto.comp h1
  filter_upwards [e.open_target.mem_nhds (mem_chart_target ℂ z), h1 (hwo.mem_nhds hz), h1 hO,
    h2 (extChartAt_source_mem_nhds (I := 𝓡 3) x₀)] with ζ h3 h4 h5 h6
  exact ⟨⟨h3, h4, h6⟩, h5⟩

/-- The surface is smooth in charts. -/
private theorem contDiffOn_inCharts {w : Parametrisation M}
    [T1Space w.Domain] [IsManifold 𝓘(ℂ) ω w.Domain]
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior) (z : w.Domain) (x₀ : M) :
    ContDiffOn ℝ ∞ (w.inCharts z x₀) (w.chartDomain z x₀) := fun ζ hζ => by
  let e := chartAt ℂ z
  have hea {ζ : ℂ} (hζ : ζ ∈ e.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm ζ :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z)).contMDiffAt
      (e.open_target.mem_nhds hζ)
  obtain ⟨h1, h2, h3⟩ := hζ
  have h4 := (contMDiffAt_map hw h2).comp ζ (hea h1)
  have h5 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun ζ => extChartAt (𝓡 3) x₀ (w.map (e.symm ζ)).2) ζ :=
    (contMDiffAt_extChartAt' (by simpa using h3)).comp ζ (contMDiffAt_snd.comp ζ h4)
  exact ((contMDiffAt_fst.comp ζ h4).contDiffAt.prodMk h5.contDiffAt).contDiffWithinAt

/-- The derivative of a surface in charts. -/
private theorem exists_fderiv_eq (w : Parametrisation M) [T1Space w.Domain]
    [IsManifold 𝓘(ℂ) ω w.Domain] (z : w.Domain) (x₀ : M) (ζ : ℂ) (h1 : ζ ∈ (chartAt ℂ z).target)
    (h2 : (w.map ((chartAt ℂ z).symm ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source)
    (h3 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w.map ((chartAt ℂ z).symm ζ)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ h, fderiv ℝ (w.inCharts z x₀) ζ h =
      lineChange (w.map ((chartAt ℂ z).symm ζ)).2 x₀ (w.map ((chartAt ℂ z).symm ζ)).2
        (curveDeriv w ((chartAt ℂ z).symm ζ) (d * h)) :=
  Parametrisation.exists_fderiv_inCharts h1 h2 h3

/-- The derivative of a surface in charts, at a point of the domain of the charts. -/
private theorem exists_fderiv_of_mem {w : Parametrisation M} [T1Space w.Domain]
    [IsManifold 𝓘(ℂ) ω w.Domain]
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior) {z : w.Domain} {x₀ : M}
    {ζ : ℂ} (hζ : ζ ∈ w.chartDomain z x₀) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ h, fderiv ℝ (w.inCharts z x₀) ζ h =
      lineChange (w.map ((chartAt ℂ z).symm ζ)).2 x₀ (w.map ((chartAt ℂ z).symm ζ)).2
        (curveDeriv w ((chartAt ℂ z).symm ζ) (d * h)) := by
  obtain ⟨h1, h2, h3⟩ := hζ
  exact exists_fderiv_eq w z x₀ ζ h1 h3 ((contMDiffAt_map hw h2).mdifferentiableAt (by simp))

set_option maxHeartbeats 1000000 in
/-- The surface is immersed in charts. -/
private theorem injective_fderiv_inCharts {w : Parametrisation M} [T1Space w.Domain]
    [IsManifold 𝓘(ℂ) ω w.Domain]
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior)
    (hi : ∀ z ∈ w.interior, Injective (curveDeriv w z)) {z : w.Domain} {x₀ : M}
    {ζ : ℂ} (hζ : ζ ∈ w.chartDomain z x₀) : Injective (fderiv ℝ (w.inCharts z x₀) ζ) := by
  obtain ⟨d, hd0, hd⟩ := exists_fderiv_of_mem hw hζ
  intro v v' h
  have h1 := injective_lineChange hζ.2.2 ((hd v).symm.trans (h.trans (hd v')))
  exact mul_left_cancel₀ hd0 (hi ((chartAt ℂ z).symm ζ) hζ.2.1 h1)

set_option maxHeartbeats 1000000 in
/-- The tangent planes are complex in charts. -/
private theorem exists_chartStructure_fderiv {w : Parametrisation M} [T1Space w.Domain]
    [IsManifold 𝓘(ℂ) ω w.Domain]
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior)
    (hc : HasComplexPlanes X w) {z : w.Domain} {x₀ : M} {ζ : ℂ} (hζ : ζ ∈ w.chartDomain z x₀)
    (v : ℂ) : ∃ v', chartStructure X x₀ (w.inCharts z x₀ ζ).2
      (fderiv ℝ (w.inCharts z x₀) ζ v) = fderiv ℝ (w.inCharts z x₀) ζ v' := by
  obtain ⟨d, hd0, hd⟩ := exists_fderiv_of_mem hw hζ
  obtain ⟨v', hv'⟩ := hc ((chartAt ℂ z).symm ζ) hζ.2.1 (d * v)
  refine ⟨d⁻¹ * v', ?_⟩
  rw [hd v, hd (d⁻¹ * v'), mul_inv_cancel_left₀ hd0, ← hv']
  exact chartStructure_inCharts hζ.2.2 _

set_option maxHeartbeats 1000000 in
/-- Holomorphic coordinates for the surface in charts. -/
private theorem exists_coordinate_inCharts (hX : IsInvariantStructure X) {w : Parametrisation M}
    [T1Space w.Domain] [IsManifold 𝓘(ℂ) ω w.Domain]
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior)
    (hi : ∀ z ∈ w.interior, Injective (curveDeriv w z)) (hc : HasComplexPlanes X w) {z : w.Domain}
    {x₀ : M} {V : Set ℂ} (hV : V ⊆ w.chartDomain z x₀) (hVo : IsOpen V) {a : ℂ} (ha : a ∈ V) :
    ∃ b : ℂ → ℂ, ContDiffOn ℝ ∞ b (ball 0 1) ∧ MapsTo b (ball 0 1) V ∧ InjOn b (ball 0 1) ∧
      b 0 = a ∧ map b (𝓝 0) = 𝓝 a ∧ ∀ ζ ∈ ball (0 : ℂ) 1, fderiv ℝ b ζ ≠ 0 ∧ ∀ v,
        fderiv ℝ (w.inCharts z x₀) (b ζ) (fderiv ℝ b ζ (I * v)) =
          chartStructure X x₀ (w.inCharts z x₀ (b ζ)).2
            (fderiv ℝ (w.inCharts z x₀) (b ζ) (fderiv ℝ b ζ v)) :=
  exists_coordinate_space (S := chartStructure X x₀) (T := (extChartAt (𝓡 3) x₀).target)
    (f := w.inCharts z x₀) (contDiffOn_chartStructure hX x₀) (chartStructure_sq hX x₀) hVo
    ((contDiffOn_inCharts hw z x₀).mono hV)
    (fun _ hζ => (Parametrisation.mapsTo_inCharts z x₀ (hV hζ)).2)
    (fun _ hζ => injective_fderiv_inCharts hw hi (hV hζ))
    (fun _ hζ v => exists_chartStructure_fderiv hw hc (hV hζ) v) ha

/-- The derivative of a map of the plane in a chart of the three-manifold. -/
private theorem exists_fderiv_planeMap {φ : ℂ → ℝ × M} {x₀ : M} {ζ : ℂ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ ζ)
    (hx : (φ ζ).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ v, fderiv ℝ (fun ζ => ((φ ζ).1, extChartAt (𝓡 3) x₀ (φ ζ).2)) ζ v =
      lineChange (φ ζ).2 x₀ (φ ζ).2 (curveDeriv (planeMap ∅ φ) ζ (d * v)) := by
  have : T1Space (planeMap ∅ φ).Domain := (inferInstance : T1Space ℂ)
  have : IsManifold 𝓘(ℂ) ω (planeMap ∅ φ).Domain := (inferInstance : IsManifold 𝓘(ℂ) ω ℂ)
  exact exists_fderiv_eq (planeMap ∅ φ) ζ x₀ ζ (mem_univ ζ) hx hφ

/-- The derivative of a disc in the surface, in the chart of the three-manifold. -/
private theorem exists_lineChange_curveDeriv {w : Parametrisation M} {z : w.Domain} {x₀ : M}
    {b : ℂ → ℂ} {ζ : ℂ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (w.map ∘ (chartAt ℂ z).symm ∘ b) ζ)
    (hx : (w.map ((chartAt ℂ z).symm (b ζ))).2 ∈ (extChartAt (𝓡 3) x₀).source)
    (hf : DifferentiableAt ℝ (w.inCharts z x₀) (b ζ)) (hb : DifferentiableAt ℝ b ζ) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ v,
      lineChange (w.map ((chartAt ℂ z).symm (b ζ))).2 x₀ (w.map ((chartAt ℂ z).symm (b ζ))).2
        (curveDeriv (planeMap ∅ (w.map ∘ (chartAt ℂ z).symm ∘ b)) ζ (d * v)) =
          fderiv ℝ (w.inCharts z x₀) (b ζ) (fderiv ℝ b ζ v) := by
  obtain ⟨d, hd0, hd⟩ := exists_fderiv_planeMap (x₀ := x₀) hφ hx
  refine ⟨d, hd0, fun v => (hd v).symm.trans ?_⟩
  have h2 : HasFDerivAt (fun ζ => (((w.map ∘ (chartAt ℂ z).symm ∘ b) ζ).1,
      extChartAt (𝓡 3) x₀ ((w.map ∘ (chartAt ℂ z).symm ∘ b) ζ).2)) _ ζ :=
    hf.hasFDerivAt.comp ζ hb.hasFDerivAt
  exact DFunLike.congr_fun h2.fderiv v

set_option maxHeartbeats 1000000 in
/-- **Discs in an immersed surface** with complex tangent planes. -/
theorem HasComplexPlanes.exists_disc (hX : IsInvariantStructure X) {w : Parametrisation M}
    [T1Space w.Domain] [IsManifold 𝓘(ℂ) ω w.Domain]
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior)
    (hi : ∀ z ∈ w.interior, Injective (curveDeriv w z)) (hc : HasComplexPlanes X w) {z : w.Domain}
    (hz : z ∈ w.interior) {O : Set w.Domain} (hO : O ∈ 𝓝 z) :
    ∃ b : ℂ → w.Domain, b 0 = z ∧ map b (𝓝 0) = 𝓝 z ∧ ContinuousOn b (ball 0 1) ∧
      MapsTo b (ball 0 1) O ∧ InjOn b (ball 0 1) ∧ IsHolomorphicMap X (ball 0 1) (w.map ∘ b) ∧
        ∀ ζ ∈ ball (0 : ℂ) 1, curveDeriv (planeMap ∅ (w.map ∘ b)) ζ ≠ 0 := by
  obtain ⟨V, hV, hVo, haV⟩ := exists_subset_chartDomain hw hz hO
  generalize (w.map z).2 = x₀ at hV
  let e := chartAt ℂ z
  have hea {ζ : ℂ} (hζ : ζ ∈ e.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm ζ :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z)).contMDiffAt
      (e.open_target.mem_nhds hζ)
  have hxs {ζ : ℂ} (hζ : ζ ∈ V) : (w.map (e.symm ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source :=
    (hV hζ).1.2.2
  have hfi : ∀ ζ ∈ V, Injective (fderiv ℝ (w.inCharts z x₀) ζ) := fun ζ hζ =>
    injective_fderiv_inCharts hw hi (hV hζ).1
  obtain ⟨b, hb, hbV, hbi, hb0, hbm, hbJ⟩ := exists_coordinate_inCharts hX hw hi hc
    (fun ζ hζ => (hV hζ).1) hVo haV
  have hbt {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : b ζ ∈ e.target := (hV (hbV hζ)).1.1
  have hφ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (w.map ∘ e.symm ∘ b) (ball 0 1) :=
    fun ζ hζ => ((contMDiffAt_map hw (hV (hbV hζ)).1.2.1).comp ζ ((hea (hbt hζ)).comp ζ
      (hb.contDiffAt (isOpen_ball.mem_nhds hζ)).contMDiffAt)).contMDiffWithinAt
  -- the derivative in the chart of the three-manifold
  have hdφ {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : ∃ d : ℂ, d ≠ 0 ∧ ∀ v,
      lineChange (w.map (e.symm (b ζ))).2 x₀ (w.map (e.symm (b ζ))).2
        (curveDeriv (planeMap ∅ (w.map ∘ e.symm ∘ b)) ζ (d * v)) =
          fderiv ℝ (w.inCharts z x₀) (b ζ) (fderiv ℝ b ζ v) :=
    exists_lineChange_curveDeriv
      ((hφ.contMDiffAt (isOpen_ball.mem_nhds hζ)).mdifferentiableAt (by simp)) (hxs (hbV hζ))
      ((((contDiffOn_inCharts hw z x₀).mono fun ζ hζ => (hV hζ).1).differentiableOn
        (by simp)).differentiableAt (hVo.mem_nhds (hbV hζ)))
      ((hb.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hζ))
  refine ⟨e.symm ∘ b, ?_, ?_, fun ζ hζ => ?_, fun ζ hζ => (hV (hbV hζ)).2, fun ζ hζ ζ' hζ' h =>
    hbi hζ hζ' (e.symm.injOn (hbt hζ) (hbt hζ') h), ⟨hφ, fun ζ hζ v => ?_⟩, fun ζ hζ h => ?_⟩
  · rw [comp_apply, hb0, e.left_inv (mem_chart_source ℂ z)]
  · rw [← map_map, hbm, e.symm.map_nhds_eq (mem_chart_target ℂ z),
      e.left_inv (mem_chart_source ℂ z)]
  · exact ((hea (hbt hζ)).continuousAt.comp
      (hb.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ))).continuousWithinAt
  · obtain ⟨d, hd0, hd⟩ := hdφ hζ
    obtain ⟨u, rfl⟩ : ∃ u : ℂ, v = d * u := ⟨d⁻¹ * v, (mul_inv_cancel_left₀ hd0 v).symm⟩
    refine injective_lineChange (hxs (hbV hζ)) ?_
    rw [mul_left_comm I d u, hd, (hbJ ζ hζ).2, ← hd]
    exact chartStructure_inCharts (hxs (hbV hζ)) _
  · obtain ⟨d, hd0, hd⟩ := hdφ hζ
    refine (hbJ ζ hζ).1 (ContinuousLinearMap.ext fun v => hfi _ (hbV hζ) ?_)
    rw [← hd, h]
    simp

end EmbeddedContact
