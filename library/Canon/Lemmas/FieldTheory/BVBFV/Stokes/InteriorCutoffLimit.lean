/-
The limit of the cutoff integral at a cluster in the interior, in straight coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterDomination
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorCutoffPointwise

/-!
# The limit of the cutoff integral at a cluster in the interior

Near a configuration at which a cluster of bulk points meets alone off the boundary the contracted
coefficients of the cutoff's differential against the factors are dominated by one integrable
function, and their integrals tend to the integrals of the weighted densities of the face on the
two slices, with the signs of the coordinates on these.

* `BVBFV.scaledInteriorCutoff_support`: the support.
* `BVBFV.exists_scaledInteriorCutoff_bound`: the domination.
* `BVBFV.tendsto_integral_interiorCutoff`: the limit.
-/

open Filter Function MeasureTheory Module Set Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace BVBFV

variable {n k m j kOut : ℕ} {σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k} {P : PolarisedManifold n}
  {x₀ : Fin k → P.M} {y₀ : Fin m → P.N} {G : GaugeData n P.M P.N}
  {S : List (PointFactor n k m P.M P.N)} {f : (Fin k → P.M) × (Fin m → P.N) → ℝ} {r : ℕ}
  {g : ConfigurationVector n k m → Fin r → ℝ} {δ δ' c : ℝ}

/-- **The support** of the contracted coefficient. -/
theorem scaledInteriorCutoff_support (hC : IsInteriorClusterChart σ P x₀ y₀ g δ c) (hδ' : δ' ≤ δ)
    (hf : ∀ v ∈ straightRegion P x₀ y₀, f (straightBulk P x₀ v, straightBoundary P y₀ v) ≠ 0 →
      v ∈ ball (straightBase P x₀ y₀) δ')
    {t : ℝ} (ht : 0 < t) {v : ConfigurationVector n k m}
    (h : scaledInteriorCutoff σ P x₀ y₀ G S f g δ t v ≠ 0) :
    interiorScaling σ t v ∈ straightInterior P x₀ y₀ ∧
      interiorScaling σ t v ∈ ball (straightBase P x₀ y₀) δ' ∧
      ‖(interiorModelCoordinates σ v).2‖ ≤ 2 / c := by
  have hmem : v ∈ interiorScaling σ t ⁻¹' straightInterior P x₀ y₀ := mem_of_indicator_ne_zero h
  rw [scaledInteriorCutoff, indicator_of_mem hmem, cutoffCoefficient] at h
  have hball := hf _ hmem.1.1 (left_ne_zero_of_mul h)
  refine ⟨hmem, hball, ?_⟩
  set w := interiorScaling σ t v
  have hsum : (∑ i, g w i ^ 2) / t ^ 2 ≤ 2 := by
    by_contra hlt
    refine right_ne_zero_of_mul h ?_
    rw [cutoffDifferential_eq_zero (not_le.1 hlt)]
    refine wedgeValue_eq_zero_of_mem (q := 1) ?_ _
    rw [show ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ (0 : Fin 1)
        (0 : ConfigurationVector n k m →L[ℝ] ℝ) = 0 by ext; simp]
    exact List.mem_cons_self ..
  have hg : ‖g w‖ ≤ 2 * t := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 := Finset.single_le_sum (f := fun i => g w i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)
    rw [div_le_iff₀ (by positivity)] at hsum
    nlinarith [sq_nonneg t]
  have hlow := (hC.lower w (mem_straightHalfBall (ball_subset_ball hδ' hball) hmem.2)).trans hg
  rw [interiorModelCoordinates_scaling, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hlow
  rw [le_div_iff₀ hC.const_pos]
  exact le_of_mul_le_mul_left (by linarith) ht

/-- **Domination.** At small scales the contracted coefficients are bounded by one integrable
function. -/
theorem exists_scaledInteriorCutoff_bound (hC : IsInteriorClusterChart σ P x₀ y₀ g δ c)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ i ∈ S, i.IsRegular) (hδ' : δ' ≤ δ)
    (hδ'S : δ' * (‖interiorScaling (n := n) (m := m) σ 0‖ + 1) ≤ δ)
    (hf : ∀ v ∈ straightRegion P x₀ y₀, f (straightBulk P x₀ v, straightBoundary P y₀ v) ≠ 0 →
      v ∈ ball (straightBase P x₀ y₀) δ')
    {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) :
    ∃ (t₀ : ℝ) (bound : ConfigurationVector n k m → ℝ), 0 < t₀ ∧ Integrable bound ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ v,
        |scaledInteriorCutoff σ P x₀ y₀ G S f g δ t v| ≤ bound v := by
  set base := straightBase P x₀ y₀
  obtain ⟨t₀, gd, ht₀, hgd, hdom⟩ := exists_interiorScaling_bound (G := G) (S := S) heta
    hC.generic (isCompact_halfBall _ _) hC.subset hC.apart hS hC.pos (2 / c)
  let N₁ : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ConfigurationVector n k m :=
    (interiorModelMap σ 1).comp (ContinuousLinearMap.inr ℝ _ _)
  set R := ‖base‖ + δ + ‖N₁‖ * (2 / c)
  obtain ⟨K, hK0, hK⟩ := exists_cutoffDifferential_contraction_bound
    (S₀ := interiorScaling (n := n) (m := m) σ 0) (convex_halfBall _ _) (isCompact_halfBall _ _)
    hC.interior_nonempty hC.smooth R
  refine ⟨t₀, (closedBall (0 : ConfigurationVector n k m) R).indicator
    fun v => |Mf| * K * |gd v|, ht₀, (integrable_indicator_iff measurableSet_closedBall).2
      (Integrable.const_mul (hgd _ isBounded_closedBall).abs _), fun t ht htt v => ?_⟩
  by_cases h : scaledInteriorCutoff σ P x₀ y₀ G S f g δ t v = 0
  · rw [h, abs_zero]
    exact indicator_nonneg (fun v _ => by positivity) v
  obtain ⟨hI, hball, hs⟩ := scaledInteriorCutoff_support hC hδ' hf ht h
  set w := interiorScaling σ t v
  have hw0 : interiorScaling σ 0 w = interiorScaling σ 0 v := by
    refine (LeftInverse.injective (interiorModelMap_coordinates σ)) ?_
    simp only [w, interiorModelCoordinates_scaling, zero_smul]
  have h0ball : interiorScaling σ 0 v ∈ ball base δ := by
    rw [mem_ball, dist_eq_norm, ← hw0]
    nth_rewrite 1 [show base = interiorScaling σ 0 base from
      (interiorScaling_straightBase σ hC.generic.1 0).symm]
    rw [← map_sub]
    refine lt_of_le_of_lt ((interiorScaling σ 0).le_opNorm _) ?_
    rw [← dist_eq_norm]
    have hd : dist w base < δ' := hball
    nlinarith [norm_nonneg (interiorScaling (n := n) (m := m) σ 0),
      dist_nonneg (x := w) (y := base)]
  have hv0 : interiorScaling σ 0 v = interiorModelMap σ 0 ((interiorModelCoordinates σ v).1, 0) :=
    interiorModelMap_zero _ _
  have hpos0 : ∀ i, 0 < (interiorScaling σ 0 v).1 i 0 := by
    rw [hv0]
    exact interiorModelMap_zero_pos (t := t) (s := (interiorModelCoordinates σ v).2) hI.2
  have hv : ‖v‖ ≤ R := by
    have e : v = interiorScaling σ 0 v + N₁ (interiorModelCoordinates σ v).2 := by
      conv_lhs => rw [← interiorModelMap_coordinates σ v,
        ← Prod.mk.eta (p := interiorModelCoordinates σ v), interiorModelMap_eq_add, one_smul]
      rw [hv0]
      rfl
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_le_norm_add_norm_sub' _ base).trans
        (add_le_add le_rfl ((dist_eq_norm _ base).symm.le.trans h0ball.le))
    · exact (N₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  rw [indicator_of_mem (mem_closedBall_zero_iff.2 hv), scaledInteriorCutoff,
    indicator_of_mem (show v ∈ interiorScaling σ t ⁻¹' straightInterior P x₀ y₀ from hI),
    cutoffCoefficient, abs_mul, mul_assoc]
  refine mul_le_mul ((hMf _).trans (le_abs_self _)) ?_ (abs_nonneg _) (abs_nonneg _)
  have hwB : w ∈ straightHalfBall P x₀ y₀ δ :=
    mem_straightHalfBall (ball_subset_ball hδ' hball) hI.2
  have hfoot : δ ≤ configurationPosition (Sum.inl (σ (Sum.inl 0))) v 0 := by
    have h1 := abs_le.1 ((Real.norm_eq_abs _).symm.le.trans
      ((PiLp.norm_apply_le ((w - base).1 (σ (Sum.inl 0))) 0).trans
        ((norm_le_pi_norm (w - base).1 _).trans ((norm_fst_le (w - base)).trans
          ((dist_eq_norm w base).symm.le.trans (hball.le.trans hδ'))))))
    have h2 : w.1 (σ (Sum.inl 0)) = v.1 (σ (Sum.inl 0)) := by
      simp [w, interiorScaling, interiorModelMap_fst_inl, interiorModelBulk,
        interiorModelCoordinates, configurationPosition_inl]
    simp only [Prod.fst_sub, Pi.sub_apply, PiLp.sub_apply] at h1
    rw [configurationPosition_inl, ← h2]
    linarith [h1.1, hC.height]
  refine (hdom t ht htt v hwB hI hs hfoot _ K hK0 fun ξ => ?_).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hK0)
  rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rw [interiorScaling_eq_contraction σ t]
  refine hK t ht v hv ?_ (mem_straightHalfBall h0ball hpos0)
    (hC.fderivWithin_collapsed h0ball hpos0) ξ
  rw [← interiorScaling_eq_contraction σ t]
  exact hwB

/-- **The limit of the cutoff integral** at a cluster in the interior, in straight coordinates. -/
theorem tendsto_integral_interiorCutoff (hC : IsInteriorClusterChart σ P x₀ y₀ g δ c)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ i ∈ S, i.IsRegular)
    (hdeg : (S.map PointFactor.degree).sum + 1 = k * (n + 1) + m * n) (hf : Continuous f)
    (hδ' : δ' < δ) (hδ'S : δ' * (‖interiorScaling (n := n) (m := m) σ 0‖ + 1) ≤ δ)
    (hfsupp : ∀ v ∈ straightRegion P x₀ y₀,
      f (straightBulk P x₀ v, straightBoundary P y₀ v) ≠ 0 →
        v ∈ ball (straightBase P x₀ y₀) δ')
    {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf)
    (hint : ∀ ε : ℝ, 0 < ε → IntegrableOn
      (fun v => cutoffCoefficient P x₀ y₀ G S f g δ ε v (configurationBasis n k m))
      (straightInterior P x₀ y₀)) :
    (∀ ε : ℝ, |ε| = 1 → Integrable (interiorFaceWeight σ P x₀ y₀ G S f δ ε)) ∧
      Tendsto (fun ε => ∫ v in straightInterior P x₀ y₀,
          cutoffCoefficient P x₀ y₀ G S f g δ ε v (configurationBasis n k m)) (𝓝[>] 0)
        (𝓝 (interiorPolarSign n m σ 1 * (∫ z, interiorFaceWeight σ P x₀ y₀ G S f δ 1 z) +
          interiorPolarSign n m σ (-1) * ∫ z, interiorFaceWeight σ P x₀ y₀ G S f δ (-1) z)) := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  obtain ⟨t₀, bound, ht₀, hbound, hdom⟩ :=
    exists_scaledInteriorCutoff_bound hC heta hS hδ'.le hδ'S hfsupp hMf
  set I := straightInterior P x₀ y₀
  have hIm : MeasurableSet I := isOpen_straightInterior.measurableSet
  set H := scaledInteriorCutoff σ P x₀ y₀ G S f g δ
  have hΩ : ∀ ε v, ∃ ζ : ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℝ,
      ∀ w, cutoffCoefficient P x₀ y₀ G S f g δ ε v w = ζ w := fun ε v => by
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (V := ConfigurationVector n k m)
      (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ (0 : Fin 1)
        (cutoffDifferential g (straightHalfBall P x₀ y₀ δ) ε v)⟩ :: straightList x₀ y₀ G S v)
      (k * (n + 1) + m * n)
    exact ⟨f (straightBulk P x₀ v, straightBoundary P y₀ v) • Ω, fun w => by
      simp [cutoffCoefficient, hΩ]⟩
  have hdet : ∀ t : ℝ, 0 < t → 0 < (interiorScaling (n := n) (m := m) σ t).det := fun t ht => by
    rw [interiorScaling_eq_contraction σ t]
    exact det_clusterContraction_pos (interiorScaling_zero_idem σ) ht
  have hH : ∀ t : ℝ, 0 < t → Integrable (H t) ∧
      ∫ v in I, cutoffCoefficient P x₀ y₀ G S f g δ t v (configurationBasis n k m) =
        ∫ v, H t v := by
    intro t ht
    have hTm : MeasurableSet (interiorScaling σ t ⁻¹' I) :=
      (interiorScaling σ t).continuous.measurable hIm
    exact ⟨(integrable_indicator_iff hTm).2 (integrableOn_scaling volume
        (configurationBasis n k m) _ (hdet t ht) _ (hΩ t) hIm (hint t ht)),
      (setIntegral_scaling volume (configurationBasis n k m) _ (hdet t ht) _ (hΩ t) hIm).trans
        (integral_indicator hTm).symm⟩
  let U : ℝ → Set (ConfigurationVector n k m) :=
    fun ε => {v | 0 < ε * (interiorModelCoordinates σ v).2 0 0}
  let ℓ : ConfigurationVector n k m →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (j + 1) => EuclideanSpace ℝ (Fin (n + 1))) 0).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (interiorModelCoordinates σ)))
  have hℓ : ∀ v, ℓ v = (interiorModelCoordinates σ v).2 0 0 := fun _ => rfl
  have hU : ∀ ε, MeasurableSet (U ε) := fun ε =>
    measurableSet_lt measurable_const (ℓ.continuous.measurable.const_mul ε)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ t₀ :=
    (eventually_mem_nhdsWithin.mono fun t ht => mem_Ioi.1 ht).and
      (nhdsWithin_le_nhds (eventually_le_nhds ht₀))
  have key : ∀ ε : ℝ, |ε| = 1 → Integrable (interiorFaceWeight σ P x₀ y₀ G S f δ ε) ∧
      Tendsto (fun t => ∫ v, (U ε).indicator (H t) v) (𝓝[>] 0)
        (𝓝 (interiorPolarSign n m σ ε * ∫ z, interiorFaceWeight σ P x₀ y₀ G S f δ ε z)) := by
    intro ε hε
    have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
    have himg := image_interiorPolarMap (n := n) (m := m) σ hεε
    refine tendsto_integral_polar (L := interiorPolarMap σ ε) (h := interiorPolar_card σ)
      (s := interiorPolarSign n m σ ε) (abs_interiorPolarSign σ hε) (det_interiorPolarFrame σ ε)
      hbound (hev.mono fun t ht => ((hH t ht.1).1.indicator (hU ε)).aestronglyMeasurable)
      (hev.mono fun t ht v => ?_) (q := interiorSlopeRate σ P x₀ y₀ g δ ε)
      (fun h => by simpa [h] using interiorPolarSign_mul_self (n := n) (m := m) (σ := σ) hε)
      (fun x hx => hC.slopeRate_pos (fun h => by simp [h] at hε) (mem_of_indicator_ne_zero hx))
      (fun v hv => ?_) fun z hz0 => ?_
    · by_cases hv : v ∈ U ε
      · rw [indicator_of_mem hv]; exact hdom t ht.1 ht.2 v
      · rw [indicator_of_notMem hv, abs_zero]
        exact (abs_nonneg _).trans (hdom t ht.1 ht.2 v)
    · rw [himg] at hv
      simp only [indicator_of_notMem (show v ∉ U ε from hv), tendsto_const_nhds_iff]
    · have hmem : interiorPolarMap σ ε (polarScale z) ∈ U ε :=
        himg.le (mem_image_of_mem _ hz0)
      simp only [indicator_of_mem hmem]
      by_cases hz : z.2 ∈ interiorFaceDomain σ P x₀ y₀ δ ε
      · exact tendsto_scaledInteriorCutoff hC heta hS hdeg hf hε hz0 hz
      · rw [interiorFaceWeight, indicator_of_notMem hz, mul_zero, mul_zero]
        simpa using (tendsto_scaledInteriorCutoff_zero (G := G) (S := S) hC hδ' hfsupp hz).const_mul
          (z.1 ^ (j * (n + 1) + 1 * n))
  obtain ⟨hW1, hT1⟩ := key 1 (by simp)
  obtain ⟨hW2, hT2⟩ := key (-1) (by simp)
  refine ⟨fun ε hε => (key ε hε).1, (hT1.add hT2).congr' ?_⟩
  have hne : LinearMap.ker ℓ.toLinearMap ≠ ⊤ := fun h => by
    have h1 : ℓ (interiorModelMap σ 1 (0, fun _ => EuclideanSpace.single 0 1)) = 0 :=
      LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) _
    rw [hℓ, interiorModelCoordinates_modelMap] at h1
    simp at h1
  have hnull : ∀ᵐ v : ConfigurationVector n k m, ℓ v ≠ 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.addHaar_submodule (volume : Measure (ConfigurationVector n k m)) _ hne)] with v hv
    exact hv
  filter_upwards [hev] with t ht
  rw [← integral_add ((hH t ht.1).1.indicator (hU 1)) ((hH t ht.1).1.indicator (hU (-1))),
    (hH t ht.1).2]
  refine integral_congr_ae ?_
  filter_upwards [hnull] with v hv
  rw [hℓ] at hv
  rcases lt_or_gt_of_ne hv with h | h
  · rw [indicator_of_notMem (show v ∉ U 1 by simp [U, h.le]),
      indicator_of_mem (show v ∈ U (-1) by simp [U, h]), zero_add]
  · rw [indicator_of_mem (show v ∈ U 1 by simp [U, h]),
      indicator_of_notMem (show v ∉ U (-1) by simp [U, h.le]), add_zero]

end BVBFV
