/-
The weighted areas of maps that tend to a map converge.
-/
import Canon.Lemmas.BareCurves.AreaLimit.Approach
import Canon.Lemmas.BareCurves.AreaLimit.EmbeddedOff
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# The weighted areas of maps that tend to a map

## Main definition

* `BareCurves.HasBoundedEnergy`: maps of bounded area whose energies are bounded off finitely many
  points.

## Main results

* `BareCurves.IsApproach.exists_tendsto`: the weighted areas of such maps converge.
-/

open Filter Function Manifold MeasureTheory Metric Module Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Functions on a surface are close to smooth functions in a chart. -/
theorem exists_abs_chartFunction_sub_le {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {p : S} {N : Set S} {ρ : ℝ} (hρ : 0 < ρ)
    (hN : ball (extChartAt (𝓡∂ 2) p p) ρ ⊆ chartPart p N) {f : S → ℝ} (hf : Continuous f)
    (hfp : ∀ q, f q ≠ 0 → q ∈ (extChartAt (𝓡∂ 2) p).source ∧
      extChartAt (𝓡∂ 2) p q ∈ ball (extChartAt (𝓡∂ 2) p p) (ρ / 3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 h ∧
      tsupport h ⊆ closedBall (extChartAt (𝓡∂ 2) p p) (ρ / 2) ∧
        ∀ q, |chartFunction p h q - f q| ≤ ε := by
  set z₀ : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) p p
  let χ : ContDiffBump z₀ := ⟨ρ / 3, ρ / 2, by positivity, by linarith⟩
  have hχ : tsupport χ ⊆ closedBall z₀ (ρ / 2) := χ.tsupport_eq.subset
  have h1 : Continuous fun z => χ z * f ((extChartAt (𝓡∂ 2) p).symm z) := by
    refine continuous_of_tsupport fun z hz => χ.continuous.continuousAt.mul
      (hf.continuousAt.comp ?_)
    have h2 := hN (closedBall_subset_ball (half_lt_self hρ) (hχ (tsupport_mul_subset_left hz)))
    exact ((chartAt (EuclideanHalfSpace 2) p).continuousAt_symm h2.1).comp
      (𝓡∂ 2).continuous_symm.continuousAt
  obtain ⟨h, hh, hh1, hh2⟩ := h1.exists_contDiff_approx 2 continuous_const fun _ => hε
  refine ⟨h, hh, closure_minimal (hh2.trans fun z hz => hχ (subset_tsupport _ fun h0 => hz ?_))
    isClosed_closedBall, fun q => ?_⟩
  · exact (congrArg (· * _) h0).trans (zero_mul _)
  by_cases hq : q ∈ (extChartAt (𝓡∂ 2) p).source
  · have h2 := (hh1 (extChartAt (𝓡∂ 2) p q)).le
    rw [(extChartAt (𝓡∂ 2) p).left_inv hq] at h2
    rw [chartFunction, indicator_of_mem hq]
    by_cases h0 : f q = 0
    · rw [h0, mul_zero] at h2
      rwa [h0]
    · rwa [χ.one_of_mem_closedBall (ball_subset_closedBall (hfp q h0).2), one_mul] at h2
  · rw [chartFunction, indicator_of_notMem hq, not_not.1 fun h0 => hq (hfp q h0).1, sub_zero,
      abs_zero]
    exact hε.le

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {w : X → V} {C r A : ℝ} {u : BareMap L}
  {P : Finset u.carrier} {F : Filter (Σ v : BareMap L, u.carrier → v.carrier)}
  {m : ∀ v : BareMap L, Measure v.carrier}

/-- The maps in the filter `F` are smooth, they have the areas `m`, which are at most `A`, and
bounded energy near each point off `P`. -/
structure HasBoundedEnergy (σ : SymplecticForm 𝓘(ℝ, E) X) (w : X → V) (A : ℝ)
    (m : ∀ v : BareMap L, Measure v.carrier) (P : Finset u.carrier)
    (F : Filter (Σ v : BareMap L, u.carrier → v.carrier)) : Prop where
  eventually_contMDiff : ∀ᶠ q in F, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ q.1.toFun
  eventually_isAreaMeasure : ∀ᶠ q in F, IsAreaMeasure q.1 σ (m q.1) ∧ (m q.1).real univ ≤ A
  exists_hasEnergyLe : ∀ p ∉ P, ∃ ρ > 0, ∃ K, ∀ᶠ q in F,
    HasEnergyLe w q.1 q.2 p (closedBall (extChartAt (𝓡∂ 2) p p) ρ) K

namespace IsApproach

variable (hF : IsApproach σ w C r u P F) (hE : HasBoundedEnergy σ w A m P F)
include hF hE

/-- The maps are embeddings off small neighbourhoods of `P`. -/
theorem isEmbeddedOff : IsEmbeddedOff (fun q : Σ v : BareMap L, u.carrier → v.carrier => m q.1)
    (fun q => q.2) (↑P) A F where
  eventually_measure_le := hE.eventually_isAreaMeasure.mono fun _ hq => ⟨hq.1.1, hq.2⟩
  eventually_isOpenEmbedding _ hW hPW := (hF.eventually_isCloseOff hW hPW one_pos).mono
    fun _ ⟨⟨O, hO, hψ, _⟩, _⟩ => ⟨O, hO, hψ⟩

/-- The weighted areas of maps that tend to a map converge, near each point. -/
theorem exists_isOpen_forall_exists_tendsto {p : u.carrier} (hp : p ∉ P) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ f, Continuous f → tsupport f ⊆ U →
      ∃ c, Tendsto (fun q => ∫ x, pushed q.2 f x ∂(m q.1)) F (𝓝 c) := by
  obtain ⟨N, hpN, hNP, hN⟩ := hF.exists_isPartOf hp
  obtain ⟨κ, hκ⟩ := (hF.hasPrimitiveNear p).exists_isPrimitiveOn
  obtain ⟨ρ₁, hρ₁, K, hK⟩ := hE.exists_hasEnergyLe p hp
  set z₀ : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) p p
  obtain ⟨ρ₂, hρ₂, hρN⟩ := Metric.isOpen_iff.1 (isOpen_chartPart p N.isOpen) z₀
    (mem_chartPart_self hpN)
  obtain ⟨ρ, hρ, hρρ₁, hρρ₂⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ :=
    ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, min_le_left _ _, min_le_right _ _⟩
  have hρN' := (ball_subset_ball hρρ₂).trans hρN
  refine ⟨(extChartAt (𝓡∂ 2) p).source ∩ extChartAt (𝓡∂ 2) p ⁻¹' ball z₀ (ρ / 3) ∩ N,
    (isOpen_extChartAt_preimage' p isOpen_ball).inter N.isOpen,
    ⟨⟨mem_extChartAt_source p, mem_ball_self (by positivity)⟩, hpN⟩, fun f hf hfU =>
      exists_tendsto_of_forall_exists fun ε hε => ?_⟩
  have hC := hF.nonneg
  obtain ⟨h, hh, hhs, hfh⟩ := exists_abs_chartFunction_sub_le hρ hρN' hf (fun q hq =>
    (hfU (subset_tsupport f hq)).1) (ε := ε / (4 * (|A| + 1))) (by positivity)
  have hhc : HasCompactSupport h := (isCompact_closedBall z₀ (ρ / 2)).of_isClosed_subset
    (isClosed_tsupport h) hhs
  have hhN : tsupport h ⊆ chartPart p N :=
    hhs.trans ((closedBall_subset_ball (half_lt_self hρ)).trans hρN')
  obtain ⟨M, hM0, hM⟩ := exists_forall_abs_fderiv_le hh hhc
  set T := 4 * planeBasis.addHaar.real (tsupport h ∩ {z | 0 < z 0}) + (1 + C ^ 2) * K
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, M * ((1 + C) * (2 * η)) * |T| ≤ ε / 2 := by
    refine ⟨ε / (4 * (M * (1 + C) * |T| + 1)), by positivity, ?_⟩
    have h1 : 0 ≤ M * (1 + C) * |T| := by positivity
    calc _ = M * (1 + C) * |T| / (M * (1 + C) * |T| + 1) * (ε / 2) := by
          field_simp
          ring
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = _ := one_mul _
  have hA := (hF.isEmbeddedOff hE).eventually_abs_integral_sub_le hf
    (continuous_chartFunction hh.continuous hhc hhN) ((hfU.trans inter_subset_right).trans hNP)
    ((tsupport_chartFunction_subset hhc hhN).trans hNP) (ε := ε / (4 * (|A| + 1))) (by positivity)
    fun q => (abs_sub_comm _ _).trans_le (hfh q)
  have hA' : ε / (4 * (|A| + 1)) * A ≤ ε / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [le_abs_self A]
  refine ⟨_, (hN η hη).and (hK.and (hE.eventually_contMDiff.and
    (hE.eventually_isAreaMeasure.and hA))), ?_⟩
  rintro q ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ q' ⟨⟨h1', h2'⟩, h3', h4', h5', h6'⟩
  have hs := hhs.trans (closedBall_subset_closedBall (show ρ / 2 ≤ ρ₁ by linarith))
  have h7 := h1.abs_integral_sub_le h1' hpN h4 h4' h5.1 h5'.1 hF.contMDiff hκ hh hhc hhN hM0
    (ε := (1 + C) * (2 * η)) (by positivity) hM (fun x hx => ?_)
      (h3.mono isClosed_closedBall hs le_rfl) (h3'.mono isClosed_closedBall hs le_rfl)
  · have h8 := h7.trans ((mul_le_mul_of_nonneg_left (le_abs_self T) (by positivity)).trans hηε)
    rw [abs_le] at h6 h6' h8 ⊢
    exact ⟨by linarith [h6.1, h6'.2, h8.1], by linarith [h6.2, h6'.1, h8.2]⟩
  · have h8 : ‖w (q.1.toFun (q.2 x)) - w (q'.1.toFun (q'.2 x))‖ ≤ 2 * η := by
      have h9 := norm_sub_le_norm_sub_add_norm_sub (w (q.1.toFun (q.2 x))) (w (u.toFun x))
        (w (q'.1.toFun (q'.2 x)))
      rw [norm_sub_rev (w (u.toFun x))] at h9
      linarith [h2 x hx, h2' x hx]
    have h9 := (hκ.norm_sub_le _ (h1.mem x hx) _ (h1'.mem x hx)).trans
      (mul_le_mul_of_nonneg_left h8 hC)
    have h10 : 0 ≤ C * (2 * η) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- **The weighted areas converge.** -/
theorem exists_tendsto {f : u.carrier → ℝ} (hf : Continuous f) (hfP : tsupport f ⊆ (↑P)ᶜ) :
    ∃ c, Tendsto (fun q => ∫ x, pushed q.2 f x ∂(m q.1)) F (𝓝 c) :=
  (hF.isEmbeddedOff hE).exists_tendsto (fun _ hp =>
    hF.exists_isOpen_forall_exists_tendsto hE (by simpa using hp)) P.finite_toSet.isClosed hf hfP

omit hE in
/-- Tame maps have bounded energy. -/
theorem exists_hasBoundedEnergy [FiniteDimensional ℝ V] (ht : ∀ᶠ q in F, IsTameMap σ q.1 w C)
    (hm : ∀ᶠ q in F, IsAreaMeasure q.1 σ (m q.1)) : ∃ A, HasBoundedEnergy σ w A m P F := by
  obtain ⟨A, hA, hAF⟩ := hF.exists_eventually_measure_le ht
  refine ⟨A, ht.mono fun q hq => hq.contMDiff, (hm.and hAF).mono fun q hq => ⟨hq.1, hq.2 _ hq.1⟩,
    fun p hp => ?_⟩
  obtain ⟨N, hpN, -, hN⟩ := hF.exists_isPartOf hp
  obtain ⟨κ, hκ⟩ := (hF.hasPrimitiveNear p).exists_isPrimitiveOn
  obtain ⟨ρ, hρ, hρN⟩ := Metric.isOpen_iff.1 (isOpen_chartPart p N.isOpen) _
    (mem_chartPart_self hpN)
  let χ : ContDiffBump (extChartAt (𝓡∂ 2) p p : EuclideanSpace ℝ (Fin 2)) :=
    ⟨ρ / 3, ρ / 2, by positivity, by linarith⟩
  have hχ : tsupport χ ⊆ chartPart p N :=
    χ.tsupport_eq.subset.trans ((closedBall_subset_ball (half_lt_self hρ)).trans hρN)
  refine ⟨ρ / 3, by positivity, 2 * C * A, ?_⟩
  filter_upwards [ht, hm, hAF, hN 1 one_pos] with q hq hq1 hq2 hq3
  exact (hq.hasEnergyLe hF.nonneg hq3.1 hpN hq1 hF.contMDiff hκ (χ.contDiff (n := 2))
    χ.hasCompactSupport hχ (fun z => ⟨χ.nonneg, χ.le_one⟩) isClosed_closedBall fun z hz =>
      χ.one_of_mem_closedBall hz).mono isClosed_closedBall Subset.rfl
        (mul_le_mul_of_nonneg_left (hq2 _ hq1) (mul_nonneg zero_le_two hF.nonneg))

end IsApproach

/-- A smooth map has bounded energy. -/
theorem hasBoundedEnergy_pure (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) (hμ : IsAreaMeasure u σ (m u)) :
    HasBoundedEnergy σ w ((m u).real univ) m P (pure ⟨u, id⟩) := by
  refine ⟨by simpa using hu, by simpa using hμ, fun p _ => ?_⟩
  set z₀ : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) p p
  set φ := extChartAt (𝓡∂ 2) p
  set f := (w ∘ u.toFun) ∘ φ.symm
  have hf : ContDiffOn ℝ ∞ f φ.target := contMDiffOn_iff_contDiffOn.1
    ((hw.comp hu).comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
  obtain ⟨ρ, hρ, hρN⟩ := Metric.isOpen_iff.1 (isOpen_chartPart p isOpen_univ) z₀
    (mem_chartPart_self (mem_univ p))
  have hZ : closedBall z₀ (ρ / 2) ∩ {z | 0 ≤ z 0} ⊆ φ.target := fun z hz =>
    ((mem_chartPart_iff hz.2).1 (hρN (closedBall_subset_ball (half_lt_self hρ) hz.1))).1
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ (ρ / 2)).inter_right
    isClosed_closedHalfPlane).exists_bound_of_continuousOn
      ((hf.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target p) (by simp)).mono hZ)
  refine ⟨ρ / 2, by positivity, _, eventually_pure.2 ⟨fun _ => M ^ 2 + M ^ 2, ?_, le_rfl,
    fun z hz h0 => ?_⟩⟩
  · exact (continuousOn_const.integrableOn_compact (isCompact_closedBall z₀ (ρ / 2))).mono_set
      inter_subset_left
  · have h1 : φ.target ∈ 𝓝 z := mem_of_superset ((isOpen_halfPlane.inter
      (isOpen_chartPart p isOpen_univ)).mem_nhds ⟨h0, hρN (closedBall_subset_ball
        (half_lt_self hρ) hz)⟩) fun y hy => ((mem_chartPart_iff (le_of_lt hy.1)).1 hy.2).1
    have h2 := hM z ⟨hz, h0.le⟩
    rw [fderivWithin_of_mem_nhds h1] at h2
    have h3 : ∀ j : Fin 2, ‖fderiv ℝ f z (EuclideanSpace.single j 1)‖ ^ 2 ≤ M ^ 2 := fun j => by
      refine pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ f z).le_opNorm _).trans ?_) 2
      rwa [PiLp.norm_single, norm_one, mul_one]
    exact add_le_add (h3 0) (h3 1)

/-- The weighted areas of maps that tend to a smooth map tend to those of this map. -/
theorem IsApproach.tendsto_integral (hF : IsApproach σ w C r u P F)
    (hE : HasBoundedEnergy σ w A m P F) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hμ : IsAreaMeasure u σ (m u)) {f : u.carrier → ℝ} (hf : Continuous f)
    (hfP : tsupport f ⊆ (↑P)ᶜ) :
    Tendsto (fun q => ∫ x, pushed q.2 f x ∂(m q.1)) F (𝓝 (∫ p, f p ∂(m u))) := by
  have hE' := hasBoundedEnergy_pure (P := P) hF.contMDiff hu hμ
  have h1 : IsApproach σ w C r u P (F ⊔ pure ⟨u, id⟩) := { hF with
    le_approach := sup_le hF.le_approach
      (BareMap.pure_le_exactApproach BorderedRiemannSurface.isBiholomorphism_refl rfl P) }
  have h2 : HasBoundedEnergy σ w (max A ((m u).real univ)) m P (F ⊔ pure ⟨u, id⟩) := by
    refine ⟨eventually_sup.2 ⟨hE.eventually_contMDiff, hE'.eventually_contMDiff⟩, eventually_sup.2
      ⟨hE.eventually_isAreaMeasure.mono fun q hq => ⟨hq.1, hq.2.trans (le_max_left _ _)⟩,
        hE'.eventually_isAreaMeasure.mono fun q hq => ⟨hq.1, hq.2.trans (le_max_right _ _)⟩⟩,
      fun p hp => ?_⟩
    obtain ⟨ρ, hρ, K, hK⟩ := hE.exists_hasEnergyLe p hp
    obtain ⟨ρ', hρ', K', hK'⟩ := hE'.exists_hasEnergyLe p hp
    exact ⟨min ρ ρ', lt_min hρ hρ', max K K', eventually_sup.2
      ⟨hK.mono fun q hq => hq.mono isClosed_closedBall
        (closedBall_subset_closedBall (min_le_left _ _)) (le_max_left _ _),
      hK'.mono fun q hq => hq.mono isClosed_closedBall
        (closedBall_subset_closedBall (min_le_right _ _)) (le_max_right _ _)⟩⟩
  obtain ⟨c, hc⟩ := h1.exists_tendsto h2 hf hfP
  have h3 := tendsto_nhds_unique (hc.mono_left le_sup_right) (tendsto_pure_nhds _ _)
  have h4 : pushed id f = f := funext fun p =>
    pushed_apply (injOn_id _) (subset_univ (Function.support f)) (mem_univ p)
  rw [h4] at h3
  exact h3 ▸ hc.mono_left le_sup_left

end BareCurves
