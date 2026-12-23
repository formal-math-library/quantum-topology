/-
Gradient bounds and limits at the edge for holomorphic maps that tend to a totally real set.
-/
import Canon.Lemmas.FloerAnalysis.REG.GradientSquare
import Canon.Lemmas.FloerAnalysis.SheetCurves.HolomorphicLaplacian
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Holomorphic maps that tend to a totally real set

A subset of a complex manifold is totally real if near each of its points it lies in the zeros of a
smooth function whose derivative there vanishes on no complex line.  On a holomorphic map of a
square that tends to a compact such set at one edge, finitely many such functions are small, and the
Laplacian is at most a multiple of the square of the gradient.  So the map is Lipschitz up to the
edge, and it has limits there.

## Main definition

* `FloerAnalysis.IsTotallyRealSet`

## Main results

* `FloerAnalysis.IsTotallyRealSet.exists_gradient_bound`: the bounds, uniform in the map.
* `FloerAnalysis.IsTotallyRealSet.exists_tendsto`: the limits.
-/

open Complex Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {E W V X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Near each of its points the set lies in the zeros of a function of the coordinates with values
in `W` whose derivative there vanishes on no complex line. -/
def IsTotallyRealSet (E W : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [ChartedSpace E X] (T : Set X) : Prop :=
  ∀ p ∈ T, ∃ h : E → W, ContDiffAt ℝ 2 h (chartAt E p p) ∧
    (∀ᶠ q in 𝓝 p, q ∈ T → h (chartAt E p q) = 0) ∧
    ∀ w, fderiv ℝ h (chartAt E p p) w = 0 → fderiv ℝ h (chartAt E p p) (I • w) = 0 → w = 0

variable [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Holomorphic maps, read in a chart, are holomorphic. -/
theorem eventually_differentiableAt_chartAt_comp {p : X} {v : ℂ → X} {ζ : ℂ}
    (hv : ∀ᶠ ξ in 𝓝 ζ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) v ξ) (hp : v ζ ∈ (chartAt E p).source) :
    ∀ᶠ ξ in 𝓝 ζ, v ξ ∈ (chartAt E p).source ∧
      DifferentiableAt ℂ (fun ξ => chartAt E p (v ξ)) ξ := by
  filter_upwards [hv, hv.self_of_nhds.continuousAt ((chartAt E p).open_source.mem_nhds hp)]
    with ξ h1 h2
  have h := (mdifferentiableAt_extChartAt (I := 𝓘(ℂ, E)) (x := p) h2).comp ξ h1
  exact ⟨h2, mdifferentiableAt_iff_differentiableAt.1 h⟩

/-- On a compact part of a chart a smooth function bounds the derivatives of its composites with
holomorphic maps. -/
theorem exists_bound_of_isCompact {p : X} {K : Set X} (hK : IsCompact K)
    (hKp : K ⊆ (chartAt E p).source) {Φ : X → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 2 Φ) :
    ∃ C ≥ 0, ∀ (v : ℂ → X) (z : ℝ × ℝ),
      (∀ᶠ ζ in 𝓝 (equivRealProdCLM.symm z), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) v ζ) →
        v (equivRealProdCLM.symm z) ∈ K →
          ContDiffAt ℝ 2 (fun q => Φ (v (equivRealProdCLM.symm q))) z ∧
          ‖fderiv ℝ (fun q => Φ (v (equivRealProdCLM.symm q))) z‖ ≤
            C * ‖deriv (fun ζ => chartAt E p (v ζ)) (equivRealProdCLM.symm z)‖ ∧
          ‖planeLaplacian (fun q => Φ (v (equivRealProdCLM.symm q))) z‖ ≤
            C * ‖deriv (fun ζ => chartAt E p (v ζ)) (equivRealProdCLM.symm z)‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have h2 : IsManifold 𝓘(ℝ, E) 2 X := IsManifold.of_le (n := ∞) (by norm_cast)
  have hΨ : ContDiffOn ℝ 2 (fun y => Φ ((chartAt E p).symm y)) (chartAt E p).target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hΦ.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := 2))
  obtain ⟨C, hC, h⟩ := exists_norm_planeLaplacian_comp_le (chartAt E p).open_target hΨ
    (hK.image_of_continuousOn ((chartAt E p).continuousOn.mono hKp))
    (image_subset_iff.2 fun q hq => (chartAt E p).map_source (hKp hq))
  refine ⟨C, hC, fun v z hv hz => ?_⟩
  have hev := eventually_differentiableAt_chartAt_comp hv (hKp hz)
  obtain ⟨h3, h4, h5⟩ := h (fun ζ => chartAt E p (v ζ)) z (hev.mono fun _ h => h.2) ⟨_, hz, rfl⟩
  have heq : (fun q => Φ (v (equivRealProdCLM.symm q))) =ᶠ[𝓝 z]
      fun q => Φ ((chartAt E p).symm (chartAt E p (v (equivRealProdCLM.symm q)))) :=
    (equivRealProdCLM.symm.continuous.continuousAt.eventually hev).mono fun q hq => by
      simp only [(chartAt E p).left_inv hq.1]
  refine ⟨h3.congr_of_eventuallyEq heq, by rw [heq.fderiv_eq]; exact h4, ?_⟩
  rw [planeLaplacian, (dirDeriv_congr (dirDeriv_congr heq)).eq_of_nhds,
    (dirDeriv_congr (dirDeriv_congr heq)).eq_of_nhds]
  exact h5

/-- Near a point of a totally real set a smooth function that vanishes on it bounds the derivatives
of holomorphic maps. -/
theorem IsTotallyRealSet.exists_function [T2Space X] {T : Set X} (hT : IsTotallyRealSet E W T)
    {p : X} (hp : p ∈ T) :
    ∃ Φ : X → W, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) 2 Φ ∧ (∀ q ∈ T, Φ q = 0) ∧
      ∃ K ∈ 𝓝 p, IsCompact K ∧ K ⊆ (chartAt E p).source ∧ ∃ c ≥ 0, ∀ (v : ℂ → X) (z : ℝ × ℝ),
        (∀ᶠ ζ in 𝓝 (equivRealProdCLM.symm z), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) v ζ) →
          v (equivRealProdCLM.symm z) ∈ K →
            ‖deriv (fun ζ => chartAt E p (v ζ)) (equivRealProdCLM.symm z)‖ ≤
              c * ‖fderiv ℝ (fun q => Φ (v (equivRealProdCLM.symm q))) z‖ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have h2 : IsManifold 𝓘(ℝ, E) 2 X := IsManifold.of_le (n := ∞) (by norm_cast)
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨h, hh, hz, h0⟩ := hT p hp
  have hpc := mem_chart_source E p
  have hcont := (chartAt E p).continuousAt hpc
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.1
    (inter_mem ((chartAt E p).open_source.mem_nhds hpc)
      (inter_mem (hcont.eventually (hh.eventually (by simp))) hz))
  obtain ⟨c, hc, hlow⟩ := exists_norm_deriv_le hh h0
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (inter_mem
    ((chartAt E p).open_source.mem_nhds hpc)
    (inter_mem (hcont.eventually hlow) (χ.eventuallyEq_one.eventually_nhds)))
  refine ⟨fun q => χ q • h (chartAt E p q), contMDiff_of_tsupport fun q hq => ?_, fun q hq => ?_,
    K, hK, hKc, fun q hq => (hKs hq).1, c, hc, fun v z hv hz => ?_⟩
  · have hq' := hχ (tsupport_smul_subset_left _ _ hq)
    have hhq : ContDiffAt ℝ 2 h (chartAt E p q) := hq'.2.1
    exact (χ.contMDiff.of_le (by norm_cast)).contMDiffAt.smul
      (hhq.contMDiffAt.comp q
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hq'.1))
  · by_cases hq' : q ∈ tsupport χ
    · simp [(hχ hq').2.2 hq]
    · simp [image_eq_zero_of_notMem_tsupport hq']
  · have hev := eventually_differentiableAt_chartAt_comp hv (hKs hz).1
    have heq : (fun q => χ (v (equivRealProdCLM.symm q)) •
        h (chartAt E p (v (equivRealProdCLM.symm q)))) =ᶠ[𝓝 z]
          fun q => h (chartAt E p (v (equivRealProdCLM.symm q))) := by
      have h1 : ∀ᶠ x in 𝓝 (v (equivRealProdCLM.symm z)), χ x = 1 := (hKs hz).2.2
      filter_upwards [(hv.self_of_nhds.continuousAt.comp
        equivRealProdCLM.symm.continuous.continuousAt).eventually h1] with q hq
      have hq' : χ (v (equivRealProdCLM.symm q)) = 1 := hq
      rw [hq', one_smul]
    rw [heq.fderiv_eq]
    exact (hKs hz).2.1 (fun ζ => chartAt E p (v ζ)) z hev.self_of_nhds.2 rfl

/-- **Gradient bounds at a totally real set.**  Near a compact totally real set the holomorphic maps
of a square that tend to it at one edge have small derivatives. -/
theorem IsTotallyRealSet.exists_gradient_bound [T2Space X] [FiniteDimensional ℝ W] {T : Set X}
    (hT : IsTotallyRealSet E W T) (hc : IsCompact T) {e : X → V}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 2 e) {C : ℝ} (hC : 0 < C) :
    ∃ N, IsOpen N ∧ T ⊆ N ∧ ∀ (v : ℂ → X) (t r : ℝ), 0 < r → r ≤ 1 →
      (∀ z ∈ Ioc 0 r ×ˢ Icc (t - r) (t + r), v (equivRealProdCLM.symm z) ∈ N ∧
        ∀ᶠ ζ in 𝓝 (equivRealProdCLM.symm z), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) v ζ) →
      (∀ s ∈ Icc (t - r) (t + r),
        Tendsto v (𝓝[{ζ | 0 < ζ.re}] (equivRealProdCLM.symm (0, s))) (𝓝ˢ T)) →
      ∀ z ∈ Ioo 0 (r / 2) ×ˢ Ioo (t - r / 2) (t + r / 2),
        DifferentiableAt ℝ (fun q => e (v (equivRealProdCLM.symm q))) z ∧
          ‖fderiv ℝ (fun q => e (v (equivRealProdCLM.symm q))) z‖ ≤ C / r := by
  choose Φ hΦ hΦ0 K hK hKc hKs c hc0 hlow using fun p : T => hT.exists_function p.2
  obtain ⟨s, hs⟩ := hc.elim_nhds_subcover' (fun p hp => interior (K ⟨p, hp⟩))
    fun p hp => interior_mem_nhds.2 (hK ⟨p, hp⟩)
  set Ψ : X → s → W := fun q i => Φ i q with hΨdef
  have hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, s → W) 2 Ψ := contMDiff_pi_space.2 fun i => hΦ i
  choose A hA hAb using fun p : T => exists_bound_of_isCompact (hKc p) (hKs p) hΨ
  choose B hB hBb using fun p : T => exists_bound_of_isCompact (hKc p) (hKs p) he
  set M : ℝ := ∑ i ∈ s, (A i * c i ^ 2 + B i * c i) with hMdef
  have hpos (i : T) : 0 ≤ A i * c i ^ 2 ∧ 0 ≤ B i * c i :=
    ⟨mul_nonneg (hA i) (sq_nonneg _), mul_nonneg (hB i) (hc0 i)⟩
  have hM (i : T) (hi : i ∈ s) : A i * c i ^ 2 + B i * c i ≤ M :=
    Finset.single_le_sum (f := fun i => A i * c i ^ 2 + B i * c i)
      (fun i _ => add_nonneg (hpos i).1 (hpos i).2) hi
  have key (v : ℂ → X) (z : ℝ × ℝ)
      (hv : ∀ᶠ ζ in 𝓝 (equivRealProdCLM.symm z), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) v ζ)
      (hz : v (equivRealProdCLM.symm z) ∈ ⋃ i ∈ s, interior (K i)) :
      ContDiffAt ℝ 2 (fun q => Ψ (v (equivRealProdCLM.symm q))) z ∧
        ‖planeLaplacian (fun q => Ψ (v (equivRealProdCLM.symm q))) z‖ ≤
          M * ‖fderiv ℝ (fun q => Ψ (v (equivRealProdCLM.symm q))) z‖ ^ 2 ∧
        DifferentiableAt ℝ (fun q => e (v (equivRealProdCLM.symm q))) z ∧
        ‖fderiv ℝ (fun q => e (v (equivRealProdCLM.symm q))) z‖ ≤
          M * ‖fderiv ℝ (fun q => Ψ (v (equivRealProdCLM.symm q))) z‖ := by
    obtain ⟨i, hi, hiz⟩ := mem_iUnion₂.1 hz
    have hiK := interior_subset hiz
    obtain ⟨h1, -, h2⟩ := hAb i v z hv hiK
    obtain ⟨h3, h4, -⟩ := hBb i v z hv hiK
    have h5 := hlow i v z hv hiK
    have hd := h1.differentiableAt (by norm_num)
    have h6 : ‖fderiv ℝ (fun q => Φ i (v (equivRealProdCLM.symm q))) z‖ ≤
        ‖fderiv ℝ (fun q => Ψ (v (equivRealProdCLM.symm q))) z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
      have h7 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : s => W) ⟨i, hi⟩).hasFDerivAt.comp
        z hd.hasFDerivAt
      refine (congrArg (fun A => ‖A w‖) h7.fderiv).trans_le ?_
      exact (norm_le_pi_norm (fderiv ℝ (fun q => Ψ (v (equivRealProdCLM.symm q))) z w)
        ⟨i, hi⟩).trans (ContinuousLinearMap.le_opNorm _ w)
    have h8 := h5.trans (mul_le_mul_of_nonneg_left h6 (hc0 i))
    refine ⟨h1, h2.trans ?_, h3.differentiableAt (by norm_num), h4.trans ?_⟩
    · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h8 2) (hA i)).trans ?_
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [hM i hi, (hpos i).2]) (sq_nonneg _)
    · refine (mul_le_mul_of_nonneg_left h8 (hB i)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [hM i hi, (hpos i).1]) (norm_nonneg _)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => add_nonneg (hpos i).1 (hpos i).2
  obtain ⟨η, hη, K', hK', hgrad⟩ := exists_gradient_bound_square (s → W) M
  obtain ⟨ε, hε, hε1, hεC⟩ : ∃ ε > 0, ε ≤ 1 ∧ M * (ε * K') ≤ C := by
    have h1 : 0 < M * K' + 1 := by positivity
    refine ⟨min 1 (C / (M * K' + 1)), lt_min one_pos (div_pos hC h1), min_le_left _ _, ?_⟩
    calc M * (min 1 (C / (M * K' + 1)) * K') = min 1 (C / (M * K' + 1)) * (M * K') := by ring
      _ ≤ C / (M * K' + 1) * (M * K' + 1) :=
        mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = C := div_mul_cancel₀ _ h1.ne'
  have hsmall (ε : ℝ) : IsOpen {q | ‖Ψ q‖ < ε} := isOpen_lt hΨ.continuous.norm continuous_const
  have hzero (ε : ℝ) (hε : 0 < ε) : T ⊆ {q | ‖Ψ q‖ < ε} := fun q hq => by
    have : Ψ q = 0 := funext fun i => hΦ0 i q hq
    simpa [this] using hε
  refine ⟨(⋃ i ∈ s, interior (K i)) ∩ {q | ‖Ψ q‖ < ε * η},
    (isOpen_biUnion fun i _ => isOpen_interior).inter (hsmall (ε * η)),
    subset_inter hs (hzero (ε * η) (mul_pos hε hη)), fun v t r hr hr1 hv hlim z hz => ?_⟩
  set y : ℝ × ℝ → s → W :=
    fun q => if 0 < q.1 then ε⁻¹ • Ψ (v (equivRealProdCLM.symm q)) else 0 with hy
  have hyev (q : ℝ × ℝ) (hq : 0 < q.1) :
      y =ᶠ[𝓝 q] fun q => ε⁻¹ • Ψ (v (equivRealProdCLM.symm q)) :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds hq)).mono fun q' hq' => if_pos hq'
  have hnorm (w : s → W) : ‖ε⁻¹ • w‖ = ε⁻¹ * ‖w‖ := norm_smul_of_nonneg (by positivity) w
  have hcube : Ioo 0 r ×ˢ Ioo (t - r) (t + r) ⊆ Ioc 0 r ×ˢ Icc (t - r) (t + r) :=
    prod_mono Ioo_subset_Ioc_self Ioo_subset_Icc_self
  have hkey (q : ℝ × ℝ) (hq : q ∈ Ioc 0 r ×ˢ Icc (t - r) (t + r)) :=
    key v q (hv q hq).2 (hv q hq).1.1
  have hyd (q : ℝ × ℝ) (hq : q ∈ Ioc 0 r ×ˢ Icc (t - r) (t + r)) :
      ‖fderiv ℝ y q‖ = ε⁻¹ * ‖fderiv ℝ (fun q => Ψ (v (equivRealProdCLM.symm q))) q‖ := by
    rw [(hyev q hq.1.1).fderiv_eq,
      fderiv_fun_const_smul ((hkey q hq).1.differentiableAt (by norm_num)), norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have hz' : z ∈ Ioc 0 r ×ˢ Icc (t - r) (t + r) :=
    ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hfin := (hgrad y t r hr hr1 (fun q hq => ?_)
    (fun q hq => (((hkey q (hcube hq)).1.const_smul ε⁻¹).congr_of_eventuallyEq
      (hyev q hq.1.1)).contDiffWithinAt)
    (fun s _ => if_neg (lt_irrefl _)) (fun q hq => ?_) (fun q hq => ?_) z hz).1
  · rw [hyd z hz', inv_mul_le_iff₀ hε] at hfin
    obtain ⟨-, -, h1, h2⟩ := hkey z hz'
    refine ⟨h1, h2.trans ((mul_le_mul_of_nonneg_left hfin hM0).trans ?_)⟩
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hεC hr.le
  · rcases hq.1.1.lt_or_eq with h | h
    · exact (((hkey q ⟨⟨h, hq.1.2⟩, hq.2⟩).1.continuousAt.const_smul ε⁻¹).congr
        (hyev q h).symm).continuousWithinAt
    · refine ContinuousAt.continuousWithinAt ?_
      have hq0 : q = (0, q.2) := Prod.ext h.symm rfl
      have hyq : y q = 0 := if_neg (by rw [← h]; exact lt_irrefl _)
      rw [ContinuousAt, hyq, Metric.tendsto_nhds]
      intro δ hδ
      have h1 := (hlim q.2 hq.2).eventually
        ((hsmall (ε * δ)).mem_nhdsSet.2 (hzero (ε * δ) (mul_pos hε hδ)))
      rw [eventually_nhdsWithin_iff, ← hq0] at h1
      filter_upwards [equivRealProdCLM.symm.continuous.continuousAt.eventually h1] with q' hq'
      by_cases h2 : 0 < q'.1
      · rw [dist_zero_right, hy]
        simp only [if_pos h2]
        rw [hnorm, inv_mul_lt_iff₀ hε]
        exact hq' (by simpa [equivRealProdCLM_symm_apply] using h2)
      · simpa [hy, h2] using hδ
  · obtain ⟨h1, h2, -⟩ := hkey q (hcube hq)
    have h3 : planeLaplacian y q =
        ε⁻¹ • planeLaplacian (fun q => Ψ (v (equivRealProdCLM.symm q))) q := by
      rw [planeLaplacian, (dirDeriv_congr (dirDeriv_congr (hyev q hq.1.1))).eq_of_nhds,
        (dirDeriv_congr (dirDeriv_congr (hyev q hq.1.1))).eq_of_nhds]
      exact planeLaplacian_clm (ε⁻¹ • ContinuousLinearMap.id ℝ (s → W)) h1
    rw [h3, hyd q (hcube hq), hnorm, inv_mul_le_iff₀ hε]
    refine h2.trans ?_
    set D := ‖fderiv ℝ (fun q => Ψ (v (equivRealProdCLM.symm q))) q‖
    have h4 : D ^ 2 ≤ ε⁻¹ * D ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv₀ hε).2 hε1)
    calc M * D ^ 2 ≤ M * (ε + ε⁻¹ * D ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hM0
      _ = ε * (M * (1 + (ε⁻¹ * D) ^ 2)) := by field_simp
  · rcases hq.1.1.lt_or_eq with h | h
    · rw [(hyev q h).eq_of_nhds, hnorm, inv_mul_le_iff₀ hε]
      exact (hv q ⟨⟨h, hq.1.2⟩, hq.2⟩).1.2.le
    · have hyq : y q = 0 := if_neg (by rw [← h]; exact lt_irrefl _)
      simp [hyq, hη.le]

/-- **Limits at the edge.**  A holomorphic map that tends to a closed totally real set at the points
of an edge has limits there. -/
theorem IsTotallyRealSet.exists_tendsto [T2Space X] [CompactSpace X] [FiniteDimensional ℝ W]
    {T : Set X} (hT : IsTotallyRealSet E W T) (hc : IsClosed T) {v : ℂ → X} {t : ℝ}
    (hv : ∀ᶠ ζ in 𝓝[{ζ | 0 < ζ.re}] (equivRealProdCLM.symm (0, t)),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) v ζ)
    (hlim : ∀ᶠ s in 𝓝 t, Tendsto v (𝓝[{ζ | 0 < ζ.re}] (equivRealProdCLM.symm (0, s))) (𝓝ˢ T)) :
    ∃ x ∈ T, Tendsto v (𝓝[{ζ | 0 < ζ.re}] (equivRealProdCLM.symm (0, t))) (𝓝 x) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := X)
  obtain ⟨N, hNo, hTN, hN⟩ := hT.exists_gradient_bound hc.isCompact
    (he.of_le (by norm_cast)) one_pos
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const continuous_re
  -- a square at the edge
  obtain ⟨δ, hδ, hsq⟩ : ∃ δ > 0, ∀ z : ℝ × ℝ, dist z (0, t) < δ →
      (0 < z.1 → v (equivRealProdCLM.symm z) ∈ N ∧
        ∀ᶠ ζ in 𝓝 (equivRealProdCLM.symm z), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) v ζ) ∧
      Tendsto v (𝓝[{ζ | 0 < ζ.re}] (equivRealProdCLM.symm (0, z.2))) (𝓝ˢ T) := by
    have h0 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t),
        Tendsto v (𝓝[{ζ | 0 < ζ.re}] (equivRealProdCLM.symm (0, z.2))) (𝓝ˢ T) :=
      (continuous_snd.tendsto ((0 : ℝ), t)).eventually hlim
    refine Metric.eventually_nhds_iff.1 (Eventually.and ?_ h0)
    have h1 : ∀ᶠ ζ in 𝓝[{ζ | 0 < ζ.re}] (equivRealProdCLM.symm (0, t)), v ζ ∈ N ∧
        ∀ᶠ ξ in 𝓝 ζ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) v ξ := by
      filter_upwards [hlim.self_of_nhds.eventually (hNo.mem_nhdsSet.2 hTN),
        eventually_eventually_nhdsWithin.2 hv, self_mem_nhdsWithin] with ζ h1 h2 h3
      exact ⟨h1, hopen.nhdsWithin_eq h3 ▸ h2⟩
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [equivRealProdCLM.symm.continuous.continuousAt.eventually h1] with z hz h
    exact hz (by simpa [equivRealProdCLM_symm_apply] using h)
  set r := min (δ / 2) 1 with hrdef
  have hr : 0 < r := lt_min (half_pos hδ) one_pos
  have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hdist (z : ℝ × ℝ) (hz : z ∈ Icc 0 r ×ˢ Icc (t - r) (t + r)) : dist z (0, t) < δ := by
    refine (max_le ?_ ?_).trans_lt hrδ
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.1.1]
      exact hz.1.2
    · rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hgrad := hN v t r hr (min_le_right _ _)
    (fun z hz => (hsq z (hdist z ⟨Ioc_subset_Icc_self hz.1, hz.2⟩)).1 hz.1.1)
    fun s hs => (hsq (0, s) (hdist (0, s) ⟨⟨le_rfl, hr.le⟩, hs⟩)).2
  set Q : Set (ℝ × ℝ) := Ioo 0 (r / 2) ×ˢ Ioo (t - r / 2) (t + r / 2) with hQ
  -- the Lipschitz extension
  obtain ⟨g, hg, hgQ⟩ := ((convex_Ioo 0 (r / 2)).prod (convex_Ioo (t - r / 2) (t + r / 2))
    |>.lipschitzOnWith_of_nnnorm_fderiv_le (fun z hz => (hgrad z hz).1)
      (C := (1 / r).toNNReal) fun z hz => by
        rw [← norm_toNNReal]
        exact Real.toNNReal_le_toNNReal (hgrad z hz).2).extend_finite_dimension
  have hlimQ : Tendsto (fun ζ => e (v ζ)) (𝓝[{ζ | 0 < ζ.re}] (equivRealProdCLM.symm (0, t)))
      (𝓝 (g (0, t))) := by
    have h1 : Tendsto (fun ζ => g (equivRealProdCLM ζ))
        (𝓝[{ζ | 0 < ζ.re}] (equivRealProdCLM.symm (0, t))) (𝓝 (g (0, t))) := by
      have h2 := (hg.continuous.comp equivRealProdCLM.continuous).tendsto
        (equivRealProdCLM.symm (0, t))
      rw [Function.comp_apply, equivRealProdCLM.apply_symm_apply] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    have h4 : ∀ᶠ ζ in 𝓝 (equivRealProdCLM.symm (0, t)),
        equivRealProdCLM ζ ∈ Iio (r / 2) ×ˢ Ioo (t - r / 2) (t + r / 2) := by
      refine equivRealProdCLM.continuous.continuousAt.eventually_mem
        ((isOpen_Iio.prod isOpen_Ioo).mem_nhds ?_)
      rw [equivRealProdCLM.apply_symm_apply]
      exact ⟨half_pos hr, by simp only; linarith, by simp only; linarith⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with ζ h5 h6
    have h7 := hgQ (x := equivRealProdCLM ζ) ⟨⟨h6, h5.1⟩, h5.2⟩
    simp only [equivRealProdCLM.symm_apply_apply] at h7
    exact h7.symm
  have hne : (𝓝[{ζ : ℂ | 0 < ζ.re}] (equivRealProdCLM.symm (0, t))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_setOfPred_lt_re]
    simp [equivRealProdCLM_symm_apply]
  obtain ⟨x, hx⟩ := hemb.isClosed_range.mem_of_tendsto hlimQ (.of_forall fun ζ => ⟨v ζ, rfl⟩)
  have hvx : Tendsto v (𝓝[{ζ | 0 < ζ.re}] (equivRealProdCLM.symm (0, t))) (𝓝 x) := by
    rw [hemb.isInducing.tendsto_nhds_iff, hx]
    exact hlimQ
  refine ⟨x, ?_, hvx⟩
  by_contra hxT
  exact hvx.not_tendsto (RegularSpace.regular hc hxT).symm hlim.self_of_nhds

end FloerAnalysis
