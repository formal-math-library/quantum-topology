/-
Square integrable functions on the plane.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Square integrable functions on the plane

A square integrable function on the plane gives a square integrable path of functions on an
interval. The norms of its parts are known by the products with smooth functions.

## Main definitions

* `FloerAnalysis.planeMean f`: the norm in mean square.
* `FloerAnalysis.cutComponents k f`: the products of the components with functions.
* `FloerAnalysis.componentTests W`: smooth functions whose components have supports in given sets.

## Main results

* `FloerAnalysis.exists_isPlanePath_of_memLp`: **the path of a function.**
* `FloerAnalysis.planeMean_indicator_le`: **the norm of a part of a function.**
-/

open Complex Filter MeasureTheory Set Topology
open FurtherProofs.InstantonKnot (SquarePaths)
open SeibergWitten.DiscSurface (IsPlaneTest)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ} {f g : ℂ → EuclideanSpace ℂ (Fin d)} {W : Fin d → Set ℂ}

/-- Properties that hold almost everywhere on the plane hold at almost all times. -/
private theorem ae_ae_of_ae {P : ℂ → Prop} (h : ∀ᵐ z, P z) : ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, P ⟨s, t⟩ := by
  have h1 := volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at h1
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h1)

/-- Differences of functions. -/
theorem IsPlanePath.sub {g : ℂ → EuclideanSpace ℂ (Fin d)}
    {u v : SquarePaths (IntervalFunctions d α β)} (hu : IsPlanePath f u) (hv : IsPlanePath g v) :
    IsPlanePath (f - g) (u - v) := by
  filter_upwards [hu, hv, Lp.coeFn_sub u v] with t h1 h2 h3
  rw [h3, Pi.sub_apply]
  filter_upwards [h1, h2, Lp.coeFn_sub (u t) (v t)] with s h4 h5 h6
  rw [h6, Pi.sub_apply, h4, h5, Pi.sub_apply]

/-- **Square integrable functions on the plane** are paths of functions on an interval. -/
theorem exists_isPlanePath_of_memLp (hf : MemLp f 2) :
    ∃ u : SquarePaths (IntervalFunctions d α β), IsPlanePath f u := by
  choose g hgc hg hfg using fun n : ℕ => hf.exist_eLpNorm_sub_le (by simp) (by norm_num)
    (ε := (2⁻¹ : ℝ) ^ n) (by positivity)
  have hgm (n : ℕ) : MemLp (g n) 2 := (hg n).continuous.memLp_of_hasCompactSupport (hgc n)
  choose u hu using fun n => exists_isPlanePath (α := α) (β := β) (hg n).continuous (hgc n)
  have h0 : Tendsto (fun n => eLpNorm (g n - f) 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le)
      fun n => (eLpNorm_sub_comm _ _ _ _).trans_le (hfg n)
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
    simpa using ENNReal.tendsto_ofReal this
  -- the paths converge
  have h1 : CauchySeq u := by
    have h2 : CauchySeq fun n => (hgm n).toLp :=
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hgm f hf).2 h0).cauchySeq
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h2 ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub,
      ((hu m).sub (hu n)).norm_eq ((hgm m).sub (hgm n)).1, norm_eq_sqrt_real_inner, L2.inner_def]
    have h3 := ((hgm m).sub (hgm n)).coeFn_toLp
    refine Real.sqrt_le_sqrt ((setIntegral_le_integral ?_ (.of_forall fun z =>
      sq_nonneg _)).trans_eq (integral_congr_ae (h3.mono fun z hz => ?_)))
    · exact ((hgm m).sub (hgm n)).integrable_norm_pow two_ne_zero
    · beta_reduce
      rw [hz, real_inner_self_eq_norm_sq]
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h1
  -- subsequences
  obtain ⟨n, hn, h2⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by simp) (fun n => (hgm n).1) hf.1
    h0).exists_seq_tendsto_ae
  obtain ⟨m, hm, h3⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hv.comp hn.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨v, ?_⟩
  filter_upwards [ae_ae_of_ae h2, h3, ae_all_iff.2 fun k => hu k] with t h4 h5 h6
  obtain ⟨k, hk, h7⟩ := (tendstoInMeasure_of_tendsto_Lp h5).exists_seq_tendsto_ae
  filter_upwards [ae_restrict_of_ae h4, h7, ae_all_iff.2 fun k => h6 k] with s h8 h9 h10
  refine tendsto_nhds_unique h9 ?_
  simp only [Function.comp_apply, h10]
  exact (h8.comp hm.tendsto_atTop).comp hk.tendsto_atTop

section Mean

variable {E : Type*} [NormedAddCommGroup E] {f g : ℂ → E}

/-- The norm in mean square of a function on the plane. -/
def planeMean (f : ℂ → E) : ℝ := √(∫ z, ‖f z‖ ^ 2)

theorem planeMean_nonneg (f : ℂ → E) : 0 ≤ planeMean f := Real.sqrt_nonneg _

theorem planeMean_eq_norm (hf : MemLp f 2) : planeMean f = ‖hf.toLp‖ := by
  rw [planeMean, Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero (by simp),
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  simp

theorem planeMean_mono {E' : Type*} [NormedAddCommGroup E'] {g : ℂ → E'} (hg : MemLp g 2)
    (h : ∀ z, ‖f z‖ ≤ ‖g z‖) : planeMean f ≤ planeMean g :=
  Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hg.integrable_norm_pow two_ne_zero) (.of_forall fun z =>
      pow_le_pow_left₀ (norm_nonneg _) (h z) 2))

theorem planeMean_add_le (hf : MemLp f 2) (hg : MemLp g 2) :
    planeMean (f + g) ≤ planeMean f + planeMean g := by
  rw [planeMean_eq_norm hf, planeMean_eq_norm hg, planeMean_eq_norm (hf.add hg), MemLp.toLp_add]
  exact norm_add_le _ _

theorem planeMean_smul [NormedSpace ℝ E] (c : ℝ) (f : ℂ → E) :
    planeMean (c • f) = |c| * planeMean f := by
  simp only [planeMean, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul, Real.norm_eq_abs,
    sq_abs]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **Products in mean square.** -/
theorem integral_norm_mul_norm_le (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ z, ‖f z‖ * ‖g z‖ ≤ planeMean f * planeMean g := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (f := f) (g := g) (p := 2) (q := 2)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by simpa using hf) (by simpa using hg)
  simpa only [planeMean, Real.sqrt_eq_rpow, Real.rpow_ofNat] using h

end Mean

/-- The components of a function with values in `ℂ^d` are multiplied by functions. -/
def cutComponents (k : Fin d → ℂ → ℝ) (f : ℂ → EuclideanSpace ℂ (Fin d)) (z : ℂ) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun i => k i z • f z i

variable {k k' : Fin d → ℂ → ℝ}

theorem inner_cutComponents (z : ℂ) : ⟪cutComponents k f z, g z⟫ = ⟪f z, cutComponents k g z⟫ := by
  simp only [cutComponents, PiLp.inner_apply, real_inner_smul_left, real_inner_smul_right]

theorem norm_cutComponents_le {z : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |k i z| ≤ c) :
    ‖cutComponents k f z‖ ≤ c * ‖f z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hc, ← Real.sqrt_mul
    (sq_nonneg c), Finset.mul_sum]
  gcongr with i
  rw [cutComponents, norm_smul, mul_pow, Real.norm_eq_abs]
  gcongr
  exact h i

theorem memLp_cutComponents (hk : ∀ i, Measurable (k i)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i z, |k i z| ≤ c) (hf : MemLp f 2) : MemLp (cutComponents k f) 2 := by
  refine (hf.const_smul c).mono ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.2 fun i => ((hk i).aestronglyMeasurable.smul
      ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        hf.1)).aemeasurable).aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
  exact norm_cutComponents_le hc (h · z)

/-- Smooth functions on the plane whose components have supports in the sets `W i`. -/
def componentTests (W : Fin d → Set ℂ) : Submodule ℝ (ℂ → EuclideanSpace ℂ (Fin d)) where
  carrier := {b | ∀ i, IsPlaneTest (W i) fun z => b z i}
  add_mem' ha hb i := ⟨(ha i).1.add (hb i).1, (ha i).2.add (hb i).2,
    (tsupport_add _ _).trans (union_subset (ha i).3 (hb i).3)⟩
  zero_mem' _ := ⟨contDiff_const, .zero, by simp⟩
  smul_mem' c b hb i := ⟨(hb i).1.const_smul c, (hb i).2.smul_left (f := fun _ => c),
    (closure_mono (Function.support_const_smul_subset c _)).trans (hb i).3⟩

theorem memLp_of_mem_componentTests {b : ℂ → EuclideanSpace ℂ (Fin d)} (hb : b ∈ componentTests W) :
    MemLp b 2 := by
  have h1 : Continuous b :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (hb i).1.continuous)
  refine h1.memLp_of_hasCompactSupport (.of_support_subset_isCompact
    (isCompact_iUnion fun i => (hb i).2.isCompact) fun z hz => ?_)
  obtain ⟨i, hi⟩ : ∃ i, b z i ≠ 0 := not_forall.1 fun h0 => hz (PiLp.ext h0)
  exact mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩

/-- Smooth functions as elements of the space of square integrable functions. -/
private def testLp (W : Fin d → Set ℂ) :
    componentTests W →ₗ[ℝ] Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure ℂ) where
  toFun b := (memLp_of_mem_componentTests b.2).toLp b.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The functions that vanish off the sets `W i` are limits of smooth ones. -/
private theorem mem_closure_testLp (hW : ∀ i, IsOpen (W i)) {f : Lp (EuclideanSpace ℂ (Fin d)) 2
    (volume : Measure ℂ)} (hf : ∀ i, ∀ᵐ z, z ∉ W i → f z i = 0) :
    f ∈ (LinearMap.range (testLp W)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro p hp
  have h1 (i : Fin d) : ∀ᵐ z, z ∈ W i → p z i = 0 := by
    have h2 : LocallyIntegrable (fun z => p z i) := by
      have h2 : MemLp (fun z => p z i) 2 := (Lp.memLp p).mono
        ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable (Lp.memLp p).1)
        (.of_forall fun z => PiLp.norm_apply_le _ _)
      exact h2.locallyIntegrable one_le_two
    refine (hW i).ae_eq_zero_of_integral_contDiff_smul_eq_zero (h2.locallyIntegrableOn _)
      fun k hk hkc hkW => ext_inner_left ℝ fun c => ?_
    have h3 : (fun z => WithLp.toLp 2 fun j => if j = i then k z • c else 0) ∈
        componentTests W := fun j => by
      by_cases hj : j = i
      · subst hj
        simp only [if_true]
        exact ⟨hk.smul contDiff_const, hkc.smul_right, (tsupport_smul_subset_left _ _).trans hkW⟩
      · simp only [if_neg hj]
        exact ⟨contDiff_const, .zero, by simp⟩
    have h4 := (Submodule.mem_orthogonal _ _).1 hp (testLp W ⟨_, h3⟩) ⟨_, rfl⟩
    rw [L2.inner_def] at h4
    rw [inner_zero_right, ← integral_inner
      (h2.integrable_smul_left_of_hasCompactSupport hk.continuous hkc), ← h4]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_of_mem_componentTests h3).coeFn_toLp] with z hz
    refine Eq.trans ?_ (congrArg (inner ℝ · (p z)) hz.symm)
    rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp only [if_true]
    rw [real_inner_smul_left, real_inner_smul_right]
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 hf] with z h2 h3
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hz : z ∈ W i
  · rw [h2 i hz, inner_zero_left]
  · rw [h3 i hz, inner_zero_right]

/-- **The norm of a part of a function** is known by its products with smooth functions. -/
theorem planeMean_indicator_le (hW : ∀ i, IsOpen (W i)) (hf : MemLp f 2) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ b ∈ componentTests W, ∫ z, ⟪f z, b z⟫ ≤ C * planeMean b) :
    planeMean (cutComponents (fun i => (W i).indicator 1) f) ≤ C := by
  have h1 : MemLp (cutComponents (fun i => (W i).indicator 1) f) 2 :=
    memLp_cutComponents (fun i => measurable_one.indicator (hW i).measurableSet) zero_le_one
      (fun i z => (norm_indicator_le_norm_self (1 : ℂ → ℝ) z).trans_eq (by simp)) hf
  rw [planeMean_eq_norm h1]
  have h2 : h1.toLp ∈ (LinearMap.range (testLp W)).topologicalClosure :=
    mem_closure_testLp hW fun i => h1.coeFn_toLp.mono fun z hz hzW => by
      rw [hz]
      simp only [cutComponents, indicator_of_notMem hzW, zero_smul]
  have h3 : h1.toLp ∈ {x | ⟪hf.toLp, x⟫ ≤ C * ‖x‖} := by
    refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop)) h2
    rintro _ ⟨b, rfl⟩
    have h4 := memLp_of_mem_componentTests b.2
    refine le_of_eq_of_le ?_ ((h b.1 b.2).trans_eq
      (congrArg (C * ·) (planeMean_eq_norm h4)))
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, h4.coeFn_toLp] with z h5 h6
    rw [h5]
    exact congrArg (inner ℝ (f z)) h6
  have h4 : ⟪hf.toLp, h1.toLp⟫ = ‖h1.toLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, h1.coeFn_toLp] with z h5 h6
    rw [h5, h6, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hz : z ∈ W i
    · simp only [cutComponents, indicator_of_mem hz, Pi.one_apply, one_smul]
    · simp only [cutComponents, indicator_of_notMem hz, zero_smul, inner_zero_right]
  rcases (norm_nonneg h1.toLp).eq_or_lt with h5 | h5
  · rwa [← h5]
  · refine le_of_mul_le_mul_right ?_ h5
    rw [← sq, ← h4]
    exact h3
end FloerAnalysis
