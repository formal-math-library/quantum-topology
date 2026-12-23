/-
Points of the plane have capacity zero for operators of the first order.
-/
import Canon.Lemmas.Analysis.SquareDensity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Points have capacity zero

A square-integrable field of linear forms on a closed set of the plane that is orthogonal to the
values of an operator of the first order at the fields that vanish near finitely many points is
orthogonal to all its values.  So these values are dense in the mean square if all values are.

## Main result

* `MeasureTheory.exists_integral_firstOrder_sub_sq_le`: **density away from finitely many points**.
-/

open Filter Metric Set
open scoped ContDiff ENNReal Topology

namespace MeasureTheory

variable {s : Set (ℝ × ℝ)}

/-- The mean of a square-integrable field over a small disc is small compared to the inverse of its
radius. -/
private theorem exists_setIntegral_ball_le {F : Type*} [NormedAddCommGroup F] {w : ℝ × ℝ → F}
    (hw : MemLp w 2 (volume.restrict s)) (z : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r > 0, r ≤ r₀ → ∫ q in ball z r, ‖w q‖ ∂(volume.restrict s) ≤ ε * r := by
  obtain ⟨δ, hδ, hδw⟩ := hw.eLpNorm_indicator_le one_le_two ENNReal.ofNat_ne_top (half_pos hε)
  refine ⟨min 1 (δ / 4), by positivity, fun r hr hr0 => ?_⟩
  have h1 : volume (ball z r) = ENNReal.ofReal (2 * r) ^ 2 := by
    rw [← ball_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_ball,
      Real.volume_ball, sq]
  have h2 : volume.restrict s (ball z r) ≤ ENNReal.ofReal (2 * r) ^ 2 :=
    (Measure.restrict_apply_le _ _).trans h1.le
  have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
    (hw.1.restrict (s := ball z r))
  have h4 := hδw (ball z r) measurableSet_ball (h2.trans (by
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [hr0.trans (min_le_left _ _), hr0.trans (min_le_right _ _)]))
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball] at h4
  have h5 : eLpNorm w 1 ((volume.restrict s).restrict (ball z r)) ≤ ENNReal.ofReal (ε * r) := by
    refine h3.trans ((mul_le_mul' h4 (ENNReal.rpow_le_rpow
      ((Measure.restrict_apply_univ _).trans_le h2) (by norm_num))).trans (le_of_eq ?_))
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      Nat.cast_ofNat, show (2 : ℝ) * (1 / 1 - 1 / 2) = 1 by norm_num, ENNReal.rpow_one,
      ← ENNReal.ofReal_mul (half_pos hε).le]
    congr 1
    ring
  rw [integral_norm_eq_lintegral_enorm hw.1.restrict, ← eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h5

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P P' Q : ℝ × ℝ → E →L[ℝ] F} {η : ℝ × ℝ → E}

/-- The values of an operator of the first order at smooth fields with compact support are
square-integrable. -/
private theorem memLp_firstOrder (hs : IsClosed s) (hP : ContinuousOn P s)
    (hP' : ContinuousOn P' s) (hQ : ContinuousOn Q s) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) :
    MemLp (fun q => P q (fderiv ℝ η q (1, 0)) + P' q (fderiv ℝ η q (0, 1)) + Q q (η q)) 2
      (volume.restrict s) := by
  have hK : IsCompact (tsupport η ∩ s) := hηc.isCompact.inter_right hs
  have h1 (v : ℝ × ℝ) : ContinuousOn (fun q => fderiv ℝ η q v) s :=
    ((hη.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hc : ContinuousOn (fun q => P q (fderiv ℝ η q (1, 0)) + P' q (fderiv ℝ η q (0, 1)) +
      Q q (η q)) s :=
    ((hP.clm_apply (h1 (1, 0))).add (hP'.clm_apply (h1 (0, 1)))).add
      (hQ.clm_apply hη.continuous.continuousOn)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono inter_subset_right)
  refine (memLp_indicator_const 2 hK.measurableSet C (.inr
    ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top).ne)).mono
      (hc.aestronglyMeasurable hs.measurableSet) ?_
  refine (ae_restrict_iff' hs.measurableSet).2 (.of_forall fun q hq => ?_)
  by_cases h : q ∈ tsupport η
  · rw [indicator_of_mem (show q ∈ tsupport η ∩ s from ⟨h, hq⟩)]
    exact (hC q ⟨h, hq⟩).trans (le_abs_self C)
  · have h2 : fderiv ℝ η q = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
      h (tsupport_fderiv_subset ℝ h')
    simp [h2, image_eq_zero_of_notMem_tsupport h]

/-- A smooth field with compact support agrees near a point with fields that live in small discs,
with values of the size of the inverse of the radius. -/
private theorem exists_small (hs : IsClosed s) (hP : ContinuousOn P s) (hP' : ContinuousOn P' s)
    (hQ : ContinuousOn Q s) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (z : ℝ × ℝ) :
    ∃ K : ℝ, ∀ r > 0, r ≤ 1 → ∃ β : ℝ × ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ᶠ q in 𝓝 z, β q = 1) ∧
      ∀ q ∈ s, ‖P q (fderiv ℝ (fun q => β q • η q) q (1, 0)) +
        P' q (fderiv ℝ (fun q => β q • η q) q (0, 1)) + Q q (β q • η q)‖ ≤
          (ball z r).indicator (fun _ => K / r) q := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨M, hM⟩ := (b.contDiff (n := 1)).continuous_fderiv one_ne_zero
    |>.bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  obtain ⟨C, hC⟩ := hη.continuous.bounded_above_of_compact_support hηc
  obtain ⟨C', hC'⟩ := (hη.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hηc.fderiv ℝ)
  have hK : IsCompact (closedBall z 1 ∩ s) := (isCompact_closedBall z 1).inter_right hs
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn (hP.mono inter_subset_right)
  obtain ⟨a', ha'⟩ := hK.exists_bound_of_continuousOn (hP'.mono inter_subset_right)
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn (hQ.mono inter_subset_right)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hC0' : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  refine ⟨(|a| + |a'|) * (C' + M * C) + |c| * C, fun r hr hr1 => ?_⟩
  set β : ℝ × ℝ → ℝ := fun q => b (r⁻¹ • (q - z)) with hβ
  have hβs : ContDiff ℝ ∞ β := b.contDiff.comp (by fun_prop)
  have hβd (q : ℝ × ℝ) : ‖fderiv ℝ β q‖ ≤ M / r := by
    have h1 : HasFDerivAt β ((fderiv ℝ b (r⁻¹ • (q - z))).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
      ((b.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp q
        (((hasFDerivAt_id q).sub_const z).const_smul r⁻¹)
    rw [h1.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM _) hr.le
  refine ⟨β, hβs, ?_, fun q hq => ?_⟩
  · exact ((by fun_prop : Continuous fun q => r⁻¹ • (q - z)).tendsto' z 0 (by simp)).eventually
      b.eventuallyEq_one
  by_cases hqr : q ∈ ball z r
  · have h1 : ‖fderiv ℝ (fun q => β q • η q) q‖ ≤ C' + M / r * C := by
      rw [fderiv_fun_smul (hβs.differentiable (by simp) q) (hη.differentiable (by simp) q)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg b.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (hC' q)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hβd q) (hC q) (norm_nonneg _) (by positivity)
    have h2 : ‖β q • η q‖ ≤ C := by
      rw [norm_smul, Real.norm_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (hC q)
    have hqK : q ∈ closedBall z 1 ∩ s := ⟨(mem_ball.1 hqr).le.trans hr1, hq⟩
    rw [indicator_of_mem hqr]
    have h3 (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ (fun q => β q • η q) q v‖ ≤ C' + M / r * C :=
      (ContinuousLinearMap.le_of_opNorm_le_of_le _ h1 hv).trans_eq (mul_one _)
    calc _ ≤ |a| * (C' + M / r * C) + |a'| * (C' + M / r * C) + |c| * C :=
          norm_add₃_le.trans (add_le_add (add_le_add
            ((P q).le_of_opNorm_le_of_le ((ha q hqK).trans (le_abs_self a)) (h3 _ (by simp)))
            ((P' q).le_of_opNorm_le_of_le ((ha' q hqK).trans (le_abs_self a')) (h3 _ (by simp))))
            ((Q q).le_of_opNorm_le_of_le ((hc q hqK).trans (le_abs_self c)) h2))
      _ ≤ |a| * (C' / r + M / r * C) + |a'| * (C' / r + M / r * C) + |c| * C / r := by
          have h5 := le_div_self hC0' hr hr1
          have h6 := le_div_self (mul_nonneg (abs_nonneg c) hC0) hr hr1
          gcongr
      _ = _ := by ring
  · have h1 : (fun q => β q • η q) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(isOpen_lt (continuous_const (y := r / 2)) (continuous_id.dist
        (continuous_const (y := z)))).mem_nhds ((half_lt_self hr).trans_le (not_lt.1 hqr))]
        with q' hq'
      refine (congrArg (· • η q') (b.zero_of_le_dist ?_)).trans (zero_smul ℝ _)
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm,
        inv_mul_eq_div, le_div_iff₀ hr]
      exact le_of_eq_of_le (by ring) (le_of_lt hq')
    rw [h1.fderiv_eq, h1.eq_of_nhds]
    simp [indicator_of_notMem hqr]

/-- The pairing of square-integrable fields is integrable. -/
private theorem integrable_apply {μ : Measure (ℝ × ℝ)} {w : ℝ × ℝ → E →L[ℝ] ℝ} {f : ℝ × ℝ → E}
    (hw : MemLp w 2 μ) (hf : MemLp f 2 μ) : Integrable (fun q => w q (f q)) μ :=
  memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hw hf)

variable {N : Submodule ℝ (ℝ × ℝ → E)} {Z : Set (ℝ × ℝ)}

/-- A square-integrable field of linear forms that is orthogonal to the values at the fields that
vanish near finitely many points is orthogonal to all values. -/
private theorem integral_firstOrder_eq_zero (hs : IsClosed s) (hP : ContinuousOn P s)
    (hP' : ContinuousOn P' s) (hQ : ContinuousOn Q s) {w : ℝ × ℝ → F →L[ℝ] ℝ}
    (hw : MemLp w 2 (volume.restrict s)) (hN : ∀ η ∈ N, ContDiff ℝ ∞ η ∧ HasCompactSupport η)
    (hNβ : ∀ β : ℝ × ℝ → ℝ, ContDiff ℝ ∞ β → ∀ η ∈ N, (fun q => β q • η q) ∈ N) (hZ : Z.Finite)
    (h : ∀ η ∈ N, (∀ q ∈ Z, ∀ᶠ q' in 𝓝 q, η q' = 0) →
      ∫ q in s, w q (P q (fderiv ℝ η q (1, 0)) + P' q (fderiv ℝ η q (0, 1)) + Q q (η q)) = 0)
    (hη : η ∈ N) :
    ∫ q in s, w q (P q (fderiv ℝ η q (1, 0)) + P' q (fderiv ℝ η q (0, 1)) + Q q (η q)) = 0 := by
  induction Z, hZ using Set.Finite.induction_on generalizing η with
  | empty => exact h η hη (by simp)
  | @insert z Z _ _ ih =>
    refine ih (fun η hη hηZ => ?_) hη
    obtain ⟨hηs, hηc⟩ := hN η hη
    obtain ⟨K, hK⟩ := exists_small hs hP hP' hQ hηs hηc z
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨r₀, hr₀, hw₀⟩ := exists_setIntegral_ball_le hw z (ε := ε / (|K| + 1)) (by positivity)
    obtain ⟨β, hβ, hβ1, hβK⟩ := hK (min r₀ 1) (by positivity) (min_le_right _ _)
    set r := min r₀ 1
    have hr : 0 < r := by positivity
    obtain ⟨hβη, hβc⟩ := hN _ (hNβ β hβ η hη)
    have h1 := h _ (hNβ (fun q => 1 - β q) (contDiff_const.sub hβ) η hη) fun q hq => by
      rcases hq with rfl | hq
      · exact hβ1.mono fun q' hq' => by simp [hq']
      · exact (hηZ q hq).mono fun q' hq' => by simp [hq']
    have h2 := integrable_apply hw (memLp_firstOrder hs hP hP' hQ hηs hηc)
    have h3 := integrable_apply hw (memLp_firstOrder hs hP hP' hQ hβη hβc)
    have h4 : ∫ q in s, w q (P q (fderiv ℝ η q (1, 0)) + P' q (fderiv ℝ η q (0, 1)) + Q q (η q)) =
        ∫ q in s, w q (P q (fderiv ℝ (fun q => β q • η q) q (1, 0)) +
          P' q (fderiv ℝ (fun q => β q • η q) q (0, 1)) + Q q (β q • η q)) := by
      refine sub_eq_zero.1 ((integral_sub h2 h3).symm.trans (Eq.trans ?_ h1))
      refine integral_congr_ae (.of_forall fun q => ?_)
      simp only [sub_smul, one_smul, fderiv_fun_sub (hηs.differentiable (by simp) q)
        (hβη.differentiable (by simp) q), map_sub, map_add, sub_apply]
      ring
    have : IsFiniteMeasure ((volume.restrict s).restrict (ball z r)) :=
      isFiniteMeasure_restrict.2 ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne
    have h5 : IntegrableOn (fun q => ‖w q‖ * (|K| / r)) (ball z r) (volume.restrict s) :=
      ((hw.restrict _).integrable one_le_two).norm.mul_const _
    rw [h4, zero_add]
    refine (norm_integral_le_of_norm_le (h5.integrable_indicator measurableSet_ball)
      ((ae_restrict_iff' hs.measurableSet).2 (.of_forall fun q hq => ?_))).trans ?_
    · refine ((w q).le_of_opNorm_le_of_le le_rfl (hβK q hq)).trans ?_
      by_cases hqr : q ∈ ball z r
      · rw [indicator_of_mem hqr, indicator_of_mem hqr]
        gcongr
        exact le_abs_self K
      · simp [indicator_of_notMem hqr]
    · rw [integral_indicator measurableSet_ball, integral_mul_const]
      calc _ ≤ ε / (|K| + 1) * r * (|K| / r) := by
            gcongr
            exact hw₀ r hr (min_le_left _ _)
        _ = ε * (|K| / (|K| + 1)) := by field_simp
        _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))

/-- **Density away from finitely many points.** If no field of linear forms is orthogonal to the
values of an operator of the first order and to finitely many functions `ψ i`, these functions and
the values at the fields that vanish near finitely many points span a dense space. -/
theorem exists_integral_firstOrder_sub_sq_le [FiniteDimensional ℝ F] (hs : IsClosed s)
    (hP : ContinuousOn P s) (hP' : ContinuousOn P' s) (hQ : ContinuousOn Q s)
    (hN : ∀ η ∈ N, ContDiff ℝ ∞ η ∧ HasCompactSupport η)
    (hNβ : ∀ β : ℝ × ℝ → ℝ, ContDiff ℝ ∞ β → ∀ η ∈ N, (fun q => β q • η q) ∈ N) {ι : Type*}
    [Fintype ι] {ψ : ι → ℝ × ℝ → F} (hψ : ∀ i, MemLp (ψ i) 2 (volume.restrict s)) (hZ : Z.Finite)
    (h : ∀ w : ℝ × ℝ → F →L[ℝ] ℝ, MemLp w 2 (volume.restrict s) →
      (∀ η ∈ N, ∫ q in s, w q (P q (fderiv ℝ η q (1, 0)) + P' q (fderiv ℝ η q (0, 1)) +
        Q q (η q)) = 0) → (∀ i, ∫ q in s, w q (ψ i q) = 0) → w =ᵐ[volume.restrict s] 0)
    {f : ℝ × ℝ → F} (hf : MemLp f 2 (volume.restrict s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ N, (∀ q ∈ Z, ∀ᶠ q' in 𝓝 q, η q' = 0) ∧ ∃ c : ι → ℝ,
      ∫ q in s, ‖P q (fderiv ℝ η q (1, 0)) + P' q (fderiv ℝ η q (0, 1)) + Q q (η q) +
        ∑ i, c i • ψ i q - f q‖ ^ 2 ≤ ε := by
  classical
  let K : Submodule ℝ (ℝ × ℝ → F) :=
    { carrier := {u | ∃ η ∈ N, (∀ q ∈ Z, ∀ᶠ q' in 𝓝 q, η q' = 0) ∧ ∃ c : ι → ℝ,
        u = fun q => P q (fderiv ℝ η q (1, 0)) + P' q (fderiv ℝ η q (0, 1)) + Q q (η q) +
          ∑ i, c i • ψ i q}
      zero_mem' := ⟨0, N.zero_mem, fun _ _ => .of_forall fun _ => rfl, 0, funext fun q => by simp⟩
      add_mem' := by
        rintro _ _ ⟨η, hη, hZ, c, rfl⟩ ⟨η', hη', hZ', c', rfl⟩
        refine ⟨η + η', N.add_mem hη hη', fun q hq => ?_, c + c', funext fun q => ?_⟩
        · filter_upwards [hZ q hq, hZ' q hq] with q' h1 h2
          simp [h1, h2]
        · simp only [fderiv_add ((hN η hη).1.differentiable (by simp) q)
            ((hN η' hη').1.differentiable (by simp) q), Pi.add_apply, map_add, add_apply, add_smul,
            Finset.sum_add_distrib]
          abel
      smul_mem' := by
        rintro b _ ⟨η, hη, hZ, c, rfl⟩
        refine ⟨b • η, N.smul_mem b hη, fun q hq => (hZ q hq).mono fun q' h1 => by simp [h1],
          b • c, funext fun q => ?_⟩
        simp only [fderiv_const_smul ((hN η hη).1.differentiable (by simp) q), Pi.smul_apply,
          map_smul, smul_add, smul_apply, Finset.smul_sum, smul_assoc] }
  have hK : ∀ u ∈ K, MemLp u 2 (volume.restrict s) := by
    rintro _ ⟨η, hη, -, c, rfl⟩
    exact (memLp_firstOrder hs hP hP' hQ (hN η hη).1 (hN η hη).2).add
      (memLp_finsetSum _ fun i _ => (hψ i).const_smul (c i))
  obtain ⟨_, ⟨η, hη, hηZ, c, rfl⟩, hle⟩ := exists_integral_norm_sub_sq_le hK
    (fun w hw h0 => h w hw (fun η hη => integral_firstOrder_eq_zero hs hP hP' hQ hw hN hNβ hZ
      (fun η hη hηZ => by simpa using h0 _ ⟨η, hη, hηZ, 0, rfl⟩) hη) fun i => by
        simpa [Pi.single_apply, ite_smul] using
          h0 _ ⟨0, N.zero_mem, fun _ _ => .of_forall fun _ => rfl, Pi.single i 1, rfl⟩) hf hε
  exact ⟨η, hη, hηZ, c, hle⟩

end MeasureTheory
