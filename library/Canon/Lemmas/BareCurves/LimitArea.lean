/-
The limit of the areas of nearly holomorphic maps.
-/
import Canon.Lemmas.Analysis.FiniteLength
import Canon.Lemmas.BareCurves.AreaGrowth

/-!
# Limits of areas

The limit of the areas of nearly holomorphic maps has no mass along paths of finite length, for the
area over small balls decays faster than their radius.

## Main definition

* `BareCurves.IsLimitArea σ J u P μ`: the measure `μ` on the domain of `u` is the limit of areas.

## Main results

* `BareCurves.IsLimitArea.exists_forall_measure_le_rpow`: the measure over small balls.
* `BareCurves.IsLimitArea.measure_preimage_eq_zero`: the measure over paths of finite length.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {w : X → V} {L : Set X}

/-- The measure `μ` on the domain of `u` is **the limit of the areas** of nearly holomorphic maps
that tend to `u` off `P`. -/
def IsLimitArea (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) (u : BareMap L)
    (P : Finset u.carrier) (μ : Measure u.carrier) : Prop :=
  IsFiniteMeasure μ ∧ ∃ ν : ∀ v : BareMap L, Measure v.carrier,
    (∀ v, IsNearlyHolomorphic σ J v → IsAreaMeasure v σ (ν v)) ∧ ∀ f : X → ℝ, Continuous f →
      Tendsto (fun q => ∫ p, f (q.1.toFun p) ∂ν q.1) (nearly σ J u P) (𝓝 (∫ p, f (u.toFun p) ∂μ))

variable {u : BareMap L} {P : Finset u.carrier} {μ : Measure u.carrier}

omit [FiniteDimensional ℝ E] in
/-- The near maps are nearly holomorphic. -/
theorem eventually_isNearlyHolomorphic :
    ∀ᶠ q in nearly σ J u P, IsNearlyHolomorphic σ J q.1 :=
  eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)

omit [FiniteDimensional ℝ E] in
/-- The areas are bounded near the limit. -/
theorem IsLimitArea.eventually_area_le (h : IsLimitArea σ J u P μ) :
    ∀ᶠ q in nearly σ J u P, area q.1 σ ≤ μ.real univ + 1 := by
  obtain ⟨h0, ν, hν, hf⟩ := h
  have h1 := hf (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  filter_upwards [eventually_isNearlyHolomorphic, h1.eventually (ge_mem_nhds (lt_add_one _))] with q
    hq hq'
  rwa [← (hν q.1 hq).real_univ]

/-- **The limit measure over small balls.** -/
theorem IsLimitArea.exists_forall_measure_le_rpow [(nearly σ J u P).NeBot]
    (h : IsLimitArea σ J u P μ) (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) (hL : IsClosed L) {K : Set X}
    (hK : IsCompact K) (hKL : Disjoint K L) :
    ∃ C, ∃ r₀ > 0, ∀ x ∈ K, ∀ r ∈ Ioc 0 r₀,
      μ.real {p | ‖w (u.toFun p) - w x‖ ≤ r} ≤ C * r ^ (3 / 2 : ℝ) := by
  obtain ⟨C, r₀, hr₀, hC⟩ := BareCurves.exists_forall_measure_le_rpow hw hJ ht hL hK hKL
    (μ.real univ + 1)
  have ha := h.eventually_area_le
  obtain ⟨h0, ν, hν, hf⟩ := h
  have hwc : Continuous w := hw.isEmbedding.continuous
  refine ⟨C * 2 ^ (3 / 2 : ℝ), r₀ / 2, half_pos hr₀, fun x hx r hr => ?_⟩
  -- a cut-off function
  let f (y : X) : ℝ := max 0 (min 1 (2 - ‖w y - w x‖ / r))
  have hfc : Continuous f := by fun_prop
  have hf0 (y) : 0 ≤ f y := le_max_left _ _
  have hf1 (y) : f y ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hint {v : BareMap L} {κ : Measure v.carrier} (hκ : IsFiniteMeasure κ) :
      Integrable (fun p => f (v.toFun p)) κ :=
    (hfc.comp v.continuous_toFun).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : μ.real {p | ‖w (u.toFun p) - w x‖ ≤ r} ≤ ∫ p, f (u.toFun p) ∂μ := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun p => hf0 _) (hint h0) 1
    rw [one_mul] at h1
    refine (measureReal_mono fun p hp => ?_).trans h1
    have h2 : 1 ≤ 2 - ‖w (u.toFun p) - w x‖ / r := by
      have := (div_le_one hr.1).2 hp
      linarith
    exact le_max_of_le_right (le_min le_rfl h2)
  have h2 : ∀ᶠ q in nearly σ J u P,
      ∫ p, f (q.1.toFun p) ∂ν q.1 ≤ C * 2 ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) := by
    filter_upwards [eventually_isNearlyHolomorphic, ha] with q hq hqa
    have := (hν q.1 hq).1
    set B := {p | ‖w (q.1.toFun p) - w x‖ ≤ 2 * r}
    have hB : MeasurableSet B := (isClosed_le (((hwc.comp q.1.continuous_toFun).sub
      continuous_const).norm) continuous_const).measurableSet
    calc ∫ p, f (q.1.toFun p) ∂ν q.1 ≤ ∫ p, B.indicator 1 p ∂ν q.1 := by
          refine integral_mono (hint this) ((integrable_const 1).indicator hB) fun p => ?_
          by_cases hp : p ∈ B
          · simpa [hp] using hf1 _
          · have h2 : 2 ≤ ‖w (q.1.toFun p) - w x‖ / r :=
              (le_div_iff₀ hr.1).2 (not_le.1 hp).le
            simp only [hp, not_false_eq_true, indicator_of_notMem]
            exact max_le le_rfl (min_le_of_right_le (by linarith))
      _ = (ν q.1).real B := integral_indicator_one hB
      _ ≤ C * (2 * r) ^ (3 / 2 : ℝ) := hC q.1 _ hq (hν q.1 hq) hqa x hx _
          ⟨mul_pos two_pos hr.1, by linarith [hr.2]⟩
      _ = _ := by rw [Real.mul_rpow two_pos.le hr.1.le, mul_assoc]
  exact h1.trans (le_of_tendsto (hf f hfc) h2)

/-- **A path of finite length has no mass.** -/
theorem IsLimitArea.measure_preimage_eq_zero [(nearly σ J u P).NeBot]
    (h : IsLimitArea σ J u P μ) (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) (hL : IsClosed L) {c : ℝ → X} {s : Set ℝ}
    (hc : BoundedVariationOn (w ∘ c) s) : μ (u.toFun ⁻¹' (c '' s \ L)) = 0 := by
  have := h.1
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) u.carrier
  refine measure_null_of_locally_null _ fun p hp => ?_
  obtain ⟨K, hK, hpK, hKL⟩ := exists_compact_subset hL.isOpen_compl hp.2
  obtain ⟨C, r₀, hr₀, hC⟩ := h.exists_forall_measure_le_rpow hw hJ ht hL hK
    (disjoint_left.2 fun x hx => hKL hx)
  refine ⟨u.toFun ⁻¹' (c '' s ∩ K), ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (u.continuous_toFun.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hpK))] with q hq
      hq'
    exact ⟨hq.1, interior_subset hq'⟩
  obtain ⟨D, hD, hcover⟩ := hc.exists_cover
  have h1 : ∀ᶠ n : ℕ in atTop, μ.real (u.toFun ⁻¹' (c '' s ∩ K)) ≤
      n * (|C| * (D / n) ^ (3 / 2 : ℝ)) := by
    have h2 : Tendsto (fun n : ℕ => D / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat D
    filter_upwards [eventually_gt_atTop 0, h2.eventually (ge_mem_nhds hr₀)] with n hn hnr
    obtain ⟨i, hi, hi'⟩ := hcover n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    let A (j : ℕ) : Set u.carrier := {p | u.toFun p ∈ K ∧ ∃ t ∈ s, i t = j ∧ c t = u.toFun p}
    have h3 (j : ℕ) : μ.real (A j) ≤ |C| * (D / n) ^ (3 / 2 : ℝ) := by
      have h4 : 0 ≤ (D / n) ^ (3 / 2 : ℝ) := by positivity
      rcases (A j).eq_empty_or_nonempty with h5 | ⟨p, hp, t, ht, htj, htp⟩
      · rw [h5, measureReal_empty]
        positivity
      refine (measureReal_mono fun q hq => ?_).trans ((hC _ hp _ ⟨by positivity, hnr⟩).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) h4))
      obtain ⟨-, t', ht', htj', htq⟩ := hq
      rw [mem_ofPred_eq, ← htp, ← htq, ← dist_eq_norm]
      exact hi' t' ht' t ht (htj'.trans htj.symm)
    have h4 : u.toFun ⁻¹' (c '' s ∩ K) ⊆ ⋃ j ∈ Finset.range n, A j := fun q ⟨⟨t, ht, htq⟩, hq⟩ =>
      mem_iUnion₂.2 ⟨i t, Finset.mem_range.2 (hi t ht), hq, t, ht, rfl, htq⟩
    refine (measureReal_mono h4 (measure_ne_top _ _)).trans ?_
    exact (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h3 j).trans_eq (by simp))
  have h2 : Tendsto (fun n : ℕ => |C| * D * (D / n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h2 := ((tendsto_const_div_atTop_nhds_zero_nat D).rpow_const (p := 1 / 2)
      (Or.inr (by norm_num))).const_mul (|C| * D)
    rwa [Real.zero_rpow (by norm_num), mul_zero] at h2
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).1 ((ge_of_tendsto h2 ?_).antisymm
    measureReal_nonneg)
  filter_upwards [h1, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  refine hn.trans_eq ?_
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
  field_simp

end BareCurves
