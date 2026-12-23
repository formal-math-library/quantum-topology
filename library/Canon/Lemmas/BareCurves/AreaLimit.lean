/-
The areas of nearly holomorphic maps tend to a measure.
-/
import Canon.Lemmas.BareCurves.AreaLimit.LimitMeasure
import Canon.Lemmas.BareCurves.CompactPrimitives
import Canon.Lemmas.BareCurves.NearlyTame
import Canon.Lemmas.BareCurves.Sheets.Stable

/-!
# The areas of nearly holomorphic maps

## Main result

* `BareCurves.exists_areaMeasures`: the areas of nearly holomorphic maps tend to a measure on the
  domain of their limit, also if the limit is not smooth, and no area is lost in nodes.
-/

open Filter Manifold MeasureTheory Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

theorem IsEmbeddedOff.comp {S : Type*} [TopologicalSpace S] {ι κ : Type*} {T : ι → Type*}
    [∀ i, TopologicalSpace (T i)] [∀ i, MeasurableSpace (T i)] {m : ∀ i, Measure (T i)}
    {ψ : ∀ i, S → T i} {P : Set S} {A : ℝ} {l : Filter ι} (h : IsEmbeddedOff m ψ P A l) {a : κ → ι}
    {l' : Filter κ} (ha : Tendsto a l' l) :
    IsEmbeddedOff (fun k => m (a k)) (fun k => ψ (a k)) P A l' :=
  ⟨ha.eventually h.eventually_measure_le, fun W hW hPW =>
    ha.eventually (h.eventually_isOpenEmbedding W hW hPW)⟩

/-- Maps that tend to `u` have their values near those of `u`. -/
theorem eventually_forall_mem {X : Type} [TopologicalSpace X] {L : Set X} {u : BareMap L}
    (P : Finset u.carrier) {O : Set X} (hO : IsOpen O) (h : ∀ p, u.toFun p ∈ O) :
    ∀ᶠ q in u.exactApproach P, ∀ x, q.1.toFun x ∈ O := by
  filter_upwards [eventually_isCloseOff (u := fun q => q.1) (ψ := fun q => q.2)
    (show Tendsto (fun q : Σ v : BareMap L, u.carrier → v.carrier => q) (u.exactApproach P) _ from
      tendsto_id) isOpen_univ (subset_univ _) (hO.preimage continuous_snd) h] with q hq x
  obtain ⟨p, -, hp⟩ := hq.2.2 x (by simp)
  exact hp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- Nearly holomorphic maps near `u` are tame. -/
theorem exists_forall_isApproach {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (u : BareMap (range i)) : ∃ C r, ∃ K : Set X, IsCompact K ∧ ∀ P,
      IsApproach σ w C r u P (nearly σ J u P) ∧ ∀ᶠ q in nearly σ J u P,
        IsNearlyHolomorphic σ J q.1 ∧ IsTameMap σ q.1 w C ∧ ∀ p, q.1.toFun p ∈ K := by
  have := ChartedSpace.locallyCompactSpace E X
  obtain ⟨K, hK, huK⟩ := exists_compact_superset (isCompact_range u.continuous_toFun)
  obtain ⟨C, hC, hCK⟩ := exists_forall_isTameMap_of_isNearlyHolomorphic hJ hσ hw.contMDiff hK
  obtain ⟨r, hr, C', hrK⟩ := exists_forall_hasPrimitiveNear hw hi hc hK
  refine ⟨max C C', r, K, hK, fun P => ⟨⟨hw.contMDiff, hC.trans (le_max_left _ _), hr, inf_le_left,
    fun p => (hrK _ (interior_subset (huK ⟨p, rfl⟩))).of_near (le_max_right _ _) (by simp)⟩, ?_⟩⟩
  filter_upwards [(eventually_forall_mem P isOpen_interior fun p => huK ⟨p, rfl⟩).filter_mono
    inf_le_left, mem_inf_of_right (mem_principal_self _)] with q h1 h2
  have h3 := hCK q.1 h2 fun p => interior_subset (h1 p)
  exact ⟨h2, ⟨h3.1, h3.2, fun p => (h3.3 p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (h3.2 p))⟩, fun p => interior_subset (h1 p)⟩

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- **The areas of nearly holomorphic maps** tend to a measure on the domain of their limit, also if
the limit is not smooth, and no area is lost at the points of `P`. -/
theorem exists_areaMeasures (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) :
    ∃ μ : ℝ → ∀ u : BareMap (range i), Measure u.carrier, HasLimits σ J μ ∧
      ∀ t (u : BareMap (range i)), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
        (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u) := by
  -- the areas of smooth maps
  have h1 : ∀ t (v : BareMap (range i)), ∃ μ : Measure v.carrier, IsFiniteMeasure μ ∧
      (ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun → (∀ p, 0 ≤ areaDensity (σ t) v p) →
        IsAreaMeasure v (σ t) μ) := fun t v => by
    by_cases h : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun ∧ ∀ p, 0 ≤ areaDensity (σ t) v p
    · obtain ⟨μ, hμ⟩ := (isTameMap_zero h.1 h.2).exists_isAreaMeasure
      exact ⟨μ, hμ.1, fun _ _ => hμ⟩
    · exact ⟨0, inferInstance, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose m _ hm using h1
  have hJ' : ∀ t, IsAlmostComplexStructure (J t) := fun t => by
    obtain ⟨O, hO, h, -⟩ := hJ t
    exact h t (mem_of_mem_nhds hO)
  choose C r K hK hCr using fun t u => exists_forall_isApproach hw (hJ' t) (hσ t) (hi t) hc u
  choose μ hμ hμm hμP using fun t u => exists_limitMeasure (m := m t) (fun P => (hCr t u P).1)
    (fun P => (hCr t u P).2.mono fun q hq => hq.2.1) (hm t)
  refine ⟨μ, ⟨hμ, fun t u P ι l a hl f g B hf hfB hgB hg hfg => ?_⟩,
    fun t u hu hd => hμm t u hu hd ▸ hm t u hu hd⟩
  obtain ⟨Q, hPQ, hμQ, hQ⟩ := hμP t u P
  have hF := (hCr t u P).1.mono hPQ
  have ht := (hCr t u P).2.mono fun q hq => hq.2.1
  have hmt := ht.mono fun q hq => hm t q.1 hq.contMDiff hq.density_nonneg
  obtain ⟨A, hA⟩ := hF.exists_hasBoundedEnergy ht hmt
  have hl' : Tendsto (fun k => (a k).2) l (nearly (σ t) (J t) u P) := tendsto_snd.comp hl
  have hE := (hF.isEmbeddedOff hA).comp hl'
  have hB := le_max_right B 0
  have hfB' := fun k x => (hfB k x).trans (le_max_left B 0)
  have : TopologicalSpace.MetrizableSpace u.carrier := Manifold.metrizableSpace (𝓡∂ 2) u.carrier
  have h2 : Tendsto (fun k => ∫ x, f k x ∂(m t (a k).2.1)) l (𝓝 (∫ p, g p ∂μ t u)) := by
    have := hμ t u
    refine hE.tendsto_integral Q.finite_toSet.isClosed hμQ (fun k hk hkQ => (hQ k hk hkQ).comp hl')
      (fun ε hε => ?_) hB hf hfB' (fun p => (hgB p).trans (le_max_left B 0))
        (hg.mono (compl_subset_compl.2 (Finset.coe_subset.2 hPQ)))
          fun O hO hQO => hfg O hO ((Finset.coe_subset.2 hPQ).trans hQO)
    obtain ⟨W, hW, hQW, hWl⟩ := hF.exists_measure_le ht hmt hε
    exact ⟨W, hW, hQW, hl'.eventually hWl⟩
  -- the forms for parameters near `t`
  refine h2.congr_dist (Metric.tendsto_nhds.2 fun δ hδ => ?_)
  obtain ⟨c, hc, hc1, hcδ⟩ : ∃ c > 0, c ≤ 1 ∧ 3 * c * max B 0 * |A| < δ := by
    have h3 : 0 ≤ 3 * max B 0 * |A| := by positivity
    refine ⟨min 1 (δ / (3 * max B 0 * |A| + 1)), lt_min one_pos (by positivity),
      min_le_left _ _, ?_⟩
    have h4 := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (δ / (3 * max B 0 * |A| + 1)))
    have h5 : 0 < min 1 (δ / (3 * max B 0 * |A| + 1)) := lt_min one_pos (by positivity)
    linarith
  filter_upwards [(tendsto_fst.comp hl).eventually (hσ' t (K t u) (hK t u) (c / 14)
    (by positivity)), hl'.eventually (hCr t u P).2, hl'.eventually hA.eventually_isAreaMeasure]
    with k h3 ⟨h4, h5, h6⟩ h7
  have h8 : ∀ p, |areaDensity (σ (a k).1) (a k).2.1 p - areaDensity (σ t) (a k).2.1 p| ≤
      c * areaDensity (σ t) (a k).2.1 p := fun p => by
    have h9 := h4.abs_areaDensity_sub_le (hJ' t) (hσ t) (by positivity) p (h3 _ (h6 p))
    rwa [div_mul_cancel₀ c (by norm_num)] at h9
  have h9 : ∀ p, 0 ≤ areaDensity (σ (a k).1) (a k).2.1 p := fun p => by
    linarith [(abs_le.1 (h8 p)).1, mul_le_of_le_one_left (h5.density_nonneg p) hc1]
  have h10 := abs_integral_sub_le_of_areaDensity h5.contMDiff h7.1
    (hm (a k).1 (a k).2.1 h5.contMDiff h9) hc.le h8 (hf k) hB (hfB' k)
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq,
    hμm (a k).1 (a k).2.1 h5.contMDiff h9]
  exact h10.trans_lt ((mul_le_mul_of_nonneg_left (h7.2.trans (le_abs_self A))
    (by positivity)).trans_lt hcδ)

end BareCurves
