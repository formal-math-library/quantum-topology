/-
Lifts of paths near a complete end of a hyperbolic structure.
-/
import Canon.Lemmas.DehnSurgeryCompleteness.CuspEnd
import Canon.Lemmas.DehnSurgeryCompleteness.TubeSection
import Canon.Lemmas.Hyperbolic.CuspTorus

/-!
# Lifts of paths near a complete end

Let `P` be a hyperbolic structure on a hyperbolic 3-manifold that is complete near a cusp, as a
metric space. A path of finite length that starts at the developed image of a point above some
height over the cusp has a lift above this height, or its lift comes down to this height. Far enough
inside the cusp the second case does not occur for the paths whose length has a given bound. So the
developing map has sections over convex sets that are disjoint from the developed image of the
points of this height.

## Main results

* `ComparisonTheorems.CompleteEnd.exists_forall_exists_isLift`: far inside the cusp there is room for
  every path of a given length.
* `ComparisonTheorems.CompleteEnd.exists_section`: sections of the developing map over convex sets.
-/

open Set Topology Filter unitInterval
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups ENNReal NNReal

namespace ComparisonTheorems.CompleteEnd

/-- If the Cauchy sequences in a set converge, the closure of the set is complete. -/
theorem isComplete_closure_of_forall_cauchySeq {α : Type*} [PseudoMetricSpace α] {R : Set α}
    (hR : ∀ u : ℕ → α, (∀ n, u n ∈ R) → CauchySeq u → ∃ x, Tendsto u atTop (𝓝 x)) :
    IsComplete (closure R) := by
  rw [← completeSpace_coe_iff_isComplete]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose v hvR hv using fun n : ℕ => Metric.mem_closure_iff.1 (u n).2 (1 / (n + 1)) (by positivity)
  have hd : Tendsto (fun n => dist (u n : α) (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hv n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hu' : CauchySeq fun n => (u n : α) := hu.map uniformContinuous_subtype_val
  have hv' : CauchySeq v := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu' (ε / 3) (by positivity)
    obtain ⟨N', hN'⟩ := eventually_atTop.1 (hd.eventually_lt_const (show 0 < ε / 3 by positivity))
    refine ⟨max N N', fun i hi j hj => ?_⟩
    have h1 := hN i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
    have h2 := hN' i ((le_max_right _ _).trans hi)
    have h3 := hN' j ((le_max_right _ _).trans hj)
    have h4 := dist_triangle4 (v i) (u i) (u j) (v j)
    rw [dist_comm (v i) (u i : α)] at h4
    linarith
  obtain ⟨x, hx⟩ := hR v hvR hv'
  have hux : Tendsto (fun n => (u n : α)) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle _ (v n) x) ?_)
    have h := hd.add (tendsto_iff_dist_tendsto_zero.1 hx)
    rwa [add_zero] at h
  exact ⟨⟨x, mem_closure_of_tendsto hx (Eventually.of_forall hvR)⟩,
    Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.2 hux⟩

/-- **End points of Lipschitz paths.** Let Lipschitz paths with a common constant run in a complete
set of a locally compact metric space. If their initial points converge along an ultrafilter, then
so do their end points. -/
theorem exists_tendsto_one_of_lipschitzOnWith {α ι : Type*} [PseudoMetricSpace α]
    [WeaklyLocallyCompactSpace α] (U : Ultrafilter ι) {R : Set α} (hR : IsComplete R)
    {c : ι → ℝ → α} {L : ℝ≥0} (hc : ∀ i, LipschitzOnWith L (c i) (Icc 0 1))
    (hcR : ∀ i, MapsTo (c i) (Icc 0 1) R) {x : α} (hx : Tendsto (fun i => c i 0) U (𝓝 x)) :
    ∃ y, Tendsto (fun i => c i 1) U (𝓝 y) := by
  have hd : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ∀ ε, |s - s'| < ε / (L + 1) →
      dist (c i s) (c i s') < ε := fun i s hs s' hs' ε h => by
    have hL : (0 : ℝ) < L + 1 := by positivity
    have h1 := (hc i).dist_le_mul s hs s' hs'
    rw [Real.dist_eq] at h1
    rw [lt_div_iff₀ hL] at h
    nlinarith [abs_nonneg (s - s')]
  refine IsClosed.Icc_subset_of_forall_exists_gt
    (s := {s | ∃ y, Tendsto (fun i => c i s) U (𝓝 y)}) ?_ ⟨x, hx⟩ (fun s hs y hy => ?_)
    (right_mem_Icc.2 zero_le_one)
  · refine isClosed_of_closure_subset fun s hs => ?_
    have hs1 : s ∈ Icc (0 : ℝ) 1 := isClosed_Icc.closure_subset_iff.2 inter_subset_right hs
    refine ⟨?_, hs1⟩
    have hcau : Cauchy (map (fun i => c i s) U) := by
      refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨s', ⟨⟨y, hy⟩, hs'⟩, hss'⟩ := Metric.mem_closure_iff.1 hs (ε / 4 / (L + 1))
        (by positivity)
      refine ⟨Metric.ball y (ε / 2), ?_, fun a ha b hb => ?_⟩
      · show ∀ᶠ i in U, c i s ∈ Metric.ball y (ε / 2)
        filter_upwards [hy (Metric.ball_mem_nhds y (show 0 < ε / 4 by positivity))] with i hi
        have h1 := hd i s hs1 s' hs' _ hss'
        have h2 := dist_triangle (c i s) (c i s') y
        have h3 : dist (c i s') y < ε / 4 := hi
        exact Metric.mem_ball.2 (by linarith)
      · have h1 := dist_triangle_right a b y
        have h2 : dist a y < ε / 2 := ha
        have h3 : dist b y < ε / 2 := hb
        linarith
    obtain ⟨y, -, hy⟩ := hR _ hcau (le_principal_iff.2
      (mem_map.2 (Eventually.of_forall fun i => hcR i hs1)))
    exact ⟨y, hy⟩
  · obtain ⟨⟨z, hz⟩, hs⟩ := hs
    obtain ⟨r, hr, hK⟩ := Metric.exists_isCompact_closedBall z
    have hL : (0 : ℝ) < L + 1 := by positivity
    have hδ : 0 < r / 4 / (L + 1) := by positivity
    obtain ⟨s', hs', hss'⟩ : ∃ s' ∈ Ioc s (min y 1), s' < s + r / 4 / (L + 1) := by
      refine ⟨min (min y 1) (s + r / 4 / (L + 1) / 2), ⟨?_, min_le_left _ _⟩, ?_⟩
      · exact lt_min (lt_min hy hs.2) (by linarith)
      · exact (min_le_right _ _).trans_lt (by linarith)
    refine ⟨s', ?_, hs'.1, hs'.2.trans (min_le_left _ _)⟩
    have hev : ∀ᶠ i in U, c i s' ∈ Metric.closedBall z r := by
      filter_upwards [hz (Metric.ball_mem_nhds z (show 0 < r / 4 by positivity))] with i hi
      have h1 := hd i s ⟨hs.1, hs.2.le⟩ s' ⟨hs.1.trans hs'.1.le, hs'.2.trans (min_le_right _ _)⟩
        (r / 4) (by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hs'.1)]; linarith)
      have h2 := dist_triangle_left (c i s') z (c i s)
      have h3 : dist (c i s) z < r / 4 := hi
      exact Metric.mem_closedBall.2 (by linarith)
    obtain ⟨w, -, hw⟩ := hK.ultrafilter_le_nhds (U.map fun i => c i s') (le_principal_iff.2 hev)
    exact ⟨w, hw⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g : SL(2, ℂ)} {z₁ z₂ : ℂ}

/-- Let a hyperbolic structure be complete near a cusp. A path above some height that develops to a
Lipschitz path of finite length has an end point. -/
theorem exists_tendsto_nhdsLT (h : P.IsCompleteNear m l) (hz : LinearIndependent ℝ ![z₁, z₂])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₁ p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₂ p) {T : ℝ} (hT : 0 < T)
    {a c : ℝ → Hyperbolic.UpperHalfSpace} {t : ℝ} {L : ℝ≥0} (ht : 0 < t)
    (ha : ContinuousOn a (Ico 0 t)) (hac : ∀ s ∈ Ico 0 t, P.dev (a s) = c s)
    (hc : LipschitzOnWith L c (Icc 0 t)) (haT : ∀ s ∈ Ico 0 t, T < (g⁻¹ • a s).t) :
    ∃ q, Tendsto a (𝓝[<] t) (𝓝 q) := by
  obtain ⟨g₁, g₂, N, h2, h1, hmN, -, hN⟩ := h
  obtain ⟨T₂, -, hT₂⟩ := exists_forall_lt_t_smul_mem_horoball (hz.ne_zero 0) hm h2 h1 hmN
  -- the path in the opposite direction
  have hmem : ∀ w ∈ Ioc 0 t, t - w ∈ Ico 0 t := fun w hw =>
    ⟨sub_nonneg.2 hw.2, sub_lt_self t hw.1⟩
  have ha' : ContinuousOn (fun w => a (t - w)) (Ioc 0 t) :=
    ha.comp (by fun_prop) hmem
  have hc' : ∀ w ∈ Icc 0 t, ∀ w' ∈ Icc 0 t, dist (c (t - w)) (c (t - w')) ≤ L * |w - w'| :=
    fun w hw w' hw' => by
      have h := hc.dist_le_mul (t - w) ⟨sub_nonneg.2 hw.2, sub_le_self t hw.1⟩ (t - w')
        ⟨sub_nonneg.2 hw'.2, sub_le_self t hw'.1⟩
      rwa [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] at h
  obtain ⟨v, y, hv, hv0, hy⟩ := exists_seq_tendsto_proj (a := fun w => a (t - w)) hz hm hl hT
    (fun p hp => h2 (hT₂ p hp)) hN ht L.coe_nonneg ha' (fun w hw => hac _ (hmem w hw)) hc'
    fun w hw => haT _ (hmem w hw)
  obtain ⟨q, hq⟩ := exists_tendsto_of_seq L.coe_nonneg ha' (fun w hw => hac _ (hmem w hw)) hc' hv
    hv0 hy
  refine ⟨q, (hq.comp (f := fun s => t - s) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)).congr fun s => ?_⟩
  · have h3 : Continuous fun s : ℝ => t - s := by fun_prop
    have h4 := h3.tendsto t
    rw [sub_self] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.2 (mem_Iio.1 hs)
  · simp

/-- A Lipschitz path that starts at the image of a point above the height `T` has a lift above this
height, or its lift comes down to the height `T`. -/
theorem exists_isLift_or_exists_t_eq (h : P.IsCompleteNear m l)
    (hz : LinearIndependent ℝ ![z₁, z₂])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₁ p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₂ p) {T : ℝ} (hT : 0 < T)
    {p : Hyperbolic.UpperHalfSpace} (hp : T < (g⁻¹ • p).t) {c : ℝ → Hyperbolic.UpperHalfSpace}
    {L : ℝ≥0} (hcc : Continuous c) (hc : LipschitzOnWith L c (Icc 0 1)) (h0 : P.dev p = c 0) :
    (∃ a, ChecksPathLifts.IsLift P.dev c p 1 a ∧ ∀ s ∈ Icc (0 : ℝ) 1, T < (g⁻¹ • a s).t) ∨
      ∃ t ∈ Ioc (0 : ℝ) 1, ∃ a, ChecksPathLifts.IsLift P.dev c p t a ∧
        (∀ s ∈ Ico 0 t, T < (g⁻¹ • a s).t) ∧ (g⁻¹ • a t).t = T := by
  refine or_iff_not_imp_right.2 fun hne => ?_
  have hg : Continuous fun q : Hyperbolic.UpperHalfSpace => (g⁻¹ • q).t :=
    (continuous_snd.comp continuous_coords).comp (moebius g⁻¹).continuous
  have hU : IsOpen {q : Hyperbolic.UpperHalfSpace | T < (g⁻¹ • q).t} :=
    isOpen_lt continuous_const hg
  have hlim : ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ a : ℝ → {q : Hyperbolic.UpperHalfSpace | T < (g⁻¹ • q).t}, ContinuousOn a (Ico 0 t) →
        a 0 = ⟨p, hp⟩ → (∀ s ∈ Ico 0 t, P.dev (a s) = c s) → ∃ q, Tendsto a (𝓝[<] t) (𝓝 q) := by
    intro t ht a ha ha0 hac
    have ha' : ContinuousOn (fun s => (a s : Hyperbolic.UpperHalfSpace)) (Ico 0 t) :=
      continuous_subtype_val.comp_continuousOn ha
    obtain ⟨q, hq⟩ := exists_tendsto_nhdsLT h hz hm hl hT ht.1 ha' hac
      (hc.mono (Icc_subset_Icc_right ht.2)) fun s _ => (a s).2
    have hqT : T ≤ (g⁻¹ • q).t := ge_of_tendsto ((hg.tendsto q).comp hq)
      (Eventually.of_forall fun s => (a s).2.le)
    rcases hqT.eq_or_lt with hqT | hqT
    · have hqc : P.dev q = c t := tendsto_nhds_unique ((P.continuous_dev.tendsto q).comp hq)
        (((hcc.tendsto t).mono_left nhdsWithin_le_nhds).congr' (by
          filter_upwards [Ico_mem_nhdsLT ht.1] with s hs using (hac s hs).symm))
      refine absurd ⟨t, ht, fun s => if s < t then (a s : Hyperbolic.UpperHalfSpace) else q,
        ⟨ChecksPathLifts.continuousOn_ite ha' hq, ?_, fun s hs => ?_⟩, fun s hs => ?_, ?_⟩ hne
      · simp only [ht.1, if_true]
        exact congrArg Subtype.val ha0
      · by_cases hst : s < t
        · simp only [hst, if_true]
          exact hac s ⟨hs.1, hst⟩
        · simp only [hst, if_false]
          rw [hqc, le_antisymm hs.2 (not_lt.1 hst)]
      · simp only [hs.2, if_true]
        exact (a s).2
      · simp only [lt_irrefl, if_false]
        exact hqT.symm
    · exact ⟨⟨q, hqT⟩, Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.2 hq⟩
  obtain ⟨a, ha, ha0, hac⟩ := ChecksPathLifts.exists_lift
    (f := fun q : {q : Hyperbolic.UpperHalfSpace | T < (g⁻¹ • q).t} => P.dev q) (p := ⟨p, hp⟩)
    ((Checks.MetricCompleteness.isLocalHomeomorph_dev P).comp
      hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph) (T2Space.isSeparatedMap _) hcc h0 hlim
  exact ⟨fun s => a s, ⟨continuous_subtype_val.comp_continuousOn ha, congrArg Subtype.val ha0, hac⟩,
    fun s _ => (a s).2⟩

/-- Let a hyperbolic structure be complete near a cusp. A Cauchy sequence above some height
converges. -/
theorem exists_tendsto_of_lt_t (h : P.IsCompleteNear m l) (hz : LinearIndependent ℝ ![z₁, z₂])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₁ p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₂ p) {T : ℝ} (hT : 0 < T)
    {x : ℕ → X} (hx : ∀ n, x n ∈ S.proj '' {q | T < (g⁻¹ • q).t})
    (hc : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, P.hyperbolicEDist (x i) (x j) < ε) :
    ∃ y, Tendsto x atTop (𝓝 y) := by
  obtain ⟨g₁, g₂, N, h2, h1, hmN, -, hN⟩ := h
  obtain ⟨T₂, -, hT₂⟩ := exists_forall_lt_t_smul_mem_horoball (hz.ne_zero 0) hm h2 h1 hmN
  choose q hq hqx using hx
  by_cases hf : ∃ᶠ n in atTop, q n ∈ N
  · obtain ⟨φ, hφ, hφN⟩ := extraction_of_frequently_atTop hf
    obtain ⟨y, hy⟩ := hN (fun n => x (φ n)) (fun n => ⟨_, hφN n, hqx _⟩) fun ε hε => by
      obtain ⟨K, hK⟩ := hc ε hε
      exact ⟨K, fun i hi j hj => hK _ (hi.trans (hφ.id_le i)) _ (hj.trans (hφ.id_le j))⟩
    obtain ⟨μ, rfl, hμ, -⟩ := Checks.HyperbolicPathDistance.exists_metricSpace P
    refine ⟨y, tendsto_nhds_of_cauchySeq_of_subseq (EMetric.cauchySeq_iff.2 fun ε hε => ?_)
      hφ.tendsto_atTop hy⟩
    obtain ⟨K, hK⟩ := hc ε hε
    exact ⟨K, fun i hi j hj => (hμ _ _).trans_lt (hK i hi j hj)⟩
  · obtain ⟨K, hK, -, hcov⟩ := exists_isCompact_forall_exists_zpow_mem hz hm hl hT T₂
    refine exists_tendsto_of_isCompact P (hK.image S.proj_continuous) hc ?_
    filter_upwards [not_frequently.1 hf] with n hn
    obtain ⟨i, j, hij⟩ := hcov (q n) ⟨(hq n).le, not_lt.1 fun h3 => hn (h2 (by
      simpa using hT₂ _ h3))⟩
    refine ⟨_, hij, (hqx n).symm ▸ S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2
      ⟨m ^ i * l ^ j, rfl⟩⟩

/-- The projection of a path is Lipschitz for the distance of the structure if its development is
Lipschitz. -/
theorem hyperbolicEDist_proj_le {a c : ℝ → Hyperbolic.UpperHalfSpace} {L : ℝ≥0} {t : ℝ}
    (ha : ContinuousOn a (Icc 0 t)) (hac : ∀ s ∈ Icc 0 t, P.dev (a s) = c s)
    (hc : LipschitzOnWith L c (Icc 0 t)) {s s' : ℝ} (hs : s ∈ Icc 0 t) (hs' : s' ∈ Icc 0 t) :
    P.hyperbolicEDist (S.proj (a s)) (S.proj (a s')) ≤ L * edist s s' := by
  have hd : ∀ x y, P.hyperbolicEDist x y = P.manifoldStructure.pathEDist x y := fun x y =>
    (P.pathEDist_manifoldStructure x y).symm
  wlog h : s ≤ s' generalizing s s'
  · have h1 := this hs' hs (le_of_not_ge h)
    rwa [hd, P.manifoldStructure.pathEDist_comm, ← hd, edist_comm] at h1
  have hsub : Icc s s' ⊆ Icc 0 t := Icc_subset_Icc hs.1 hs'.2
  have h1 := Checks.MetricCompleteness.pathEDist_le P h (ha.mono hsub) L.coe_nonneg
    fun r hr r' hr' hrr' => by
      rw [hac r (hsub hr), hac r' (hsub hr')]
      refine (hc (hsub hr') (hsub hr)).trans_eq ?_
      rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hrr'),
        ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [hd, edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
  refine h1.trans_eq ?_
  rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Room near a complete end.** Let a hyperbolic structure be complete near a cusp. Far enough
inside the cusp every path whose length has a given bound can be developed: it lifts to a path that
stays above a given height. -/
theorem exists_forall_exists_isLift (h : P.IsCompleteNear m l) (hz : LinearIndependent ℝ ![z₁, z₂])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₁ p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₂ p) {T : ℝ} (hT : 0 < T)
    (L : ℝ≥0) : ∃ T' ≥ T, ∀ p, T' < (g⁻¹ • p).t → ∀ c : ℝ → Hyperbolic.UpperHalfSpace,
      Continuous c → LipschitzOnWith L c (Icc 0 1) → P.dev p = c 0 →
      ∃ a, ChecksPathLifts.IsLift P.dev c p 1 a ∧ ∀ s ∈ Icc (0 : ℝ) 1, T < (g⁻¹ • a s).t := by
  by_contra! hcon
  choose p hp c hcc hc hpc hne using fun n : ℕ => hcon (max T n) (le_max_left _ _)
  have hex := fun n => (exists_isLift_or_exists_t_eq h hz hm hl hT
    ((le_max_left _ _).trans_lt (hp n)) (hcc n) (hc n) (hpc n)).resolve_left fun ⟨a, ha, haT⟩ =>
      let ⟨s, hs, hsT⟩ := hne n a ha
      (haT s hs).not_ge hsT
  choose t ht a ha haT hat using hex
  -- the lifts in the opposite direction
  have hmem : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, t n * (1 - s) ∈ Icc 0 (t n) := fun n s hs =>
    ⟨mul_nonneg (ht n).1.le (sub_nonneg.2 hs.2),
      mul_le_of_le_one_right (ht n).1.le (sub_le_self 1 hs.1)⟩
  have hheight : ∀ n, ∀ s ∈ Icc 0 (t n), T / 2 < (g⁻¹ • a n s).t := fun n s hs => by
    rcases hs.2.eq_or_lt with rfl | hst
    · rw [hat]
      linarith
    · linarith [haT n s ⟨hs.1, hst⟩]
  obtain ⟨μ, rfl, hμ, -⟩ := Checks.HyperbolicPathDistance.exists_metricSpace P
  have := S.weaklyLocallyCompactSpace
  have hR : IsComplete (closure (S.proj '' {q | T / 2 < (g⁻¹ • q).t})) :=
    isComplete_closure_of_forall_cauchySeq fun u hu hcau =>
      exists_tendsto_of_lt_t h hz hm hl (half_pos hT) hu fun ε hε => by
        obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hcau ε hε
        exact ⟨N, fun i hi j hj => (hμ _ _).symm.trans_lt (hN i hi j hj)⟩
  let U : Ultrafilter ℕ := hyperfilter ℕ
  -- the initial points converge
  obtain ⟨K, hK, -, hcov⟩ := exists_isCompact_forall_exists_zpow_mem hz hm hl hT T
  have hstart : ∀ n, S.proj (a n (t n)) ∈ S.proj '' K := fun n => by
    obtain ⟨i, j, hij⟩ := hcov (a n (t n)) ⟨(hat n).ge, (hat n).le⟩
    exact ⟨_, hij, S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨m ^ i * l ^ j, rfl⟩⟩
  obtain ⟨x, -, hx⟩ := (hK.image S.proj_continuous).ultrafilter_le_nhds
    (U.map fun n => S.proj (a n (t n)))
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hstart)))
  replace hx : Tendsto (fun n => S.proj (a n (t n))) U (𝓝 x) := hx
  have hlip : ∀ n, LipschitzOnWith L (fun s => S.proj (a n (t n * (1 - s)))) (Icc 0 1) :=
    fun n s hs s' hs' => by
      refine ((hμ _ _).trans_le (hyperbolicEDist_proj_le (ha n).1 (ha n).2.2
        ((hc n).mono (Icc_subset_Icc_right (ht n).2)) (hmem n s hs) (hmem n s' hs'))).trans ?_
      gcongr
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (ht n).1, sub_sub_sub_cancel_left, abs_sub_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) (ht n).2)
  obtain ⟨y, hy⟩ := exists_tendsto_one_of_lipschitzOnWith U hR hlip
    (fun n s hs => subset_closure ⟨_, hheight n _ (hmem n s hs), rfl⟩) (x := x) (by
      simpa using hx)
  obtain ⟨q, rfl⟩ := S.proj_surj y
  obtain ⟨T₃, -, hT₃⟩ := S.exists_forall_lt_t_apply_notMem (hz.ne_zero 0) hm
    (isCompact_closedBall q 1)
  have hev : ∀ᶠ n in U, S.proj (p n) ∈ S.proj '' Metric.closedBall q 1 := by
    have h1 := hy (S.proj_isOpenMap.image_mem_nhds (Metric.closedBall_mem_nhds q one_pos))
    filter_upwards [h1] with n hn
    rwa [mem_preimage, sub_self, mul_zero, (ha n).2.1] at hn
  obtain ⟨n, ⟨q', hq', hn⟩, hn'⟩ := (hev.and ((tendsto_natCast_atTop_atTop.eventually_gt_atTop
    T₃).filter_mono Nat.hyperfilter_le_atTop)).exists
  obtain ⟨γ, hγ⟩ := S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hn
  refine hT₃ (g⁻¹ • p n) (hn'.trans ((le_max_right _ _).trans_lt (hp n))) γ γ.2 ?_
  rw [smul_inv_smul]
  exact (congrArg (· ∈ Metric.closedBall q 1) hγ).mpr hq'

/-- The distance of two points in terms of their complex coordinates and the logarithms of their
heights. -/
theorem dist_point_point_le (k : SL(2, ℂ)) {x y : ℂ × ℝ} {u : ℝ} (hx : u ≤ x.2) :
    dist (point k x) (point k y) ≤ Real.exp (-u) * ‖x.1 - y.1‖ + |x.2 - y.2| := by
  refine (dist_triangle _ (point k (y.1, x.2)) _).trans (add_le_add ?_ ?_)
  · refine (dist_point_le k x.1 y.1 x.2).trans ?_
    rw [norm_sub_rev]
    gcongr
  · rw [point, point, dist_smul, dist_mk_mk_of_z_eq, ← Real.exp_sub, Real.log_exp, abs_sub_comm]

/-- **Sections over convex sets.** Let a hyperbolic structure be complete near a cusp, and let no
point of the height `T` develop to a point whose coordinates lie in a convex set. Then the
developing map has a section over this convex set above the height `T` through each point that
develops into it. -/
theorem exists_section (h : P.IsCompleteNear m l) (hz : LinearIndependent ℝ ![z₁, z₂])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₁ p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₂ p) {T : ℝ} (hT : 0 < T)
    {k : SL(2, ℂ)} {C : Set (ℂ × ℝ)} (hC : Convex ℝ C)
    (hCT : ∀ p, (g⁻¹ • p).t = T → ∀ x ∈ C, P.dev p ≠ point k x) {x₀ : ℂ × ℝ} (hx₀ : x₀ ∈ C)
    {p₀ : Hyperbolic.UpperHalfSpace} (hp₀ : T < (g⁻¹ • p₀).t) (hd : P.dev p₀ = point k x₀) :
    ∃ ψ : ℂ × ℝ → Hyperbolic.UpperHalfSpace, ContinuousOn ψ C ∧ ψ x₀ = p₀ ∧
      ∀ x ∈ C, P.dev (ψ x) = point k x ∧ T < (g⁻¹ • ψ x).t := by
  have hseg : ∀ x ∈ C, ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x₀ x s ∈ C := fun x hx s hs =>
    hC.lineMap_mem hx₀ hx hs
  have hex : ∀ x ∈ C, ∃ a, ChecksPathLifts.IsLift P.dev
      (fun s => point k (AffineMap.lineMap x₀ x s)) p₀ 1 a ∧
        ∀ s ∈ Icc (0 : ℝ) 1, T < (g⁻¹ • a s).t := fun x hx => by
    refine (exists_isLift_or_exists_t_eq (L := .mk (Real.exp (-min x₀.2 x.2) * ‖x.1 - x₀.1‖ +
      |x.2 - x₀.2|) (by positivity)) h hz hm hl hT hp₀ ?_ ?_ ?_).resolve_right ?_
    · exact (continuous_point k).comp AffineMap.lineMap_continuous
    · refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
      have h1 : min x₀.2 x.2 ≤ (AffineMap.lineMap x₀ x s).2 := by
        rw [AffineMap.lineMap_apply_module]
        show _ ≤ (1 - s) * x₀.2 + s * x.2
        have h3 := mul_le_mul_of_nonneg_left (min_le_left x₀.2 x.2) (sub_nonneg.2 hs.2)
        have h4 := mul_le_mul_of_nonneg_left (min_le_right x₀.2 x.2) hs.1
        linarith
      have h2 : AffineMap.lineMap x₀ x s - AffineMap.lineMap x₀ x s' = (s - s') • (x - x₀) := by
        rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
        module
      refine (dist_point_point_le k h1).trans_eq ?_
      rw [← Prod.fst_sub, ← Prod.snd_sub, h2, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul,
        abs_mul, Real.norm_eq_abs, Real.dist_eq, NNReal.coe_mk, Prod.fst_sub, Prod.snd_sub]
      ring
    · simpa using hd
    · rintro ⟨t, ht, a, ha, -, hat⟩
      exact hCT _ hat _ (hseg x hx t ⟨ht.1.le, ht.2⟩) (ha.2.2 t ⟨ht.1.le, le_rfl⟩)
  choose! a ha haT using hex
  let F : C(I × C, Hyperbolic.UpperHalfSpace) :=
    ⟨fun q => point k (AffineMap.lineMap x₀ (q.2 : ℂ × ℝ) (q.1 : ℝ)), (continuous_point k).comp (by
      simp only [AffineMap.lineMap_apply_module]
      fun_prop)⟩
  have hcont : Continuous fun q : I × C => a q.2 q.1 :=
    (Checks.MetricCompleteness.isLocalHomeomorph_dev P).continuous_lift
      (T2Space.isSeparatedMap P.dev) F (g := fun q => a q.2 q.1)
      (funext fun q => (ha q.2 q.2.2).2.2 q.1 q.1.2)
      (continuous_const.congr fun x => (ha x x.2).2.1.symm)
      fun x => (ha x x.2).1.comp_continuous continuous_subtype_val fun t => t.2
  refine ⟨fun x => a x 1, continuousOn_iff_continuous_domRestrict.2
    (hcont.comp (f := fun x => (1, x)) (by fun_prop)), ?_, fun x hx =>
      ⟨?_, haT x hx 1 (right_mem_Icc.2 zero_le_one)⟩⟩
  · refine eqOn_of_dev_eqOn (P := P) isPreconnected_Icc (ha x₀ hx₀).1
      (continuousOn_const (c := p₀)) (fun s hs => ?_) (left_mem_Icc.2 zero_le_one) (ha x₀ hx₀).2.1
      (right_mem_Icc.2 zero_le_one)
    have h1 : P.dev (a x₀ s) = point k (AffineMap.lineMap x₀ x₀ s) := (ha x₀ hx₀).2.2 s hs
    rw [h1, AffineMap.lineMap_same_apply, hd]
  · have h1 : P.dev (a x 1) = point k (AffineMap.lineMap x₀ x (1 : ℝ)) :=
      (ha x hx).2.2 1 (right_mem_Icc.2 zero_le_one)
    rwa [AffineMap.lineMap_apply_one] at h1

end ComparisonTheorems.CompleteEnd
