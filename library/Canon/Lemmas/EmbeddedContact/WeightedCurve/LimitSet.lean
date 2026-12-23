/-
Limits of thick curves can be covered by few small balls.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Monotone
import Canon.Lemmas.EmbeddedContact.WeightedCurve.GraphBox
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Limit sets of thick curves

A sequence of subsets of a compact set has a subsequence for which each point of the limit set is
near all late sets. A thick curve has at least the mass `c * s ^ 2` in each ball of radius `s` about
one of its points, so a maximal set of points with distances at least `s` has at most `C / s ^ 2`
elements. Hence the limit set of a sequence of thick curves has dimension at most two.

## Main results

* `EmbeddedContact.exists_limitSet_subset_biUnion`.
-/

open scoped ENNReal Function Topology
open MeasureTheory Set Filter Metric TopologicalSpace

noncomputable section

namespace EmbeddedContact

/-- For a subsequence of sets each point of the limit set is near all late sets. -/
private theorem exists_eventually_edist_lt {Y : Type*} [EMetricSpace Y] {C : Set Y}
    (hC : IsCompact C) (Z : ℕ → Set Y) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ δ, 0 < δ →
      ∀ᶠ n in atTop, ∀ q ∈ limitSet (Z ∘ ψ), q ∈ interior C → ∃ p ∈ Z (ψ n) ∩ C, edist q p < δ := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨A, ψ, hψ, hA⟩ := CompactSpace.tendsto_subseq
    fun n => Closeds.closure {x : C | (x : Y) ∈ Z n}
  refine ⟨ψ, hψ, fun δ hδ => ?_⟩
  have hδ' : 0 < δ / 2 / 2 := ENNReal.half_pos (ENNReal.half_pos hδ.ne').ne'
  obtain ⟨N, hN⟩ := EMetric.tendsto_atTop.1 hA _ hδ'
  filter_upwards [eventually_ge_atTop N] with n hn q hq hqC
  obtain ⟨m, hm, p, ⟨hpq, hpC⟩, hp⟩ := frequently_atTop.1 (hq _ (inter_mem
    (Metric.eball_mem_nhds q hδ') (isOpen_interior.mem_nhds hqC))) N
  obtain ⟨a, haA, ha⟩ := exists_edist_lt_of_hausdorffEDist_lt
    (subset_closure (show (⟨p, interior_subset hpC⟩ : C) ∈ {x : C | (x : Y) ∈ Z (ψ m)} from hp))
    (hN m hm)
  obtain ⟨b, hb, hab⟩ := exists_edist_lt_of_hausdorffEDist_lt haA
    (hausdorffEDist_comm.trans_lt (hN n hn))
  obtain ⟨y, hy, hby⟩ := EMetric.mem_closure_iff.1 hb _ hδ'
  refine ⟨y, ⟨hy, y.2⟩, ?_⟩
  calc edist q y ≤ edist q p + edist p a + edist (a : Y) b + edist (b : Y) y := by
        refine (edist_triangle q b y).trans (add_le_add_left ?_ _)
        exact (edist_triangle q a b).trans (add_le_add_left (edist_triangle q p a) _)
    _ < δ / 2 / 2 + δ / 2 / 2 + δ / 2 / 2 + δ / 2 / 2 :=
      ENNReal.add_lt_add (ENNReal.add_lt_add (ENNReal.add_lt_add (mem_eball'.1 hpq) ha) hab) hby
    _ = δ := by rw [add_assoc, ENNReal.add_halves, ENNReal.add_halves]

/-- A thick curve can be covered by few balls that are not too small. -/
private theorem exists_finset_card_le (K : ℝ) : ∃ C, 0 < C ∧ ∀ J ε Z τ, 0 < ε →
    IsNearlyStandard J K (ball 0 1) → IsThickCurve J K ε (ball 0 1) Z τ →
      ∫ p in ball 0 1, ‖τ p‖ ≤ K → ∀ s, C * ε ≤ s → s ≤ C⁻¹ → ∃ S : Finset (ℂ × ℂ),
        S.card ≤ C / s ^ 2 ∧ ∀ p ∈ Z ∩ closedBall 0 (3 / 4), ∃ q ∈ S, dist p q ≤ s := by
  obtain ⟨C, hC, h⟩ := exists_sq_le_integral_norm K
  refine ⟨2 * C + 8 + 4 * C * |K|, by positivity, fun J ε Z τ hε hJ hZ hτ s hs hsC => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs1 : s * (2 * C + 8 + 4 * C * |K|) ≤ 1 := by
    rwa [← le_div_iff₀ (by positivity), one_div]
  have hCK : 0 ≤ C * |K| := by positivity
  have hfin : packingNumber s.toNNReal (Z ∩ closedBall 0 (3 / 4)) ≠ ⊤ := by
    obtain ⟨N, -, hN, hc⟩ := exists_finite_isCover_of_isCompact
      (show (s / 2).toNNReal ≠ 0 by simpa using hs0) (isCompact_closedBall (0 : ℂ × ℂ) (3 / 4))
    have := packingNumber_two_mul_le_externalCoveringNumber (s / 2).toNNReal
      (Z ∩ closedBall 0 (3 / 4))
    rw [← Real.toNNReal_ofNat, ← Real.toNNReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
      at this
    exact ((this.trans ((hc.anti inter_subset_right).externalCoveringNumber_le_encard)).trans_lt
      hN.encard_lt_top).ne
  have hT := (encard_maximalSeparatedSet hfin).trans_ne hfin
  rw [encard_ne_top_iff] at hT
  have hfi : IntegrableOn τ (ball 0 1) := .of_bound measure_ball_lt_top
    (hZ.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_ball) (K / ε ^ 2)
    (ae_restrict_of_forall_mem measurableSet_ball hZ.norm_le)
  replace hfi : IntegrableOn (fun p => ‖τ p‖) (ball 0 1) := hfi.norm
  refine ⟨hT.toFinset, ?_, fun p hp => ?_⟩
  · have hdis : (hT.toFinset : Set (ℂ × ℂ)).Pairwise (Disjoint on fun p => ball p (s / 2)) := by
      intro p hp q hq hpq
      refine ball_disjoint_ball ?_
      have : ENNReal.ofReal s < edist p q :=
        isSeparated_maximalSeparatedSet (hT.mem_toFinset.1 hp) (hT.mem_toFinset.1 hq) hpq
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le] at this
      linarith
    have hmem : ∀ p ∈ hT.toFinset, p ∈ Z ∧ closedBall p (s / 2) ⊆ ball 0 1 := by
      intro p hp
      have := maximalSeparatedSet_subset (hT.mem_toFinset.1 hp)
      refine ⟨this.1, closedBall_subset_ball' ?_⟩
      have := mem_closedBall.1 this.2
      nlinarith
    have h₁ : ∑ p ∈ hT.toFinset, ∫ q in ball p (s / 2), ‖τ q‖ ≤ K := by
      rw [← integral_biUnion_finset _ (fun _ _ => measurableSet_ball) hdis fun p hp =>
        hfi.mono_set (ball_subset_closedBall.trans (hmem p hp).2)]
      exact (setIntegral_mono_set hfi (ae_of_all _ fun _ => norm_nonneg _) (iUnion₂_subset
        fun p hp => ball_subset_closedBall.trans (hmem p hp).2).eventuallyLE).trans hτ
    have h₂ : ∑ p ∈ hT.toFinset, (s / 2) ^ 2 ≤
        ∑ p ∈ hT.toFinset, C * ∫ q in ball p (s / 2), ‖τ q‖ := by
      refine Finset.sum_le_sum fun p hp =>
        h J ε _ Z τ hε hJ hZ p (hmem p hp).1 _ ?_ ?_ (hmem p hp).2
      · nlinarith
      · rw [← one_div, le_div_iff₀ hC]
        nlinarith
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h₂
    rw [le_div_iff₀ (by positivity)]
    nlinarith [le_abs_self K]
  · obtain ⟨q, hq, hpq⟩ := isCover_maximalSeparatedSet hfin hp
    exact ⟨q, hT.mem_toFinset.2 hq, (edist_le_ofReal hs0.le).1 hpq⟩

/-- **Limit sets of thick curves** can be covered by few small balls, for a subsequence. -/
theorem exists_limitSet_subset_biUnion {K : ℝ} {ε : ℕ → ℝ} {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {Z : ℕ → Set (ℂ × ℂ)} {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (h0 : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (hJ : ∀ n, IsNearlyStandard (J n) K (ball 0 1))
    (hZ : ∀ n, IsThickCurve (J n) K (ε n) (ball 0 1) (Z n) (τ n))
    (hτ : ∀ n, ∫ p in ball 0 1, ‖τ n p‖ ≤ K) : ∃ (ψ : ℕ → ℕ) (C : ℝ), StrictMono ψ ∧
      ∀ s, 0 < s → s < 1 → ∃ S : Finset (ℂ × ℂ), S.card ≤ C / s ^ 2 ∧
        limitSet (Z ∘ ψ) ∩ closedBall 0 (1 / 2) ⊆ ⋃ p ∈ S, ball p s := by
  obtain ⟨ψ, hψ, h⟩ := exists_eventually_edist_lt (isCompact_closedBall (0 : ℂ × ℂ) (3 / 4)) Z
  obtain ⟨C, hC, hS⟩ := exists_finset_card_le K
  set c := min (1 / 4) C⁻¹
  have hc0 : 0 < c := by positivity
  refine ⟨ψ, C / c ^ 2, hψ, fun s hs hs1 => ?_⟩
  have hcs : 0 < c * s := by positivity
  have hε' : ∀ᶠ n in atTop, C * ε (ψ n) < c * s := by
    have := (hε.comp hψ.tendsto_atTop).const_mul C
    rw [mul_zero] at this
    exact this.eventually_lt_const hcs
  obtain ⟨n, hn, hnε⟩ := ((h (.ofReal (c * s)) (by simpa using hcs)).and hε').exists
  obtain ⟨S, hS, hSs⟩ := hS _ _ _ _ (h0 (ψ n)) (hJ _) (hZ _) (hτ _) (c * s) hnε.le
    (by nlinarith [min_le_right (1 / 4) C⁻¹])
  refine ⟨S, hS.trans_eq (by field_simp), fun q hq => ?_⟩
  obtain ⟨p, hp, hqp⟩ := hn q hq.1 (by
    rw [interior_closedBall _ (by norm_num)]
    exact closedBall_subset_ball (by norm_num) hq.2)
  obtain ⟨q', hq', hpq'⟩ := hSs p hp
  refine mem_iUnion₂.2 ⟨q', hq', ?_⟩
  rw [edist_lt_ofReal] at hqp
  have := dist_triangle q p q'
  rw [mem_ball]
  nlinarith [min_le_left (1 / 4) C⁻¹]

end EmbeddedContact
