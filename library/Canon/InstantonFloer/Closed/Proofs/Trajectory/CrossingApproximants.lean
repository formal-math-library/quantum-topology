/-
Approximants of the gauge transformation at a crossing, bounded with one derivative more.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingFields
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GaugeApproximants
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Algebra
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Embedding

/-!
# Approximants at a crossing

Let gauge transformations `φs` converge uniformly with their derivatives to `φ` and
`φ β' - β φ`, and let connections converging uniformly to `β'` and `β` be bounded in the jet norm
of order `n`.  Then functions bounded in the supremum and in the jet norm of order `n + 1` converge
to `φ` in square mean: the differential of `φ` is the product of such functions with the
connections, so each order gives the next.

## Main results

* `FarTopology.InstantonClosed.tendsto_meanNorm_sub_of_tendstoUniformly`: uniform limits.
* `FarTopology.InstantonClosed.exists_crossingApproximants`: the approximants.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The square mean of a bounded function. -/
theorem meanNorm_le_of_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ x, ‖f x‖ ≤ R) :
    meanNorm e.toFun f ≤ R * meanNorm e.toFun fun _ : M => (1 : ℝ) :=
  meanNorm_le_mul e.isFrame continuous_const hR fun x => by simpa using h x

/-- Uniform convergence gives convergence in square mean. -/
theorem tendsto_meanNorm_sub_of_tendstoUniformly {F ι : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {l : Filter ι} {f : ι → M → F} {f₀ : M → F}
    (h : TendstoUniformly f f₀ l) : Tendsto (fun k => meanNorm e.toFun (f k - f₀)) l (𝓝 0) := by
  set N := meanNorm e.toFun fun _ : M => (1 : ℝ)
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 h (ε / (N + 1)) (by positivity)] with k hk
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (show 0 ≤ meanNorm e.toFun (f k - f₀) from ENNReal.toReal_nonneg)]
  refine (meanNorm_le_of_norm_le (R := ε / (N + 1)) (by positivity) fun x => ?_).trans_lt ?_
  · rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (hk x).le
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] in
/-- A uniformly convergent sequence of continuous functions is bounded. -/
theorem exists_norm_le_of_tendstoUniformly {f : ℕ → M → ℍ[ℝ]} {g : M → ℍ[ℝ]}
    (hf : ∀ k, Continuous (f k)) (h : TendstoUniformly f g atTop) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k x, ‖f k x‖ ≤ B := by
  have hg : Continuous g := h.continuous (Frequently.of_forall hf)
  obtain ⟨G, hG⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 h 1 one_pos)
  choose D hD using fun k =>
    isCompact_univ.exists_bound_of_continuousOn (hf k).continuousOn
  refine ⟨|G| + 1 + ∑ k ∈ Finset.range N, |D k|, by positivity, fun k x => ?_⟩
  have hs : 0 ≤ ∑ k ∈ Finset.range N, |D k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases lt_or_ge k N with hk | hk
  · linarith [(hD k x (mem_univ x)).trans (le_abs_self _), abs_nonneg G,
      Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hk)]
  · have h1 := hN k hk x
    rw [dist_comm, dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (f k x) (g x), hG x (mem_univ x), le_abs_self G]

variable [T2Space M]

/-- **Approximants at a crossing.**  The limit of the gauge transformations is approximated in
square mean by functions bounded with one jet more than the connections. -/
theorem exists_crossingApproximants [ConnectedSpace M] (n : ℕ) {φs : ℕ → M → ℍ[ℝ]}
    {φ : M → ℍ[ℝ]} {β β' : Form M} {Bl Br : ℕ → Form M} (hφs : ∀ k, φs k ∈ gaugeGroup M)
    (hlimφ : TendstoUniformly φs φ atTop)
    (hdφ : ∀ i, TendstoUniformly (fun k => e.deriv i (φs k))
      (fun x => φ x * β' i x - β i x * φ x) atTop)
    (hBl : ∀ k, IsConnection (Bl k)) (hBr : ∀ k, IsConnection (Br k))
    (hl : ∀ i, TendstoUniformly (fun k => Bl k i) (β' i) atTop)
    (hr : ∀ i, TendstoUniformly (fun k => Br k i) (β i) atTop) {C : ℝ}
    (hbl : ∀ k, formJet e n (Bl k) ≤ C) (hbr : ∀ k, formJet e n (Br k) ≤ C) :
    ∃ (K : ℝ) (χ : ℕ → M → ℍ[ℝ]), (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) ∧
      (∀ k x, ‖χ k x‖ ≤ K) ∧ (∀ k, jetNorm e.toFun (n + 1) (χ k) ≤ K) ∧
      Tendsto (fun k => meanNorm e.toFun (χ k - φ)) atTop (𝓝 0) := by
  have hc : ∀ k, Continuous (φs k) := fun k => (hφs k).1.continuous
  have hφc : Continuous φ := hlimφ.continuous (Frequently.of_forall hc)
  have hdc : ∀ i k, Continuous (e.deriv i (φs k)) := fun i k =>
    (e.contMDiff_deriv i (hφs k).1).continuous
  have hlc : ∀ k i, Continuous (Bl k i) := fun k i => (hBl k i).1.continuous
  have hrc : ∀ k i, Continuous (Br k i) := fun k i => (hBr k i).1.continuous
  have hβl : ∀ i, Continuous (β' i) := fun i =>
    (hl i).continuous (Frequently.of_forall fun k => hlc k i)
  have hβr : ∀ i, Continuous (β i) := fun i =>
    (hr i).continuous (Frequently.of_forall fun k => hrc k i)
  have hm := tendsto_meanNorm_sub_of_tendstoUniformly (e := e) hlimφ
  induction n with
  | zero =>
    choose B hB0 hB using fun i => exists_norm_le_of_tendstoUniformly (hdc i) (hdφ i)
    set V := meanNorm e.toFun fun _ : M => (1 : ℝ)
    have hV : 0 ≤ V := ENNReal.toReal_nonneg
    refine ⟨1 + (V + ∑ i, B i * V), φs, fun k => (hφs k).1, fun k x => ?_, fun k => ?_, hm⟩
    · rw [(hφs k).2 x]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (hB0 i) hV]
    · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      show meanNorm e.toFun (φs k) + ∑ i, meanNorm e.toFun (e.deriv i (φs k)) ≤ _
      refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
      · exact (meanNorm_le_mul e.isFrame continuous_const zero_le_one fun x => by
          rw [(hφs k).2 x, norm_one, mul_one]).trans_eq (one_mul V)
      · exact meanNorm_le_mul e.isFrame continuous_const (hB0 i) fun x => by
          rw [norm_one, mul_one]
          exact hB i k x
  | succ n ih =>
    obtain ⟨K, χ, hχ, hsup, hjet, hmean⟩ := ih
      (fun k => (formJet_mono n.le_succ _).trans (hbl k))
      (fun k => (formJet_mono n.le_succ _).trans (hbr k))
    set μ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ]
    choose L hL0 hL using fun i =>
      exists_norm_le_of_tendstoUniformly (fun k => hlc k i) (hl i)
    choose R hR0 hR using fun i =>
      exists_norm_le_of_tendstoUniformly (fun k => hrc k i) (hr i)
    have hlj : ∀ k i, jetNorm e.toFun (n + 1) (Bl k i) ≤ |C| := fun k i =>
      ((jetNorm_le_formJet _ _ i).trans (hbl k)).trans (le_abs_self C)
    have hrj : ∀ k i, jetNorm e.toFun (n + 1) (Br k i) ≤ |C| := fun k i =>
      ((jetNorm_le_formJet _ _ i).trans (hbr k)).trans (le_abs_self C)
    -- the products with the connections
    have hprod : ∃ D, ∀ k i, jetNorm e.toFun (n + 1) (fun x => μ (χ k x) (Bl k i x)) ≤ D ∧
        jetNorm e.toFun (n + 1) (fun x => μ (Br k i x) (χ k x)) ≤ D := by
      rcases n with - | n
      · set S := ∑ i, (L i + R i)
        have hS : ∀ i, L i ≤ S ∧ R i ≤ S := fun i => by
          have h := Finset.single_le_sum (f := fun i => L i + R i)
            (fun i _ => add_nonneg (hL0 i) (hR0 i)) (Finset.mem_univ i)
          exact ⟨by linarith [hR0 i], by linarith [hL0 i]⟩
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => add_nonneg (hL0 i) (hR0 i)
        refine ⟨‖μ‖ * (|K| * |C| + S * |K|), fun k i => ⟨?_, ?_⟩⟩
        · refine (jetNorm_one_bilin_le_sup (e := e) μ (hχ k) (hBl k i).1
            (fun x => (hsup k x).trans (le_abs_self K)) (fun x => (hL i k x).trans (hS i).1)
            (abs_nonneg K) hS0).trans ?_
          exact mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (hlj k i) (abs_nonneg K))
            (mul_le_mul_of_nonneg_left ((hjet k).trans (le_abs_self K)) hS0)) (norm_nonneg μ)
        · refine (jetNorm_one_bilin_le_sup (e := e) μ (hBr k i).1 (hχ k)
            (fun x => (hR i k x).trans (hS i).2) (fun x => (hsup k x).trans (le_abs_self K))
            hS0 (abs_nonneg K)).trans ?_
          rw [add_comm (|K| * |C|)]
          exact mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left ((hjet k).trans (le_abs_self K)) hS0)
            (mul_le_mul_of_nonneg_left (hrj k i) (abs_nonneg K))) (norm_nonneg μ)
      · obtain ⟨D, hD0, hD⟩ :=
          exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin μ (n + 2) (by omega)
        refine ⟨D * (|K| * |C|), fun k i => ⟨?_, ?_⟩⟩
        · exact (hD _ (hχ k) _ (hBl k i).1).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul ((hjet k).trans (le_abs_self K)) (hlj k i) (jetNorm_nonneg _ _)
              (abs_nonneg K)) hD0)
        · exact (hD _ (hBr k i).1 _ (hχ k)).trans (mul_le_mul_of_nonneg_left
            ((mul_le_mul (hrj k i) ((hjet k).trans (le_abs_self K)) (jetNorm_nonneg _ _)
              (abs_nonneg C)).trans_eq (mul_comm _ _)) hD0)
    obtain ⟨D, hD⟩ := hprod
    let η : ℕ → Fin 3 → M → ℍ[ℝ] := fun k i =>
      (fun x => μ (χ k x) (Bl k i x)) - fun x => μ (Br k i x) (χ k x)
    have hs : ∀ k i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => μ (χ k x) (Bl k i x)) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => μ (Br k i x) (χ k x)) := fun k i =>
      ⟨(μ.contMDiff.comp (hχ k)).clm_apply (hBl k i).1,
        (μ.contMDiff.comp (hBr k i).1).clm_apply (hχ k)⟩
    -- their distance from the differentials
    have hd : ∀ i, Tendsto
        (fun k => meanNorm e.toFun (η k i - Manifold.frameDeriv e.toFun i (φs k)))
        atTop (𝓝 0) := fun i => by
      obtain ⟨G, hG⟩ := isCompact_univ.exists_bound_of_continuousOn hφc.continuousOn
      refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (g := fun k =>
        (L i + R i) * meanNorm e.toFun (χ k - φ) + |G| * meanNorm e.toFun (Bl k i - β' i) +
          |G| * meanNorm e.toFun (Br k i - β i) + meanNorm e.toFun (e.deriv i (φs k) -
            fun x => φ x * β' i x - β i x * φ x)) (fun k => ?_) ?_
      · have h1 : η k i - Manifold.frameDeriv e.toFun i (φs k) =
            (((fun x => (χ k - φ) x * Bl k i x - Br k i x * (χ k - φ) x) +
              fun x => φ x * (Bl k i - β' i) x) + fun x => -((Br k i - β i) x * φ x)) +
              fun x => -(e.deriv i (φs k) - fun x => φ x * β' i x - β i x * φ x) x := by
          funext x
          simp only [η, μ, Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.mul_apply']
          show _ = _ + -(Manifold.frameDeriv e.toFun i (φs k) x - _)
          noncomm_ring
        have hχc := (hχ k).continuous
        have c1 : Continuous fun x => (χ k - φ) x * Bl k i x - Br k i x * (χ k - φ) x :=
          ((hχc.sub hφc).mul (hlc k i)).sub ((hrc k i).mul (hχc.sub hφc))
        have c2 : Continuous fun x => φ x * (Bl k i - β' i) x :=
          hφc.mul ((hlc k i).sub (hβl i))
        have c3 : Continuous fun x => -((Br k i - β i) x * φ x) :=
          (((hrc k i).sub (hβr i)).mul hφc).neg
        have c4 : Continuous fun x =>
            -(e.deriv i (φs k) - fun x => φ x * β' i x - β i x * φ x) x :=
          ((hdc i k).sub ((hφc.mul (hβl i)).sub ((hβr i).mul hφc))).neg
        rw [h1]
        refine (meanNorm_add_le e.isFrame ((c1.add c2).add c3) c4).trans (add_le_add
          ((meanNorm_add_le e.isFrame (c1.add c2) c3).trans (add_le_add
            ((meanNorm_add_le e.isFrame c1 c2).trans (add_le_add ?_ ?_)) ?_)) ?_)
        · refine meanNorm_le_mul e.isFrame (hχc.sub hφc) (add_nonneg (hL0 i) (hR0 i)) fun x => ?_
          refine (norm_sub_le _ _).trans ?_
          rw [add_mul]
          refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
          · rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hL i k x) (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_right (hR i k x) (norm_nonneg _)
        · exact meanNorm_le_mul e.isFrame ((hlc k i).sub (hβl i)) (abs_nonneg G) fun x =>
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              ((hG x (mem_univ x)).trans (le_abs_self G)) (norm_nonneg _))
        · refine meanNorm_le_mul e.isFrame ((hrc k i).sub (hβr i)) (abs_nonneg G) fun x => ?_
          rw [norm_neg, mul_comm |G|]
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
            ((hG x (mem_univ x)).trans (le_abs_self G)) (norm_nonneg _))
        · exact (meanNorm_le_mul e.isFrame
            ((hdc i k).sub ((hφc.mul (hβl i)).sub ((hβr i).mul hφc))) zero_le_one
              fun x => by rw [norm_neg, one_mul]; exact le_rfl).trans_eq (one_mul _)
      · simpa using (((hmean.const_mul (L i + R i)).add
          ((tendsto_meanNorm_sub_of_tendstoUniformly (e := e) (hl i)).const_mul |G|)).add
            ((tendsto_meanNorm_sub_of_tendstoUniformly (e := e) (hr i)).const_mul |G|)).add
              (tendsto_meanNorm_sub_of_tendstoUniformly (e := e) (hdφ i))
    have hcau : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, meanNorm e.toFun (φs k - φs l) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hm.eventually (gt_mem_nhds (half_pos hε)))
      refine ⟨N, fun k hk l hl => ?_⟩
      rw [← sub_add_sub_cancel (φs k) φ (φs l)]
      refine (meanNorm_add_le e.isFrame ((hc k).sub hφc) (hφc.sub (hc l))).trans_lt ?_
      have h : meanNorm e.toFun (φ - φs l) = meanNorm e.toFun (φs l - φ) := by
        simp only [meanNorm, eLpNorm_sub_comm]
      rw [h]
      linarith [hN k hk, hN l hl]
    obtain ⟨C', χ', hχ', hjet', hmean'⟩ := exists_approximants_succ e (n + 1)
      (fun k => (hφs k).1) (η := η) (fun k i => (hs k i).1.sub (hs k i).2) hcau hd
      (C := D + D) fun k i => (jetNorm_sub_le e.isFrame (n + 1) (hs k i).1 (hs k i).2).trans
        (add_le_add (hD k i).1 (hD k i).2)
    obtain ⟨S, hS0, hS⟩ :=
      exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
    refine ⟨|C'| + S * |C'|, χ', hχ', fun k x => ?_, fun k => ?_, ?_⟩
    · refine le_trans ?_ (le_add_of_nonneg_left (abs_nonneg C'))
      exact (hS _ (hχ' k) x).trans (mul_le_mul_of_nonneg_left
        ((jetNorm_mono (by omega) _).trans ((hjet' k).trans (le_abs_self C'))) hS0)
    · exact ((hjet' k).trans (le_abs_self C')).trans
        (le_add_of_nonneg_right (mul_nonneg hS0 (abs_nonneg C')))
    · refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (fun k => ?_)
        (by simpa using hmean'.add hm)
      rw [← sub_add_sub_cancel (χ' k) (φs k) φ]
      exact meanNorm_add_le e.isFrame ((hχ' k).continuous.sub (hc k)) ((hc k).sub hφc)

end FarTopology.InstantonClosed

end
