/-
Smooth contractions of null-homotopic loops of an open set.
-/
import Canon.Lemmas.Supplements.Monopole.PathClasses.LinePath
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth contractions

A loop in an open set of a normed space, null-homotopic there, is contracted smoothly and without
moving its ends, up to an error that a segment in the set repairs.

## Main result

* `FloerAnalysis.Orientation.exists_smooth_contraction`
-/

open Set Filter unitInterval
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

/-- **Contraction.**  A smooth family, at rest at early and late times, that joins the base point to
a loop near the given one. -/
theorem exists_smooth_contraction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V}
    (hU : IsOpen U) {x : U} {p : Path x x} (hp : p.Homotopic (.refl x)) :
    ∃ (K : ℝ × ℝ → V) (T : ℝ), ContDiff ℝ ∞ K ∧ (∀ t, K (0, t) = x) ∧
      (∀ τ t, T ≤ |t| → K (τ, t) = x) ∧ ∀ (τ μ : I) (t : ℝ),
        K (τ, t) + (μ : ℝ) • ((p (sigmoid t) : V) - K (1, t)) ∈ U := by
  obtain ⟨H⟩ := hp
  have hc : Continuous fun a => (H a : V) := continuous_subtype_val.comp H.continuous
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_range hc).exists_thickening_subset_open hU
    (range_subset_iff.2 fun a => (H a).2)
  have hε : 0 < δ / 4 := by positivity
  -- the homotopy rests at the base point near both ends, up to an error
  obtain ⟨η, hη, hηH⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hc) (δ / 4) hε
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ t, T ≤ |t| → ∀ s, ‖(H (s, sigmoid t) : V) - x‖ < δ / 4 := by
    obtain ⟨A, hA⟩ := eventually_atTop.1
      (tendsto_sigmoid_atTop.eventually (Metric.ball_mem_nhds _ hη))
    obtain ⟨B, hB⟩ := eventually_atBot.1
      (tendsto_sigmoid_atBot.eventually (Metric.ball_mem_nhds _ hη))
    refine ⟨max A (-B), fun t ht s => ?_⟩
    rw [← dist_eq_norm]
    rcases le_abs.1 ht with h | h
    · have := hηH (a := (s, sigmoid t)) (b := (s, 1))
        (by simpa [Prod.dist_eq, hη] using hA t ((le_max_left _ _).trans h))
      rwa [H.target] at this
    · have := hηH (a := (s, sigmoid t)) (b := (s, 0))
        (by simpa [Prod.dist_eq, hη] using hB t (by linarith [(le_max_right _ _).trans h]))
      rwa [H.source] at this
  set a : ℝ → I := fun τ => σ (projIcc 0 1 zero_le_one (2 * τ - 1 / 2)) with ha
  set ρ : ℝ → I := fun t => projIcc 0 1 zero_le_one (T + 1 - |t|) with hρ
  set g : ℝ × ℝ → V := fun q => x + (ρ q.2 : ℝ) • ((H (a q.1, sigmoid q.2) : V) - x) with hg
  have hac : Continuous a := continuous_symm.comp (continuous_projIcc.comp (by fun_prop))
  have hρc : Continuous ρ := continuous_projIcc.comp (by fun_prop)
  have hgc : Continuous g := continuous_const.add ((continuous_subtype_val.comp
    (hρc.comp continuous_snd)).smul ((hc.comp ((hac.comp continuous_fst).prodMk
      (continuous_sigmoid.comp continuous_snd))).sub continuous_const))
  have hgH : ∀ q, ‖g q - H (a q.1, sigmoid q.2)‖ < δ / 4 := fun q => by
    rcases le_or_gt T |q.2| with h | h
    · rw [show g q - H (a q.1, sigmoid q.2) =
        -((1 - (ρ q.2 : ℝ)) • ((H (a q.1, sigmoid q.2) : V) - x)) by simp only [hg]; module,
        norm_neg, norm_smul, Real.norm_of_nonneg (one_minus_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (one_minus_le_one _)).trans_lt (hT _ h _)
    · have : ρ q.2 = 1 := projIcc_of_right_le _ (by linarith)
      simpa [hg, this] using hε
  have hg1 : ∀ q : ℝ × ℝ, q.1 < 1 / 4 ∨ T + 1 < |q.2| → g q = x := fun q hq => by
    rcases hq with h | h
    · have : a q.1 = 1 := by
        rw [ha]
        simp only [projIcc_of_le_left zero_le_one (show 2 * q.1 - 1 / 2 ≤ 0 by linarith)]
        exact symm_zero
      simp [hg, this]
    · have : ρ q.2 = 0 := projIcc_of_le_left _ (by linarith)
      simp [hg, this]
  obtain ⟨K, hK, hKg, hKS, -⟩ := hgc.exists_contDiff_approx_and_eqOn ⊤ (ε := fun _ => δ / 4)
    continuous_const (fun _ => hε) (S := {q | q.1 ≤ 0} ∪ {q | T + 2 ≤ |q.2|})
    (U := {q | q.1 < 1 / 4} ∪ {q | T + 1 < |q.2|})
    ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_snd.abs))
    (((isOpen_lt continuous_fst continuous_const).union
      (isOpen_lt continuous_const continuous_snd.abs)).mem_nhdsSet.2
        (union_subset_union (fun q (hq : q.1 ≤ 0) => hq.trans_lt (by norm_num))
          fun q (hq : T + 2 ≤ |q.2|) => lt_of_lt_of_le (by linarith) hq))
    (contDiffOn_const.congr hg1)
  refine ⟨K, T + 2, hK, fun t => ?_, fun τ t ht => ?_, fun τ μ t => ?_⟩
  · exact (hKS (.inl (le_refl (0 : ℝ)))).trans (hg1 _ (.inl (by norm_num)))
  · exact (hKS (.inr ht)).trans (hg1 _ (.inr (lt_of_lt_of_le (by linarith) ht)))
  · refine hδU (Metric.mem_thickening_iff.2 ⟨_, mem_range_self (a τ, sigmoid t), ?_⟩)
    have h1 : (H (a 1, sigmoid t) : V) = p (sigmoid t) := by
      have : a 1 = 0 := by
        rw [ha]
        simp only [projIcc_of_right_le zero_le_one (show (1 : ℝ) ≤ 2 * 1 - 1 / 2 by norm_num)]
        exact symm_one
      rw [this, H.apply_zero]
      rfl
    have e : K (τ, t) + (μ : ℝ) • ((p (sigmoid t) : V) - K (1, t)) - H (a τ, sigmoid t) =
        (K (τ, t) - g (τ, t)) + (g (τ, t) - H (a τ, sigmoid t)) -
          (μ : ℝ) • ((K (1, t) - g (1, t)) + (g (1, t) - H (a 1, sigmoid t))) := by
      rw [h1]; module
    have hk : ∀ q, ‖(K q - g q) + (g q - H (a q.1, sigmoid q.2))‖ < δ / 2 := fun q =>
      (norm_add_le _ _).trans_lt (by linarith [dist_eq_norm (K q) (g q) ▸ hKg q, hgH q])
    rw [dist_eq_norm, e]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg (nonneg μ)]
    linarith [hk (τ, t), (mul_le_of_le_one_left (norm_nonneg _) (le_one μ)).trans_lt (hk (1, t))]

end FloerAnalysis.Orientation
