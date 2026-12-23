/-
Where a sequence with energy in small squares concentrates.
-/
import Canon.Lemmas.FloerAnalysis.CPT.BoundedStrip
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Concentration

/-!
# Concentration of a sequence with bounded Dirichlet integral

For one map of finite Dirichlet integral small squares carry little, wherever they lie.  So when
the maps of a sequence do not have this uniformly, a subsequence carries a fixed amount in
squares that shrink, about points at a fixed distance from the boundary of the domain.

## Main results

* `FloerAnalysis.exists_forall_squareIntegral_le`: small squares of one map.
* `FloerAnalysis.exists_concentration_of_not_small`: the subsequence and the points.
-/

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Small squares of one map of finite Dirichlet integral carry little, wherever they lie. -/
theorem exists_forall_squareIntegral_le {f : ℝ × ℝ → W}
    (hf : dirichletIntegral f univ ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ z, ∀ s ≤ r, squareIntegral f z s ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ := volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) hf
    (ENNReal.ofReal_pos.2 hη).ne'
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r))
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => ENNReal.ofReal ((2 * r) * (2 * r))) (𝓝 0) (𝓝 0) := by
      have h' := ENNReal.tendsto_ofReal
        ((show Continuous fun r : ℝ => 2 * r * (2 * r) by fun_prop).tendsto 0)
      simpa using h'
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [ENNReal.ofReal_mul (by positivity)]
  obtain ⟨r, hr, hrpos⟩ := (((tendsto_order.1 hlim).2 δ hδ).and self_mem_nhdsWithin).exists
  refine ⟨r, hrpos, fun z s hs => ?_⟩
  refine le_trans ?_ (hsmall (closedBall z s) ?_).le
  · rw [squareIntegral, Measure.restrict_restrict measurableSet_closedBall, inter_comm]
  · refine lt_of_le_of_lt ((Measure.restrict_apply_le _ _).trans
      (measure_mono (closedBall_subset_closedBall hs))) ?_
    rwa [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_closedBall, Real.volume_closedBall]

/-- **Concentration.**  If small squares in the domains do not carry little uniformly along a
sequence of maps of bounded Dirichlet integral, then a subsequence carries more than a fixed
amount in shrinking squares about points whose `δ`-square lies in the domain of their map. -/
theorem exists_concentration_of_not_small {f : ℕ → ℝ × ℝ → W} {D : ℕ → Set (ℝ × ℝ)} {A : ℝ}
    (hA : ∀ n, dirichletIntegral (f n) univ ≤ ENNReal.ofReal A)
    (h : ¬ ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ n,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ D n →
        squareIntegral (f n) z s ≤ ENNReal.ofReal η) :
    ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ (σ : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (ρ : ℕ → ℝ), StrictMono σ ∧
      Tendsto ρ atTop (𝓝 0) ∧ ∀ k, z k ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
        closedBall (z k) δ ⊆ D (σ k) ∧ ENNReal.ofReal η < squareIntegral (f (σ k)) (z k) (ρ k) := by
  push Not at h
  obtain ⟨η, hη, δ, hδ, hbad⟩ := h
  choose r hr hsmall using fun n => exists_forall_squareIntegral_le
    ((hA n).trans_lt ENNReal.ofReal_lt_top).ne hη
  -- beyond any index there is one with energy in a square of radius at most `1 / (k + 1)`
  have key : ∀ (N k : ℕ), ∃ n > N, ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∃ s : ℝ,
      0 ≤ s ∧ s ≤ 1 / ((k : ℝ) + 1) ∧ closedBall z δ ⊆ D n ∧
        ENNReal.ofReal η < squareIntegral (f n) z s := by
    intro N k
    set ρ := min (1 / ((k : ℝ) + 1))
      ((Finset.range (N + 1)).inf' Finset.nonempty_range_add_one r) with hρ
    have hρpos : 0 < ρ := lt_min (by positivity)
      ((Finset.lt_inf'_iff _).2 fun n _ => hr n)
    obtain ⟨n, z, hz, s, hs, hD, hlt⟩ := hbad ρ hρpos
    refine ⟨n, not_le.1 fun hn => hlt.not_ge (hsmall n z s ?_), z, hz, max s 0,
      le_max_right _ _, max_le (hs.trans (min_le_left _ _)) (by positivity), hD,
      hlt.trans_le (lintegral_mono_set (inter_subset_inter_right _
        (closedBall_subset_closedBall (le_max_left _ _))))⟩
    exact hs.trans ((min_le_right _ _).trans
      (Finset.inf'_le r (Finset.mem_range.2 (Nat.lt_succ_of_le hn))))
  choose n hn z hz s hs0 hs hD hlt using key
  set σ : ℕ → ℕ := fun k => Nat.rec (n 0 0) (fun k p => n p (k + 1)) k with hσ
  have hmono : StrictMono σ := strictMono_nat_of_lt_succ fun k => hn (σ k) (k + 1)
  set N : ℕ → ℕ := fun k => Nat.casesOn k 0 σ with hN
  have hσN : ∀ k, σ k = n (N k) k := fun k => by cases k <;> rfl
  refine ⟨η, hη, δ, hδ, σ, fun k => z (N k) k, fun k => s (N k) k, hmono, ?_, fun k =>
    ⟨hz _ _, hσN k ▸ hD _ _, by rw [hσN]; exact hlt _ _⟩⟩
  exact squeeze_zero (fun k => hs0 _ _) (fun k => hs _ _)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- About a limit of the centres every square eventually carries more than the amount. -/
theorem eventually_lt_squareIntegral_of_tendsto {f : ℕ → ℝ × ℝ → W} {z : ℕ → ℝ × ℝ}
    {z' : ℝ × ℝ} {ρ : ℕ → ℝ} {η : ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 z')) (h : ∀ k, ENNReal.ofReal η < squareIntegral (f k) (z k) (ρ k))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, ENNReal.ofReal η < squareIntegral (f k) z' r := by
  filter_upwards [hρ.eventually_lt_const (half_pos hr),
    hz.eventually (ball_mem_nhds z' (half_pos hr))] with k hk hk'
  refine (h k).trans_le (squareIntegral_mono _ fun y hy => ?_)
  rw [mem_closedBall] at hy ⊢
  linarith [dist_triangle y (z k) z', mem_ball.1 hk']

end FloerAnalysis
