/-
Ends of maps of the strip of finite Dirichlet integral, and the quantum of the Dirichlet
integral.
-/
import Canon.Lemmas.FloerAnalysis.CPT.BreakingStrip
import Canon.Lemmas.FloerAnalysis.CPT.StripTranslate
import Canon.Lemmas.FloerAnalysis.CPT.Windows

/-!
# Ends on the strip and the energy quantum

A map of the strip `[0, 1] × ℝ` with bounded second derivatives and finite Dirichlet integral,
whose two edges lie in compact sets with finitely many common points, tends uniformly to such a
point at each end.  In a family of maps closed under limits of translates, whose members that stay
near one of these points are constant, the non-constant members have Dirichlet integral above one
positive number.

## Main results

* `FloerAnalysis.exists_ends_of_dirichletIntegral_ne_top`: the ends.
* `FloerAnalysis.exists_dirichletIntegral_quantum`: the quantum.
-/

open Filter Set MeasureTheory
open scoped ENNReal Topology unitInterval

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Dirichlet integral over a window far from the origin is small. -/
theorem exists_dirichletIntegral_window_lt {f : ℝ × ℝ → W} (hE : dirichletIntegral f univ ≠ ⊤)
    {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → dirichletIntegral f (Icc (t - 1) (t + 1)) < θ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ,
      dirichletIntegral f univ < dirichletIntegral f (Ioc (-(k : ℝ)) k) + θ := by
    rcases eq_or_ne (dirichletIntegral f univ) 0 with h0 | h0
    · exact ⟨0, h0 ▸ hθ.trans_le le_add_self⟩
    have h := ENNReal.sub_lt_self hE h0 hθ.ne'
    conv_rhs at h => rw [dirichletIntegral_univ_eq_iSup]
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 h
    exact ⟨k, ENNReal.lt_add_of_sub_lt_right (Or.inl hE) hk⟩
  refine ⟨k + 2, fun t ht => ?_⟩
  have hdisj : Disjoint (Ioc (-(k : ℝ)) k) (Icc (t - 1) (t + 1)) := by
    refine disjoint_left.2 fun r hr hr' => ?_
    rcases abs_cases t with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith [hr.1, hr.2, hr'.1, hr'.2]
  have hsum : dirichletIntegral f (Ioc (-(k : ℝ)) k) +
      dirichletIntegral f (Icc (t - 1) (t + 1)) ≤ dirichletIntegral f univ := by
    rw [dirichletIntegral, dirichletIntegral, dirichletIntegral,
      ← lintegral_union (measurableSet_Ioo.prod measurableSet_Icc)
        (Disjoint.set_prod_right hdisj _ _)]
    exact lintegral_mono_set (union_subset (prod_mono subset_rfl (subset_univ _))
      (prod_mono subset_rfl (subset_univ _)))
  exact (ENNReal.add_lt_add_iff_left ((lintegral_mono_set
    (prod_mono subset_rfl (subset_univ _))).trans_lt hE.lt_top).ne).1 (hsum.trans_lt hk)

/-- **Ends.**  A map with bounded second derivatives and finite Dirichlet integral, whose edges
lie in two compact sets with finitely many common points, tends uniformly to common points at
both ends. -/
theorem exists_ends_of_dirichletIntegral_ne_top {f : ℝ × ℝ → W} {A B : Set W} (hA : IsCompact A)
    (hB : IsCompact B) (hfin : (A ∩ B).Finite) (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1 ×ˢ univ))
    {C : ℝ} (hC : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖iteratedFDerivWithin ℝ 2 f (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C)
    (h0 : ∀ t, f (0, t) ∈ A) (h1 : ∀ t, f (1, t) ∈ B) (hE : dirichletIntegral f univ ≠ ⊤) :
    ∃ q ∈ A ∩ B, ∃ q' ∈ A ∩ B,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (f z) q < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (f z) q' < ε := by
  obtain ⟨ρ, hρ, -, hsep⟩ := exists_separation hfin one_pos
  set γ := arcPath f hf.continuousOn with hγ
  -- far out every slice is near one common point
  have hnear : ∀ ε > 0, ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| →
      ∃ q ∈ A ∩ B, dist (γ t) (ContinuousMap.const I q) < ε := by
    intro ε hε
    obtain ⟨θ, hθ, hwin⟩ := exists_slice_near_inter_of_norm_iteratedFDerivWithin_two_le hA hB
      (ι := Unit) (f := fun _ => f) (fun _ => hf) (fun _ => hC) (fun _ => h0) (fun _ => h1) hε
    obtain ⟨T, hT⟩ := exists_dirichletIntegral_window_lt hE hθ
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨q, hq, hdist⟩ := hwin () t (hT t ht)
    exact ⟨q, hq, (ContinuousMap.dist_lt_iff hε).2 fun s => by simpa [hγ] using hdist s s.2⟩
  obtain ⟨T, hT⟩ := hnear ρ hρ
  -- on a connected set of such times the point does not change
  have hend : ∀ K : Set ℝ, IsPreconnected K → (∀ t ∈ K, max T 0 ≤ |t|) → K.Nonempty →
      ∃ q ∈ A ∩ B, ∀ t ∈ K, dist (γ t) (ContinuousMap.const I q) < ρ := by
    intro K hK hKT ⟨t₀, ht₀⟩
    obtain ⟨q, hq, hqd⟩ := hT t₀ ((le_max_left _ _).trans (hKT t₀ ht₀))
    refine ⟨q, hq, fun t ht => ?_⟩
    by_contra hne
    set U := Metric.ball (ContinuousMap.const I q) ρ
    set V := ⋃ q' ∈ (A ∩ B) \ {q}, Metric.ball (ContinuousMap.const I q') ρ
    have hUV : Disjoint U V := by
      refine disjoint_iUnion₂_right.2 fun q' hq' => Metric.ball_disjoint_ball ?_
      by_contra hlt
      refine hq'.2 (hsep q' hq'.1 q hq ?_)
      have h2 : dist q q' ≤ dist (ContinuousMap.const I q) (ContinuousMap.const I q') := by
        simpa using ContinuousMap.dist_apply_le_dist (0 : I) (f := ContinuousMap.const I q)
          (g := ContinuousMap.const I q')
      linarith [dist_comm q q']
    have hsub := (hK.image γ γ.continuous.continuousOn).subset_left_of_subset_union
      Metric.isOpen_ball (isOpen_biUnion fun _ _ => Metric.isOpen_ball) hUV ?_
      ⟨γ t₀, mem_image_of_mem _ ht₀, hqd⟩
    · exact hne (hsub (mem_image_of_mem _ ht))
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨q', hq', hq'd⟩ := hT r ((le_max_left _ _).trans (hKT r hr))
      by_cases hqq : q' = q
      · subst hqq; exact Or.inl hq'd
      · exact Or.inr (mem_iUnion₂.2 ⟨q', ⟨hq', hqq⟩, hq'd⟩)
  -- so both ends have uniform limits
  have hlim : ∀ q ∈ A ∩ B, ∀ l : Filter ℝ, (∀ᶠ t in l, dist (γ t) (ContinuousMap.const I q) < ρ) →
      (∀ T' : ℝ, ∀ᶠ t in l, T' ≤ |t|) →
      ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, dist (f (s, t)) q < ε := by
    intro q hq l hl hbig ε hε
    obtain ⟨T', hT'⟩ := hnear (min ε ρ) (lt_min hε hρ)
    filter_upwards [hl, hbig T'] with t ht htT s hs
    obtain ⟨q', hq', hd⟩ := hT' t htT
    have hqq : q' = q := by
      refine hsep q' hq' q hq ?_
      have h2 : dist q' q ≤ dist (ContinuousMap.const I q') (ContinuousMap.const I q) := by
        simpa using ContinuousMap.dist_apply_le_dist (0 : I) (f := ContinuousMap.const I q')
          (g := ContinuousMap.const I q)
      linarith [dist_triangle_left (ContinuousMap.const I q') (ContinuousMap.const I q) (γ t),
        min_le_right ε ρ]
    subst hqq
    have h3 := (ContinuousMap.dist_apply_le_dist (⟨s, hs⟩ : I)).trans_lt hd
    simp [hγ] at h3
    exact h3.1
  obtain ⟨q, hq, hqK⟩ := hend (Iic (-max T 0)) isPreconnected_Iic
    (fun t ht => by linarith [neg_le_abs t, (mem_Iic.1 ht)]) nonempty_Iic
  obtain ⟨q', hq', hqK'⟩ := hend (Ici (max T 0)) isPreconnected_Ici
    (fun t ht => by linarith [le_abs_self t, (mem_Ici.1 ht)]) nonempty_Ici
  refine ⟨q, hq, q', hq', fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨a, ha⟩ := eventually_atBot.1 (hlim q hq atBot
      (eventually_atBot.2 ⟨-max T 0, fun t ht => hqK t ht⟩)
      (fun T' => (eventually_le_atBot (-T')).mono fun t ht => by linarith [neg_le_abs t]) ε hε)
    exact ⟨-a, fun z hz => ha z.2 (by simpa using hz.2) z.1 hz.1⟩
  · obtain ⟨a, ha⟩ := eventually_atTop.1 (hlim q' hq' atTop
      (eventually_atTop.2 ⟨max T 0, fun t ht => hqK' t ht⟩)
      (fun T' => (eventually_ge_atTop T').mono fun t ht => by linarith [le_abs_self t]) ε hε)
    exact ⟨a, fun z hz => ha z.2 hz.2 z.1 hz.1⟩

/-- **Quantum.**  Let the members of `N` of Dirichlet integral at most `A` be closed under limits
of translates, have uniform ends in `Q`, and be constant when they stay `ρ`-near a point of `Q`.
Then those that are not constant have Dirichlet integral above one positive number. -/
theorem exists_dirichletIntegral_quantum [FiniteDimensional ℝ W] {N : Set (ℝ × ℝ → W)}
    {Q : Set W} {A ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ q ∈ Q, ∀ q' ∈ Q, dist q q' ≤ 2 * ρ → q = q')
    (hN : ∀ w ∈ N, ContDiffOn ℝ 1 w (Icc (0 : ℝ) 1 ×ˢ univ))
    (hcompact : ∀ (v : ℕ → ℝ × ℝ → W) (τ : ℕ → ℝ), (∀ n, v n ∈ N) →
      (∀ n, dirichletIntegral (v n) univ ≤ ENNReal.ofReal A) →
      ∃ (ψ : ℕ → ℕ), ∃ w ∈ N, StrictMono ψ ∧
      (∀ R : ℝ, ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ stripBox (-R) R,
        dist (v (ψ k) (z.1, z.2 + τ (ψ k))) (w z) < ε) ∧
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Tendsto
        (fun k => fderiv ℝ (fun z => v (ψ k) (z.1, z.2 + τ (ψ k))) z) atTop
        (𝓝 (fderiv ℝ w z)))
    (hends : ∀ w ∈ N, dirichletIntegral w univ ≤ ENNReal.ofReal A → ∃ q ∈ Q, ∃ q' ∈ Q,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (w z) q < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (w z) q' < ε)
    (htrap : ∀ w ∈ N, dirichletIntegral w univ ≤ ENNReal.ofReal A → ∀ q ∈ Q,
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist (w z) q ≤ ρ) →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w z = q) :
    ∃ ħ > 0, ∀ w ∈ N, dirichletIntegral w univ ≤ ENNReal.ofReal A → ∀ q ∈ Q,
      (∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w z ≠ q) →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (w z) q < ε) →
        ENNReal.ofReal ħ < dirichletIntegral w univ := by
  by_contra hne
  push Not at hne
  choose v hv hvA q hqQ hvne hvbot hvħ using fun n : ℕ => hne (1 / (n + 1)) (by positivity)
  -- an exit from the ball around the negative end
  have hexit : ∀ n, ∃ t,
      dist (arcPath (v n) (hN _ (hv n)).continuousOn t) (ContinuousMap.const I (q n)) = ρ := by
    intro n
    have hc := (arcPath (v n) (hN _ (hv n)).continuousOn).continuous
    obtain ⟨R, hR⟩ := hvbot n ρ hρ
    have ha : ∀ t ≤ -R,
        dist (arcPath (v n) (hN _ (hv n)).continuousOn t) (ContinuousMap.const I (q n)) < ρ :=
      fun t ht => (ContinuousMap.dist_lt_iff hρ).2 fun s => by
        simpa using hR ((s : ℝ), t) ⟨s.2, ht⟩
    obtain ⟨b, hb⟩ : ∃ b,
        ρ < dist (arcPath (v n) (hN _ (hv n)).continuousOn b) (ContinuousMap.const I (q n)) := by
      by_contra! hle
      obtain ⟨z, hz, hzne⟩ := hvne n
      refine hzne (htrap _ (hv n) (hvA n) _ (hqQ n) (fun z hz => ?_) z hz)
      simpa using (ContinuousMap.dist_apply_le_dist (⟨z.1, hz.1⟩ : I)).trans (hle z.2)
    have hab : -R ≤ b := le_of_not_ge fun h => (ha b h).not_gt hb
    obtain ⟨t, -, -, ht, -⟩ :=
      LimitFamily.exists_first_exit hc hab (ha _ le_rfl) hb.le
    exact ⟨t, ht⟩
  choose τ hτ using hexit
  obtain ⟨ψ, w, hw, hψ, hconv, hder⟩ := hcompact v τ hv hvA
  have hlow : ∀ j : ℕ, dirichletIntegral w (Ioc (-(j : ℝ)) j) = 0 := by
    intro j
    refine le_antisymm ((dirichletIntegral_le_liminf hder measurableSet_Ioc).trans ?_) bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => liminf_le_of_frequently_le' ?_
    refine (hψ.tendsto_atTop.eventually ((tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).eventually_lt_const (NNReal.coe_pos.2 hε))).frequently.mono fun k hk => ?_
    rw [dirichletIntegral_translate, zero_add]
    refine ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans
      (hvħ (ψ k))).trans ?_
    exact (ENNReal.ofReal_le_ofReal hk.le).trans_eq ENNReal.ofReal_coe_nnreal
  have hw0 : dirichletIntegral w univ = 0 := by
    rw [dirichletIntegral_univ_eq_iSup]
    exact le_antisymm (iSup_le fun k => (hlow k).le) bot_le
  have hconst := eqOn_const_of_dirichletIntegral_eq_zero (hN w hw) hw0
  obtain ⟨q₁, hq₁, -, -, hbot, -⟩ := hends w hw (hw0 ▸ bot_le)
  have hwq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w z = q₁ := fun z hz => by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨R, hR⟩ := hbot ε hε
    rw [hconst z hz ((0 : ℝ), -R) ⟨by simp, mem_univ _⟩]
    exact (hR ((0 : ℝ), -R) ⟨by simp, mem_Iic.2 le_rfl⟩).le
  obtain ⟨k, hk⟩ := (hconv 0 (ρ / 2) (half_pos hρ)).exists
  have h1 : dist (arcPath (v (ψ k)) (hN _ (hv _)).continuousOn (τ (ψ k)))
      (ContinuousMap.const I q₁) ≤ ρ / 2 :=
    (ContinuousMap.dist_le (half_pos hρ).le).2 fun s => by
      have h2 := (hk ((s : ℝ), 0) ⟨s.2, by simp⟩).le
      rw [hwq _ ⟨s.2, mem_univ _⟩, zero_add] at h2
      simpa using h2
  have h2 := hτ (ψ k)
  have hle : dist q₁ (q (ψ k)) ≤
      dist (ContinuousMap.const I q₁) (ContinuousMap.const I (q (ψ k))) := by
    simpa using ContinuousMap.dist_apply_le_dist (0 : I) (f := ContinuousMap.const I q₁)
      (g := ContinuousMap.const I (q (ψ k)))
  have h3 := dist_triangle_left (ContinuousMap.const I q₁) (ContinuousMap.const I (q (ψ k)))
    (arcPath (v (ψ k)) (hN _ (hv _)).continuousOn (τ (ψ k)))
  have hqq : q₁ = q (ψ k) := hsep q₁ hq₁ _ (hqQ (ψ k)) (by linarith)
  rw [← hqq] at h2
  linarith

end FloerAnalysis
