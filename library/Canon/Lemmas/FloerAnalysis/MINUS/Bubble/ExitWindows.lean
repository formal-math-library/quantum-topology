/-
Chains of windows with punctured limits for maps of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CPT.BoundedStrip
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.ExitChain
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.SliceMean

/-!
# Windows at first exits

Let continuous maps `f n` of the strip have uniform ends in a finite set and agree, as far as
punctured limits see, with maps `h n` of bounded Dirichlet integral.  If translates have
punctured limits, then a subsequence has windows of time, drifting apart, whose limits form a
chain from the lower to the upper end; one more sequence of times has a limit as well.

## Main results

* `FloerAnalysis.exists_exit_windows`: the chain.
-/

open Filter Set Metric MeasureTheory
open scoped ENNReal Topology

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A punctured limit passes to a sequence that eventually runs through the given one. -/
theorem IsPuncturedLimit.of_eventually_eq {f f' : ℕ → ℝ × ℝ → W} {q : ℝ} {B : Set (ℝ × ℝ)}
    {w : ℝ × ℝ → W} (h : IsPuncturedLimit f q B w) {χ : ℕ → ℕ} (hχ : Tendsto χ atTop atTop)
    (heq : ∀ᶠ n in atTop, f' n = f (χ n)) : IsPuncturedLimit f' q B w where
  finite := h.finite
  subset := h.subset
  tendsto U hU x hx := by
    obtain ⟨t, ht, hev⟩ := h.tendsto U hU x hx
    exact ⟨t, ht, ((hχ.eventually hev).and heq).mono fun n hn => hn.2 ▸ hn.1⟩
  tendsto_fderiv U hU x hx := by
    obtain ⟨t, ht, hev⟩ := h.tendsto_fderiv U hU x hx
    exact ⟨t, ht, ((hχ.eventually hev).and heq).mono fun n hn => by
      beta_reduce; rw [hn.2]; exact hn.1⟩
  concentrates z hz r hr :=
    ((hχ.eventually (h.concentrates z hz r hr)).and heq).mono fun n hn => hn.2 ▸ hn.1

variable [FiniteDimensional ℝ W]

/-- **Chains of windows.**  The continuous maps `f n` have values of norm at most `M` and uniform
ends in `Q`, the maps `h n` Dirichlet integrals at most `A`; translates of subsequences of both
have a common punctured limit in `N`, whose members have uniform ends in `Q`; and where a member
carries at most `θ` near the time zero, the mean over its slice at that time is `ρ`-near a point
of `Q`.  Then along a subsequence there are times `c i n`, drifting apart for `i < m`, equal to
`τ₀` for `i ≥ m`, with punctured limits `w i` of `h`; those with `i < m` form a chain from the
lower to the upper end. -/
theorem exists_exit_windows {f h : ℕ → ℝ × ℝ → W} {N : Set (ℝ × ℝ → W)} {Q : Set W}
    {A M q θ ρ : ℝ} (hA0 : 0 ≤ A) (hθ : 0 < θ) (hρ : 0 < ρ) (hQ : Q.Finite)
    (hsep : ∀ x ∈ Q, ∀ x' ∈ Q, dist x x' ≤ 2 * ρ → x = x')
    (hf : ∀ n, ContinuousOn (f n) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hfM : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖f n z‖ ≤ M)
    (hA : ∀ n, dirichletIntegral (h n) univ ≤ ENNReal.ofReal A)
    {x y : ℕ → W} (hx : ∀ n, x n ∈ Q) (hy : ∀ n, y n ∈ Q)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (f n z) (x n) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (f n z) (y n) < ε)
    (hN : ∀ w ∈ N, ContDiffOn ℝ 1 w (Icc (0 : ℝ) 1 ×ˢ univ))
    (hcompact : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ → ∃ (ψ : ℕ → ℕ) (B : Set (ℝ × ℝ)),
      ∃ w ∈ N, StrictMono ψ ∧
        IsPuncturedLimit (fun k z => f (φ (ψ k)) (z.1, z.2 + τ (ψ k))) q B w ∧
        IsPuncturedLimit (fun k z => h (φ (ψ k)) (z.1, z.2 + τ (ψ k))) q B w)
    (hends : ∀ w ∈ N, dirichletIntegral w univ ≤ ENNReal.ofReal A → ∃ p ∈ Q, ∃ p' ∈ Q,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (w z) p < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (w z) p' < ε)
    (hquiet : ∀ w ∈ N, dirichletIntegral w univ ≤ ENNReal.ofReal A →
      dirichletIntegral w (Ioc (-2) 2) ≤ ENNReal.ofReal θ →
        ∃ p ∈ Q, dist (sliceMean w 0) p < ρ)
    (τ₀ : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (m : ℕ) (g : ℕ → W) (c : ℕ → ℕ → ℝ) (B : ℕ → Set (ℝ × ℝ))
      (w : ℕ → ℝ × ℝ → W),
      StrictMono φ ∧ (∀ i, m ≤ i → ∀ n, c i n = τ₀ (φ n)) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Tendsto (fun n => |c i n - c j n|) atTop atTop) ∧
      (∀ i, w i ∈ N ∧ dirichletIntegral (w i) univ ≤ ENNReal.ofReal A ∧
        IsPuncturedLimit (fun n z => h (φ n) (z.1, z.2 + c i n)) q (B i) (w i)) ∧
      (∀ i ≤ m, g i ∈ Q) ∧ (∀ n, g 0 = x (φ n)) ∧ (∀ n, g m = y (φ n)) ∧
      ∀ i < m, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (w i z) (g i) < ε) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (w i z) (g (i + 1)) < ε) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ g i := by
  classical
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  let En : ℕ → ℝ → ℝ → ℝ := fun n a b => (dirichletIntegral (h n) (Ioc a b)).toReal
  let N' : Set (ℝ → W) := {γ | ∃ w ∈ N, dirichletIntegral w univ ≤ ENNReal.ofReal A ∧
    γ = sliceMean w}
  let F : (ℝ → W) → ℝ → ℝ → ℝ := fun γ a b =>
    if a = -2 ∧ b = 2 ∧ ∀ p ∈ Q, ρ ≤ dist (γ 0) p then θ else -1
  have hmono : ∀ (g : ℝ × ℝ → W) (C : Set ℝ), dirichletIntegral g C ≤ dirichletIntegral g univ :=
    fun g C => lintegral_mono_set (prod_mono subset_rfl (subset_univ _))
  have hfin : ∀ n (C : Set ℝ), dirichletIntegral (h n) C ≠ ⊤ := fun n C =>
    (((hmono _ C).trans (hA n)).trans_lt ENNReal.ofReal_lt_top).ne
  have hatBot : ∀ {g : ℝ × ℝ → W}, ContinuousOn g S → ∀ {p : W},
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (g z) p < ε) →
      Tendsto (sliceMean g) atBot (𝓝 p) := fun hg _ h =>
    tendsto_sliceMean hg fun ε hε => by
      obtain ⟨R, hR⟩ := h ε hε
      exact eventually_atBot.2 ⟨-R, fun t ht s hs => hR (s, t) ⟨hs, ht⟩⟩
  have hatTop : ∀ {g : ℝ × ℝ → W}, ContinuousOn g S → ∀ {p : W},
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (g z) p < ε) →
      Tendsto (sliceMean g) atTop (𝓝 p) := fun hg _ h =>
    tendsto_sliceMean hg fun ε hε => by
      obtain ⟨R, hR⟩ := h ε hε
      exact eventually_atTop.2 ⟨R, fun t ht s hs => hR (s, t) ⟨hs, ht⟩⟩
  have hshift : ∀ (n : ℕ) (a : ℝ), ContinuousOn (fun z => f n (z.1, z.2 + a)) S := fun n a =>
    (hf n).comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, z.2 + a)).continuousOn
      fun z hz => ⟨hz.1, mem_univ _⟩
  -- what a punctured limit of translates gives
  have hlimit : ∀ {φ : ℕ → ℕ} {τ : ℕ → ℝ} {B : Set (ℝ × ℝ)} {w : ℝ × ℝ → W}, w ∈ N →
      IsPuncturedLimit (fun k z => f (φ k) (z.1, z.2 + τ k)) q B w →
      IsPuncturedLimit (fun k z => h (φ k) (z.1, z.2 + τ k)) q B w →
      dirichletIntegral w univ ≤ ENNReal.ofReal A ∧
        TendstoLocallyUniformly (fun k t => sliceMean (f (φ k)) (τ k + t)) (sliceMean w) atTop := by
    intro φ τ B w hw hl hl'
    refine ⟨(hl'.dirichletIntegral_le_liminf MeasurableSet.univ).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)), ?_⟩
    · rw [dirichletIntegral_shift]
      exact (hmono _ _).trans (hA (φ k))
    · have := hl.tendstoLocallyUniformly_sliceMean (fun k => hshift _ _)
        (hN w hw).continuousOn fun k z hz => hfM (φ k) _ ⟨hz.1, mem_univ _⟩
      have heq : (fun k => sliceMean fun z => f (φ k) (z.1, z.2 + τ k)) =
          fun k t => sliceMean (f (φ k)) (τ k + t) := by
        funext k t
        simp [sliceMean, add_comm (τ k)]
      rwa [heq] at this
  have hEF : ExitFamily (fun n => sliceMean (f n)) En N' F Q A ρ (θ / 2) := by
    refine ⟨hρ, half_pos hθ, hQ, hsep, fun n => continuous_sliceMean (hf n),
      fun n => ⟨_, hx n, hatBot (hf n) (hbot n)⟩, fun n => ⟨_, hy n, hatTop (hf n) (htop n)⟩,
      fun n a b _ => ENNReal.toReal_nonneg, fun n a b c hab hbc => ?_, fun n a b _ => ?_,
      fun φ τ hφ => ?_, ?_, ?_⟩
    · simp only [En]
      rw [← ENNReal.toReal_add (hfin n _) (hfin n _), ← Ioc_union_Ioc_eq_Ioc hab hbc]
      congr 1
      rw [dirichletIntegral, dirichletIntegral, dirichletIntegral, prod_union,
        lintegral_union (measurableSet_Ioo.prod measurableSet_Ioc)
          (Disjoint.set_prod_right (Ioc_disjoint_Ioc_of_le le_rfl) _ _)]
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hmono _ _).trans (hA n))).trans_eq
        (ENNReal.toReal_ofReal hA0)
    · obtain ⟨ψ, B, w, hw, hψ, hl, hl'⟩ := hcompact φ τ hφ
      obtain ⟨hwA, hmean⟩ := hlimit (φ := fun k => φ (ψ k)) (τ := fun k => τ (ψ k)) hw hl hl'
      refine ⟨ψ, sliceMean w, hψ, ⟨w, hw, hwA, rfl⟩, hmean, fun a b c hab hc => ?_⟩
      rcases lt_or_ge c 0 with hneg | hc0
      · exact Eventually.of_forall fun k => hneg.trans_le ENNReal.toReal_nonneg
      simp only [F] at hc
      split_ifs at hc with hab'
      · obtain ⟨rfl, rfl, hfar⟩ := hab'
        have hlt : ENNReal.ofReal θ < dirichletIntegral w (Ioc (-2) 2) := by
          by_contra! hle
          obtain ⟨p, hp, hd⟩ := hquiet w hw hwA hle
          exact (hfar p hp).not_gt hd
        have hlt' := ((ENNReal.ofReal_le_ofReal hc.le).trans_lt hlt).trans_le
          (hl'.dirichletIntegral_le_liminf measurableSet_Ioc)
        filter_upwards [eventually_lt_of_lt_liminf hlt'] with k hk
        rw [dirichletIntegral_translate] at hk
        exact (ENNReal.ofReal_lt_iff_lt_toReal hc0 (hfin _ _)).1 hk
      · linarith
    · rintro _ ⟨w, hw, hwA, rfl⟩
      obtain ⟨p, hp, p', hp', h1, h2⟩ := hends w hw hwA
      exact ⟨p, hp, p', hp', hatBot (hN w hw).continuousOn h1, hatTop (hN w hw).continuousOn h2⟩
    · rintro v ⟨w, hw, hwA, rfl⟩ g hg - hd
      refine ⟨-2, 2, by norm_num, ?_⟩
      simp only [F]
      rw [if_pos]
      · linarith
      · refine ⟨trivial, trivial, fun p hp => ?_⟩
        by_contra! hlt
        have := hsep p hp g hg
          (by linarith [dist_triangle_left p g (sliceMean w 0)])
        rw [this] at hlt
        linarith
  obtain ⟨φ, m, g, τ, v, hφ, hc, -, hgQ, hg0, hgm⟩ := hEF.exists_chain
  -- one subsequence with punctured limits in all the windows
  let c' : ℕ → ℕ → ℝ := fun i n => if i < m then τ i n else τ₀ (φ n)
  obtain ⟨χ, hχ, hwin⟩ : ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ i, ∃ B, ∃ w ∈ N,
      IsPuncturedLimit (fun k z => f (φ (χ k)) (z.1, z.2 + c' i (χ k))) q B w ∧
      IsPuncturedLimit (fun k z => h (φ (χ k)) (z.1, z.2 + c' i (χ k))) q B w := by
    refine exists_subseq_forall (fun i χ hχ => ?_) fun i χ χ' σ hQ' hσ hev => ?_
    · obtain ⟨ψ, B, w, hw, hψ, hl⟩ := hcompact (φ ∘ χ) (fun k => c' i (χ k)) (hφ.comp hχ)
      exact ⟨ψ, hψ, B, w, hw, hl⟩
    · obtain ⟨B, w, hw, hl, hl'⟩ := hQ'
      exact ⟨B, w, hw, hl.of_eventually_eq hσ (hev.mono fun n hn => by simp only [hn]),
        hl'.of_eventually_eq hσ (hev.mono fun n hn => by simp only [hn])⟩
  choose B w hwN hwl hwl' using hwin
  have hwv : ∀ i < m, sliceMean (w i) = v i := fun i hi => by
    funext t
    have h1 := ((hlimit (φ := fun k => φ (χ k)) (τ := fun k => c' i (χ k)) (hwN i)
      (hwl i) (hwl' i)).2.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ t)
    have h2 := (((hc.tendsto i hi).tendstoLocallyUniformlyOn (s := univ)).tendsto_at
      (mem_univ t)).comp hχ.tendsto_atTop
    simp only [c', hi, if_true] at h1
    exact tendsto_nhds_unique h1 h2
  have hwA : ∀ i, dirichletIntegral (w i) univ ≤ ENNReal.ofReal A := fun i =>
    (hlimit (φ := fun k => φ (χ k)) (τ := fun k => c' i (χ k)) (hwN i) (hwl i) (hwl' i)).1
  have hmem : ∀ i : Fin (m + 1), g i ∈ Q := fun i => hgQ i (Nat.le_of_lt_succ i.2)
  have hchain : ∀ i : Fin m,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (w i z) (g i) < ε) ∧
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (w i z) (g (i + 1)) < ε) ∧
      ∃ z ∈ S, w i z ≠ g i := by
    intro i
    obtain ⟨p, hp, p', hp', h1, h2⟩ := hends _ (hwN i) (hwA i)
    have hb := hatBot (hN _ (hwN i)).continuousOn h1
    have ht := hatTop (hN _ (hwN i)).continuousOn h2
    rw [hwv i i.2] at hb ht
    obtain rfl := tendsto_nhds_unique hb (hc.tendsto_atBot i i.2)
    obtain rfl := tendsto_nhds_unique ht (hc.tendsto_atTop i i.2)
    refine ⟨h1, h2, ?_⟩
    by_contra! hall
    have h3 := dist_sliceMean_le (hN _ (hwN i)).continuousOn (t := 0) (p := g i) (ε := 0)
      fun s hs => (dist_eq_zero.2 (hall (s, 0) ⟨hs, mem_univ _⟩)).le
    rw [hwv i i.2, hc.dist_eq i i.2] at h3
    linarith
  have hgap : ∀ i j : Fin m, i ≠ j → Tendsto (fun n => |τ i n - τ j n|) atTop atTop := by
    intro i j hij
    wlog hlt : (i : ℕ) < j generalizing i j
    · refine (this j i hij.symm ?_).congr fun n => abs_sub_comm _ _
      have := Fin.val_ne_of_ne hij
      omega
    refine Filter.tendsto_atTop.2 fun R => ?_
    filter_upwards [hc.eventually_le (Nat.succ_le_of_lt hlt) j.2,
      (hc.gap i (by omega)).eventually_ge_atTop R] with n h1 h2
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨φ ∘ χ, m, g, fun i n => c' i (χ n), B, w, hφ.comp hχ, fun i hi n => ?_,
    fun i hi j hj hij => ?_, fun i => ⟨hwN i, hwA i, hwl' i⟩, fun i hi => hgQ i hi, fun n => ?_,
    fun n => ?_, fun i hi => hchain ⟨i, hi⟩⟩
  · simp [c', not_lt.2 hi]
  · simpa [c', hi, hj, Function.comp_def] using
      (hgap ⟨i, hi⟩ ⟨j, hj⟩ fun h => hij (congrArg Fin.val h)).comp hχ.tendsto_atTop
  · exact tendsto_nhds_unique (hg0 _) (hatBot (hf _) (hbot _))
  · exact tendsto_nhds_unique (hgm _) (hatTop (hf _) (htop _))

end FloerAnalysis
