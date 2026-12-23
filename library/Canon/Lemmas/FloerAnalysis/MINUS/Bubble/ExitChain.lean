/-
Chains of limit paths found by first exits from small balls about the possible ends.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Breaking

/-!
# Chains by first exits

Where bubbles can form, a path in the limit may stay near a possible end without being constant,
so the paths need not be uniformly near the ends between the members of a chain.  A weaker chain
still exists and suffices for counting: each member is a limit of translates by the first time
at which the paths leave the ball about the point where the member before it ends, and the chain
stops when it has reached the upper end of the paths.  Members carry an energy quantum, so there
are finitely many.

## Main definitions

* `FloerAnalysis.ExitFamily`: the hypotheses.
* `FloerAnalysis.IsExitChain`: a chain of first exits.

## Main results

* `FloerAnalysis.ExitFamily.exists_chain`: a subsequence has a chain from one end to the other.
-/

open Filter Set Topology

namespace FloerAnalysis

variable {P : Type*} [MetricSpace P]

/-- The paths `γ n`, of energy `E n a b` on `[a, b]`, have translates converging to members of
`N`, whose energy is `F`; all ends lie in the finite set `G`, whose points are more than `2 ρ`
apart, and a member that starts at a point of `G` and is at distance `ρ` from it at time zero
has energy above `ħ` on some interval. -/
structure ExitFamily (γ : ℕ → ℝ → P) (E : ℕ → ℝ → ℝ → ℝ) (N : Set (ℝ → P))
    (F : (ℝ → P) → ℝ → ℝ → ℝ) (G : Set P) (A ρ ħ : ℝ) : Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < ρ
  /-- The quantum is positive. -/
  quantum_pos : 0 < ħ
  /-- The set of possible ends is finite. -/
  finite : G.Finite
  /-- The possible ends are more than twice the radius apart. -/
  separated : ∀ g ∈ G, ∀ g' ∈ G, dist g g' ≤ 2 * ρ → g = g'
  /-- The paths are continuous. -/
  continuous : ∀ n, Continuous (γ n)
  /-- At the negative end the paths tend to possible ends. -/
  tendsto_atBot : ∀ n, ∃ g ∈ G, Tendsto (γ n) atBot (𝓝 g)
  /-- At the positive end the paths tend to possible ends. -/
  tendsto_atTop : ∀ n, ∃ g ∈ G, Tendsto (γ n) atTop (𝓝 g)
  /-- The energy is not negative. -/
  energy_nonneg : ∀ n a b, a ≤ b → 0 ≤ E n a b
  /-- The energy is additive. -/
  energy_add : ∀ n a b c, a ≤ b → b ≤ c → E n a b + E n b c = E n a c
  /-- The energy is bounded. -/
  energy_le : ∀ n a b, a ≤ b → E n a b ≤ A
  /-- Translates subconverge locally uniformly to members of the family, and the energy of the
  limit on an interval is not above the limit of the energies. -/
  compact : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ → ∃ (ψ : ℕ → ℕ) (v : ℝ → P),
    StrictMono ψ ∧ v ∈ N ∧
    TendstoLocallyUniformly (fun k t => γ (φ (ψ k)) (τ (ψ k) + t)) v atTop ∧
    ∀ a b c, a ≤ b → c < F v a b →
      ∀ᶠ k in atTop, c < E (φ (ψ k)) (τ (ψ k) + a) (τ (ψ k) + b)
  /-- The members of the family have both ends in `G`. -/
  ends : ∀ v ∈ N, ∃ g ∈ G, ∃ g' ∈ G, Tendsto v atBot (𝓝 g) ∧ Tendsto v atTop (𝓝 g')
  /-- A member that has left the ball about its lower end carries the quantum. -/
  quantum : ∀ v ∈ N, ∀ g ∈ G, Tendsto v atBot (𝓝 g) → dist (v 0) g = ρ →
    ∃ a b, a ≤ b ∧ ħ < F v a b

/-- The members `v 0, …, v (m - 1)` are limits of the translates of the paths `γ n` by the times
`τ i n`, which drift apart; `v i` runs from `g i` to `g (i + 1)` and is at distance `ρ` from
`g i` at time zero. -/
structure IsExitChain (γ : ℕ → ℝ → P) (E : ℕ → ℝ → ℝ → ℝ) (N : Set (ℝ → P))
    (F : (ℝ → P) → ℝ → ℝ → ℝ) (ρ : ℝ) (m : ℕ) (g : ℕ → P) (τ : ℕ → ℕ → ℝ) (v : ℕ → ℝ → P) :
    Prop where
  /-- Consecutive translations move apart. -/
  gap : ∀ i, i + 1 < m → Tendsto (fun n => τ (i + 1) n - τ i n) atTop atTop
  /-- The translates converge. -/
  tendsto : ∀ i < m, TendstoLocallyUniformly (fun n t => γ n (τ i n + t)) (v i) atTop
  /-- The limits belong to the family. -/
  mem : ∀ i < m, v i ∈ N
  /-- A limit starts at its point. -/
  tendsto_atBot : ∀ i < m, Tendsto (v i) atBot (𝓝 (g i))
  /-- A limit ends at the next point. -/
  tendsto_atTop : ∀ i < m, Tendsto (v i) atTop (𝓝 (g (i + 1)))
  /-- A limit has left the ball at time zero. -/
  dist_eq : ∀ i < m, dist (v i 0) (g i) = ρ
  /-- Energy is lower semicontinuous along the translates. -/
  energy_lt : ∀ i < m, ∀ a b c, a ≤ b → c < F (v i) a b →
    ∀ᶠ n in atTop, c < E n (τ i n + a) (τ i n + b)

/-- The translations of a chain are eventually in order. -/
theorem IsExitChain.eventually_le {γ : ℕ → ℝ → P} {E : ℕ → ℝ → ℝ → ℝ} {N : Set (ℝ → P)}
    {F : (ℝ → P) → ℝ → ℝ → ℝ} {ρ : ℝ} {m : ℕ} {g : ℕ → P} {τ : ℕ → ℕ → ℝ} {v : ℕ → ℝ → P}
    (h : IsExitChain γ E N F ρ m g τ v) {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    ∀ᶠ n in atTop, τ i n ≤ τ j n := by
  induction j, hij using Nat.le_induction with
  | base => exact Eventually.of_forall fun n => le_rfl
  | succ j _ ih =>
    filter_upwards [ih (by omega), (h.gap j hj).eventually_ge_atTop 0] with n hn hn'
    linarith

namespace ExitFamily

variable {γ : ℕ → ℝ → P} {E : ℕ → ℝ → ℝ → ℝ} {N : Set (ℝ → P)}
  {F : (ℝ → P) → ℝ → ℝ → ℝ} {G : Set P} {A ρ ħ : ℝ}

/-- A subsequence has the same exit family. -/
theorem comp (h : ExitFamily γ E N F G A ρ ħ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ExitFamily (γ ∘ φ) (E ∘ φ) N F G A ρ ħ where
  radius_pos := h.radius_pos
  quantum_pos := h.quantum_pos
  finite := h.finite
  separated := h.separated
  continuous n := h.continuous (φ n)
  tendsto_atBot n := h.tendsto_atBot (φ n)
  tendsto_atTop n := h.tendsto_atTop (φ n)
  energy_nonneg n := h.energy_nonneg (φ n)
  energy_add n := h.energy_add (φ n)
  energy_le n := h.energy_le (φ n)
  compact χ τ hχ := h.compact (φ ∘ χ) τ (hφ.comp hχ)
  ends := h.ends
  quantum := h.quantum

/-- The members of a chain share the energy. -/
theorem mul_quantum_le (h : ExitFamily γ E N F G A ρ ħ) {m : ℕ} {g : ℕ → P} {τ : ℕ → ℕ → ℝ}
    {v : ℕ → ℝ → P} (hc : IsExitChain γ E N F ρ m g τ v) (hg : ∀ i ≤ m, g i ∈ G) :
    (m : ℝ) * ħ ≤ A := by
  choose! a b hab hħ using fun i (hi : i < m) =>
    h.quantum _ (hc.mem i hi) _ (hg i hi.le) (hc.tendsto_atBot i hi) (hc.dist_eq i hi)
  have hwin : ∀ j < m, ∀ᶠ n in atTop,
      τ 0 n + a 0 ≤ τ j n + b j ∧ ((j : ℝ) + 1) * ħ ≤ E n (τ 0 n + a 0) (τ j n + b j) := by
    intro j hj
    induction j with
    | zero =>
      filter_upwards [hc.energy_lt 0 hj _ _ _ (hab 0 hj) (hħ 0 hj)] with n hn
      exact ⟨by linarith [hab 0 hj], by simpa using hn.le⟩
    | succ j ih =>
      filter_upwards [ih (by omega), hc.energy_lt _ hj _ _ _ (hab _ hj) (hħ _ hj),
        (hc.gap j hj).eventually_ge_atTop (b j - a (j + 1))] with n ⟨h1, h2⟩ h3 h4
      have h5 := hab _ hj
      have h6 := h.energy_nonneg n (τ j n + b j) (τ (j + 1) n + a (j + 1)) (by linarith)
      have h7 := h.energy_add n (τ 0 n + a 0) (τ j n + b j) (τ (j + 1) n + a (j + 1)) h1
        (by linarith)
      have h8 := h.energy_add n (τ 0 n + a 0) (τ (j + 1) n + a (j + 1)) (τ (j + 1) n + b (j + 1))
        (by linarith) (by linarith)
      refine ⟨by linarith, ?_⟩
      push_cast
      linarith
  cases m with
  | zero => simpa using (h.energy_nonneg 0 0 0 le_rfl).trans (h.energy_le 0 0 0 le_rfl)
  | succ k =>
    obtain ⟨n, h1, h2⟩ := (hwin k (Nat.lt_succ_self k)).exists
    push_cast
    linarith [h.energy_le n _ _ h1]

/-- **Chains by first exits.**  A subsequence has a chain from the lower end of its paths to
their upper end, with at most `A / ħ` members. -/
theorem exists_chain (h : ExitFamily γ E N F G A ρ ħ) :
    ∃ (φ : ℕ → ℕ) (m : ℕ) (g : ℕ → P) (τ : ℕ → ℕ → ℝ) (v : ℕ → ℝ → P), StrictMono φ ∧
      IsExitChain (γ ∘ φ) (E ∘ φ) N F ρ m g τ v ∧ (m : ℝ) * ħ ≤ A ∧ (∀ i ≤ m, g i ∈ G) ∧
      (∀ n, Tendsto (γ (φ n)) atBot (𝓝 (g 0))) ∧ ∀ n, Tendsto (γ (φ n)) atTop (𝓝 (g m)) := by
  classical
  let State : ℕ → Prop := fun m =>
    ∃ (φ : ℕ → ℕ) (g : ℕ → P) (τ : ℕ → ℕ → ℝ) (v : ℕ → ℝ → P), StrictMono φ ∧
      IsExitChain (γ ∘ φ) (E ∘ φ) N F ρ m g τ v ∧ (∀ i ≤ m, g i ∈ G) ∧
      ∀ n, Tendsto (γ (φ n)) atBot (𝓝 (g 0))
  have hbound : ∀ m, State m → (m : ℝ) * ħ ≤ A := fun m ⟨φ, g, τ, v, hφ, hc, hg, _⟩ =>
    (h.comp hφ).mul_quantum_le hc hg
  have hzero : State 0 := by
    choose g₀ hg₀ hg₀t using h.tendsto_atBot
    obtain ⟨x, hx, hinf⟩ : ∃ x ∈ G, ∃ᶠ n in atTop, g₀ n = x := by
      by_contra hne
      push Not at hne
      obtain ⟨n, hn⟩ := ((h.finite.eventually_all).2 hne).exists
      exact hn _ (hg₀ n) rfl
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hinf
    exact ⟨φ, fun _ => x, fun _ _ => 0, fun _ _ => x, hφ,
      ⟨fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
        fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
        fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
        fun i hi => absurd hi (by omega)⟩,
      fun _ _ => hx, fun n => hφ' n ▸ hg₀t (φ n)⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m, State m → m ≤ M := ⟨⌈A / ħ⌉₊, fun m hm => by
    have := (le_div_iff₀ h.quantum_pos).2 (hbound m hm)
    exact_mod_cast this.trans (Nat.le_ceil _)⟩
  have hm := Nat.findGreatest_spec (P := State) (Nat.zero_le M) hzero
  have hmax : ¬ State (Nat.findGreatest State M + 1) := fun hs => by
    have h1 := Nat.le_findGreatest (hM _ hs) hs
    omega
  have hA := hbound _ hm
  generalize Nat.findGreatest State M = m at hm hmax hA
  obtain ⟨φ, g, τ, v, hφ, hc, hgG, hbot⟩ := hm
  -- either the last point is the upper end along a subsequence
  by_cases htop : ∃ᶠ n in atTop, Tendsto (γ (φ n)) atTop (𝓝 (g m))
  · obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop htop
    exact ⟨φ ∘ ψ, m, g, fun i => τ i ∘ ψ, v, hφ.comp hψ,
      ⟨fun i hi => (hc.gap i hi).comp hψ.tendsto_atTop,
        fun i hi U hU x => (hc.tendsto i hi U hU x).imp fun s hs =>
          ⟨hs.1, hψ.tendsto_atTop.eventually hs.2⟩,
        hc.mem, hc.tendsto_atBot, hc.tendsto_atTop, hc.dist_eq,
        fun i hi a b c hab hc' => hψ.tendsto_atTop.eventually (hc.energy_lt i hi a b c hab hc')⟩,
      hA, hgG, fun n => hbot (ψ n), hψ'⟩
  -- or the paths leave the ball about it
  rw [not_frequently] at htop
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ R, ∀ᶠ n in atTop, ∃ a, (∀ i < m, τ i n + R₀ ≤ a) ∧
      ∀ t, (∀ i < m, τ i n + R₀ ≤ t) → (t ≤ a ∨ ∃ i < m, t ≤ τ i n + R) →
        dist (γ (φ n) t) (g m) < ρ := by
    cases m with
    | zero =>
      refine ⟨0, fun R => Eventually.of_forall fun n => ?_⟩
      obtain ⟨a, ha⟩ := eventually_atBot.1
        ((Metric.tendsto_nhds.1 (hbot n)) ρ h.radius_pos)
      exact ⟨a, fun i hi => absurd hi (by omega), fun t _ ht => ha t
        (ht.resolve_right fun ⟨i, hi, _⟩ => absurd hi (by omega))⟩
    | succ k =>
      obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1
        (hc.tendsto_atTop k (Nat.lt_succ_self k))) (ρ / 2) (half_pos h.radius_pos))
      refine ⟨R₀, fun R => ?_⟩
      have hu := Metric.tendstoUniformlyOn_iff.1
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
          ((hc.tendsto k (Nat.lt_succ_self k)).tendstoLocallyUniformlyOn
            (s := Icc R₀ (max R R₀)))) (ρ / 2) (half_pos h.radius_pos)
      filter_upwards [hu, (Set.finite_Iic k).eventually_all.2 fun i hi => hc.eventually_le hi (Nat.lt_succ_self k)] with n hn hn'
      refine ⟨τ k n + R₀, fun i hi => by linarith [hn' i (Nat.le_of_lt_succ hi)], fun t ht ht' => ?_⟩
      have h1 := ht k (Nat.lt_succ_self k)
      have h2 : t - τ k n ≤ max R R₀ := by
        rcases ht' with ht' | ⟨i, hi, ht'⟩
        · linarith [le_max_right R R₀]
        · linarith [hn' i (Nat.le_of_lt_succ hi), le_max_left R R₀]
      have h3 := hn (t - τ k n) ⟨by linarith, h2⟩
      simp only [Function.comp_apply, add_sub_cancel] at h3
      linarith [hR₀ (t - τ k n) (by linarith),
        dist_triangle_left (γ (φ n) t) (g (k + 1)) (v k (t - τ k n))]
  have hexit : ∀ᶠ n in atTop, ∃ s, (∀ i < m, τ i n + R₀ ≤ s) ∧ dist (γ (φ n) s) (g m) = ρ ∧
      ∀ t, (∀ i < m, τ i n + R₀ ≤ t) → t < s → dist (γ (φ n) t) (g m) < ρ := by
    filter_upwards [htop, hR₀ R₀] with n hn ⟨a, ha, hat⟩
    obtain ⟨y, hy, hyt⟩ := h.tendsto_atTop (φ n)
    have hne : y ≠ g m := fun he => hn (he ▸ hyt)
    obtain ⟨b, hb, hab⟩ : ∃ b, ρ ≤ dist (γ (φ n) b) (g m) ∧ a ≤ b := by
      refine Eventually.exists (f := atTop) (Eventually.and ?_ (eventually_ge_atTop a))
      filter_upwards [(Metric.tendsto_nhds.1 hyt) ρ h.radius_pos] with b hb
      by_contra hlt
      exact hne (h.separated y hy _ (hgG m le_rfl)
        (by linarith [not_le.1 hlt, dist_triangle_left y (g m) (γ (φ n) b)]))
    obtain ⟨s, has, -, hs, hlt⟩ := LimitFamily.exists_first_exit (h.continuous (φ n)) hab
      (hat a ha (Or.inl le_rfl)) hb
    exact ⟨s, fun i hi => (ha i hi).trans has.le, hs, fun t ht hts =>
      (le_total t a).elim (fun hle => hat t ht (Or.inl hle)) fun hle => hlt t ⟨hle, hts⟩⟩
  obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_eventually_atTop hexit
  choose s hsL hsρ hslt using hψ'
  obtain ⟨χ, w, hχ, hw, hconv, hlsc⟩ := h.compact (φ ∘ ψ) s (hφ.comp hψ)
  -- the exit drifts away from the members before
  have hgap : ∀ R, ∀ᶠ k in atTop, ∀ i < m, τ i (ψ (χ k)) + R ≤ s (χ k) := fun R => by
    filter_upwards [(hψ.comp hχ).tendsto_atTop.eventually (hR₀ R)] with k ⟨a, _, hat⟩ i hi
    by_contra hlt
    exact (hsρ (χ k)).not_lt (hat _ (hsL (χ k)) (Or.inr ⟨i, hi, (not_le.1 hlt).le⟩))
  have hpt := fun t : ℝ => ((hconv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at
    (mem_univ t)).dist (tendsto_const_nhds (x := g m))
  have h0 : dist (w 0) (g m) = ρ := tendsto_nhds_unique (hpt 0)
    ((tendsto_const_nhds (x := ρ)).congr fun k => by simp [hsρ (χ k)])
  have hneg : ∀ t < (0 : ℝ), dist (w t) (g m) ≤ ρ := fun t ht => le_of_tendsto (hpt t) <| by
    filter_upwards [hgap (R₀ - t)] with k hk
    exact (hslt (χ k) _ (fun i hi => by linarith [hk i hi]) (by linarith)).le
  obtain ⟨g₁, hg₁, g', hg', hwbot, hwtop⟩ := h.ends w hw
  have hg₁g : g₁ = g m := h.separated g₁ hg₁ _ (hgG m le_rfl) <| by
    have : dist g₁ (g m) ≤ ρ := le_of_tendsto (hwbot.dist tendsto_const_nhds)
      ((eventually_lt_atBot 0).mono fun t ht => hneg t ht)
    linarith [h.radius_pos]
  subst hg₁g
  refine absurd ?_ hmax
  refine ⟨φ ∘ ψ ∘ χ, Function.update g (m + 1) g',
    Function.update (fun i => τ i ∘ ψ ∘ χ) m (s ∘ χ), Function.update v m w,
    hφ.comp (hψ.comp hχ), ?_, fun i hi => ?_, fun n => ?_⟩
  · have hχ' := (hψ.comp hχ).tendsto_atTop
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact (hc.gap i hi').comp hχ'
      · rw [hi', Function.update_self, Function.update_of_ne (by omega)]
        refine Filter.tendsto_atTop.2 fun R => ?_
        filter_upwards [hgap R] with k hk
        have := hk i (by omega)
        simp only [Function.comp_apply]
        linarith
    all_goals rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · simp only [Function.update_of_ne hi'.ne]
      exact fun U hU x => (hc.tendsto i hi' U hU x).imp fun S hS =>
        ⟨hS.1, hχ'.eventually hS.2⟩
    · simpa using hconv
    · simpa [Function.update_of_ne hi'.ne] using hc.mem i hi'
    · simpa using hw
    · simpa [Function.update_of_ne hi'.ne, Function.update_of_ne (Nat.lt_succ_of_lt hi').ne]
        using hc.tendsto_atBot i hi'
    · simpa [Function.update_of_ne (Nat.lt_succ_self i).ne] using hwbot
    · simpa [Function.update_of_ne hi'.ne, Function.update_of_ne
        (show i + 1 ≠ m + 1 by omega)] using hc.tendsto_atTop i hi'
    · simpa using hwtop
    · simpa [Function.update_of_ne hi'.ne, Function.update_of_ne (Nat.lt_succ_of_lt hi').ne]
        using hc.dist_eq i hi'
    · simpa [Function.update_of_ne (Nat.lt_succ_self i).ne] using h0
    · simp only [Function.update_of_ne hi'.ne]
      exact fun a b c hab hc' => hχ'.eventually (hc.energy_lt i hi' a b c hab hc')
    · simpa using hlsc
  · rcases (Nat.le_succ_iff.1 hi) with hi' | rfl
    · rw [Function.update_of_ne (show i ≠ m + 1 by omega)]; exact hgG i hi'
    · rw [Function.update_self]; exact hg'
  · rw [Function.update_of_ne (show 0 ≠ m + 1 by omega)]
    exact hbot _

end ExitFamily

end FloerAnalysis
