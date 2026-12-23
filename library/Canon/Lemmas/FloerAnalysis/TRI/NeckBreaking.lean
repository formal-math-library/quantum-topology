/-
Breaking of paths in a neck between two limits.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerBreaking
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Breaking in a neck

When a polygon degenerates its middle is, in strip coordinates, a path in a space of arcs on an
interval `[b n, c n]` of times whose length tends to infinity, with starts at both ends that
converge to half paths.  Such a sequence breaks into a chain from the limit of the first half path
to that of the second.  The proof stops the paths at times `d n` that go to infinity from both
ends and at which they tend to the second limit: the stopped paths satisfy the hypotheses of
breaking at a corner, constant paths being added to the possible limits.

## Main results

* `FloerAnalysis.CornerBreaking.NeckInput`: the analytic input on intervals.
* `FloerAnalysis.CornerBreaking.NeckInput.exists_chain`: the chain.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace FloerAnalysis

namespace CornerBreaking

variable {P : Type*} [MetricSpace P] {Line : (ℝ → P) → Prop} {G : Set P} {ε κ : ℝ}
  {γ : ℕ → ℝ → P} {b c : ℕ → ℝ} {E : ℕ → ℝ → ℝ}

/-- What the analysis gives for paths `γ n` on the intervals `[b n, c n]`: the conditions of
`CornerBreaking.Input`, asked only of translations that go to infinity from both ends. -/
structure NeckInput (Line : (ℝ → P) → Prop) (G : Set P) (ε κ : ℝ) (γ : ℕ → ℝ → P)
    (b c : ℕ → ℝ) (E : ℕ → ℝ → ℝ) : Prop where
  le : ∀ n, b n ≤ c n
  pos_radius : 0 < ε
  pos_quantum : 0 < κ
  continuousOn : ∀ n, ContinuousOn (γ n) (Icc (b n) (c n))
  nonneg : ∀ n, ∀ t ∈ Icc (b n) (c n), 0 ≤ E n t
  antitone : ∀ n, AntitoneOn (E n) (Icc (b n) (c n))
  exists_translatesTo : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ τ : ℕ → ℝ,
    Tendsto (fun n => τ n - b (φ n)) atTop atTop →
    Tendsto (fun n => c (φ n) - τ n) atTop atTop →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v, Line v ∧
        TranslatesTo (fun n => γ (φ (ψ n))) (fun n => τ (ψ n)) v
  exists_tendsto_atBot : ∀ v, Line v → ∃ g ∈ G, Tendsto v atBot (𝓝 g)
  exists_tendsto_atTop : ∀ v, Line v → ∃ g ∈ G, Tendsto v atTop (𝓝 g)
  eq_of_forall_dist_le : ∀ v, Line v → ∀ g ∈ G, (∀ t, dist (v t) g ≤ ε) → ∀ t, v t = g
  separated : ∀ g ∈ G, ∀ g' ∈ G, dist g g' ≤ ε → g = g'
  exists_drop : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ τ v, Line v → (∃ s t, v s ≠ v t) →
    Tendsto (fun n => τ n - b (φ n)) atTop atTop →
    Tendsto (fun n => c (φ n) - τ n) atTop atTop → TranslatesTo (fun n => γ (φ n)) τ v →
      ∃ L, ∀ᶠ n in atTop, κ ≤ E (φ n) (τ n - L) - E (φ n) (τ n + L)

/-- A chain over a family of paths to which constants were added is a chain over the family: its
members are not constant. -/
theorem Chain.of_const_or {Line' : (ℝ → P) → Prop} {a : ℕ → ℝ} {g g' : P}
    (h : Chain Line' γ a g g') (hL : ∀ v, Line' v → Line v ∨ ∃ p, ∀ t, v t = p) :
    Chain Line γ a g g' := by
  induction h with
  | nil h => exact .nil h
  | @cons a τ g g₁ g' v hτ hv hne hbot htop hlim h _ ih =>
    refine .cons hτ ((hL v hv).resolve_right ?_) hne hbot htop hlim h ih
    rintro ⟨p, hp⟩
    refine hne.elim fun t ht => ht ?_
    rw [hp t]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun s => (hp s).symm) hbot

/-- A chain ends at the limit of the limits of the paths. -/
theorem Chain.end_eq_of_tendsto {a : ℕ → ℝ} {g g' y : P} {p : ℕ → P}
    (h : Chain Line γ a g g') (hp : ∀ n, Tendsto (γ n) atTop (𝓝 (p n)))
    (hy : Tendsto p atTop (𝓝 y)) : g' = y := by
  induction h with
  | @nil a g h =>
    refine eq_of_forall_dist_le fun δ hδ => ?_
    obtain ⟨L, hL⟩ := h δ hδ
    rw [dist_comm]
    refine le_of_tendsto (hy.dist tendsto_const_nhds) (hL.mono fun n hn => ?_)
    exact le_of_tendsto ((hp n).dist tendsto_const_nhds)
      ((eventually_ge_atTop (a n + L)).mono hn)
  | cons _ _ _ _ _ _ _ _ ih => exact ih

/-- **Breaking in a neck.**  If the paths seen from the two ends of their intervals converge to
half paths with limits `g` and `g'`, and the energies are at most `k` quanta, then a subsequence,
stopped at times `d n` far from both ends after which it stays near `g'`, breaks into a chain from
`g` to `g'`. -/
theorem NeckInput.exists_chain (hI : NeckInput Line G ε κ γ b c E)
    (hlen : Tendsto (fun n => c n - b n) atTop atTop) {g g' : P} (hg : g ∈ G) (hg' : g' ∈ G)
    {w w' : ℝ → P}
    (hconv : ∀ L δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) L,
      dist (γ n (b n + t)) (w t) ≤ δ) (hw : Tendsto w atTop (𝓝 g))
    (hconv' : ∀ L δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) L,
      dist (γ n (c n - t)) (w' t) ≤ δ) (hw' : Tendsto w' atTop (𝓝 g'))
    {k : ℕ} (hE : ∀ᶠ n in atTop, E n (b n) ≤ k * κ) :
    ∃ (ψ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono ψ ∧
      Tendsto (fun n => d n - b (ψ n)) atTop atTop ∧
      Tendsto (fun n => c (ψ n) - d n) atTop atTop ∧
      (∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t ∈ Icc (d n) (c (ψ n) - L),
        dist (γ (ψ n) t) g' ≤ δ) ∧
      Chain Line (fun n t => γ (ψ n) (min t (d n))) (fun n => b (ψ n)) g g' := by
  classical
  -- windows at the upper end that grow slowly
  let Q : ℕ → ℕ → Prop := fun j n => 4 * (j : ℝ) ≤ c n - b n ∧
    ∀ t ∈ Icc (0 : ℝ) (2 * j), dist (γ n (c n - t)) (w' t) ≤ 1 / (j + 1)
  have hQ : ∀ j, ∀ᶠ n in atTop, j = 0 ∨ Q j n := fun j =>
    ((hlen.eventually_ge_atTop (4 * (j : ℝ))).and
      (hconv' (2 * j) (1 / (j + 1)) (by positivity))).mono fun n hn => Or.inr hn
  set m : ℕ → ℕ := fun n => Nat.findGreatest (fun j => j = 0 ∨ Q j n) n with hm
  have hmQ : ∀ n, m n = 0 ∨ Q (m n) n := fun n =>
    Nat.findGreatest_spec (P := fun j => j = 0 ∨ Q j n) (Nat.zero_le n) (Or.inl rfl)
  have hmtop : Tendsto m atTop atTop := tendsto_atTop.2 fun j => by
    filter_upwards [hQ j, eventually_ge_atTop j] with n hn hjn
    exact Nat.le_findGreatest (P := fun j => j = 0 ∨ Q j n) hjn hn
  have hmev : ∀ᶠ n in atTop, Q (m n) n :=
    (hmtop.eventually_ge_atTop 1).mono fun n hn => (hmQ n).resolve_left (by omega)
  set d : ℕ → ℝ := fun n => max (b n) (c n - m n) with hd
  have hdI : ∀ n, d n ∈ Icc (b n) (c n) := fun n =>
    ⟨le_max_left _ _, max_le (hI.le n) (by linarith [(m n).cast_nonneg (α := ℝ)])⟩
  have hdeq : ∀ᶠ n in atTop, d n = c n - m n := hmev.mono fun n hn => max_eq_right (by
    linarith [hn.1, (m n).cast_nonneg (α := ℝ)])
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hmtop
  have hdc : Tendsto (fun n => c n - d n) atTop atTop :=
    hmR.congr' (hdeq.mono fun n hn => by dsimp only; rw [hn]; ring)
  have hdb : Tendsto (fun n => d n - b n) atTop atTop :=
    tendsto_atTop_mono' atTop ((hmev.and hdeq).mono fun n hn => by
      dsimp only; rw [hn.2]; linarith [hn.1.1, (m n).cast_nonneg (α := ℝ)]) hmR
  -- in these windows the paths are near the second limit
  have hnear : ∀ δ > (0 : ℝ), ∃ L, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (c n - 2 * m n) (c n - L), dist (γ n t) g' ≤ δ := by
    intro δ hδ
    obtain ⟨L, hL⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hw' (δ / 2) (half_pos hδ))
    refine ⟨max L 0, ?_⟩
    filter_upwards [hmev, ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hmtop).eventually
      (eventually_le_nhds (half_pos hδ))] with n hn hn' t ht
    have h := hn.2 (c n - t) ⟨by linarith [ht.2, le_max_right L 0], by linarith [ht.1]⟩
    rw [sub_sub_cancel] at h
    have h' := (hL (c n - t) (by linarith [ht.2, le_max_left L 0])).le
    simp only [Function.comp_apply] at hn'
    linarith [dist_triangle (γ n t) (w' (c n - t)) g']
  have hdlim : ∀ δ > (0 : ℝ), ∀ M : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc (d n - M) (d n),
      dist (γ n t) g' ≤ δ := by
    intro δ hδ M
    obtain ⟨L, hL⟩ := hnear δ hδ
    filter_upwards [hL, hdeq, hmR.eventually_ge_atTop (max L M)] with n hn hdn hmn t ht
    exact hn t ⟨by linarith [ht.1, le_max_right L M], by linarith [ht.2, le_max_left L M]⟩
  -- the stopped paths
  set γ' : ℕ → ℝ → P := fun n t => γ n (min t (d n)) with hγ'
  set E' : ℕ → ℝ → ℝ := fun n t => E n (min t (d n)) with hE'
  set Line' : (ℝ → P) → Prop := fun v => Line v ∨ ∃ p ∈ G, ∀ t, v t = p with hLine'
  have hmin : ∀ n t, b n ≤ t → min t (d n) ∈ Icc (b n) (c n) := fun n t ht =>
    ⟨le_min ht (hdI n).1, (min_le_right _ _).trans (hdI n).2⟩
  have hstop : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ τ : ℕ → ℝ,
      Tendsto (fun n => τ n - b (φ n)) atTop atTop →
      Tendsto (fun n => d (φ n) - τ n) atTop atTop ∨ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        TranslatesTo (fun n => γ' (φ (ψ n))) (fun n => τ (ψ n)) fun _ => g' := by
    intro φ hφ τ hτ
    refine or_iff_not_imp_left.2 fun hnot => ?_
    obtain ⟨M, hM⟩ : ∃ M, ∃ᶠ n in atTop, d (φ n) - τ n ≤ M := by
      by_contra hall
      push Not at hall
      exact hnot (tendsto_atTop.2 fun M => (hall M).mono fun n hn => hn.le)
    obtain ⟨ψ, hψ, hψM⟩ := extraction_of_frequently_atTop hM
    refine ⟨ψ, hψ, fun L δ hδ => ?_⟩
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (hdlim δ hδ (|L| + |M|))]
      with n hn t ht
    refine hn _ ⟨le_min ?_ ?_, min_le_right _ _⟩ <;> simp only [Function.comp_apply]
    · linarith [hψM n, ht.1, le_abs_self L, le_abs_self M]
    · linarith [abs_nonneg L, abs_nonneg M]
  have hcd : ∀ φ : ℕ → ℕ, ∀ τ : ℕ → ℝ, Tendsto (fun n => d (φ n) - τ n) atTop atTop →
      Tendsto (fun n => c (φ n) - τ n) atTop atTop := fun φ τ h =>
    tendsto_atTop_mono (fun n => by linarith [(hdI (φ n)).2]) h
  have hI' : Input Line' G ε κ γ' b E' := by
    refine
      { pos_radius := hI.pos_radius
        pos_quantum := hI.pos_quantum
        continuousOn := fun n => (hI.continuousOn n).comp (by fun_prop) fun t ht => hmin n t ht
        nonneg := fun n t ht => hI.nonneg n _ (hmin n t ht)
        antitone := fun n s hs t ht hst => hI.antitone n (hmin n s hs) (hmin n t ht)
          (min_le_min hst le_rfl)
        exists_translatesTo := fun φ hφ τ hτ => ?_
        exists_tendsto_atBot := fun v hv => ?_
        exists_tendsto_atTop := fun v hv => ?_
        eq_of_forall_dist_le := fun v hv p hp hd' => ?_
        separated := hI.separated
        exists_drop := fun φ hφ τ v hv hne hτ hlim => ?_ }
    · rcases hstop φ hφ τ hτ with h | ⟨ψ, hψ, h⟩
      · obtain ⟨ψ, hψ, v, hv, hlim⟩ := hI.exists_translatesTo φ hφ τ hτ (hcd φ τ h)
        refine ⟨ψ, hψ, v, Or.inl hv, fun L δ hδ => ?_⟩
        filter_upwards [hlim L δ hδ, (h.comp hψ.tendsto_atTop).eventually_ge_atTop L]
          with n hn hn' t ht
        simp only [Function.comp_apply] at hn'
        simp only [hγ', min_eq_left (by linarith [ht.2] : τ (ψ n) + t ≤ d (φ (ψ n)))]
        exact hn t ht
      · exact ⟨ψ, hψ, _, Or.inr ⟨g', hg', fun _ => rfl⟩, h⟩
    · rcases hv with hv | ⟨p, hp, hvp⟩
      · exact hI.exists_tendsto_atBot v hv
      · exact ⟨p, hp, tendsto_const_nhds.congr fun t => (hvp t).symm⟩
    · rcases hv with hv | ⟨p, hp, hvp⟩
      · exact hI.exists_tendsto_atTop v hv
      · exact ⟨p, hp, tendsto_const_nhds.congr fun t => (hvp t).symm⟩
    · rcases hv with hv | ⟨q, hq, hvq⟩
      · exact hI.eq_of_forall_dist_le v hv p hp hd'
      · exact fun t => (hvq t).trans (hI.separated q hq p hp (hvq t ▸ hd' t))
    · rcases hv with hv | ⟨p, hp, hvp⟩
      swap
      · obtain ⟨s, t, hst⟩ := hne
        exact absurd ((hvp s).trans (hvp t).symm) hst
      rcases hstop φ hφ τ hτ with h | ⟨ψ, hψ, h⟩
      swap
      · obtain ⟨s, t, hst⟩ := hne
        exact absurd ((tendsto_nhds_unique ((hlim.comp hψ).tendsto s) (h.tendsto s)).trans
          (tendsto_nhds_unique ((hlim.comp hψ).tendsto t) (h.tendsto t)).symm) hst
      have hlim' : TranslatesTo (fun n => γ (φ n)) τ v := fun L δ hδ => by
        filter_upwards [hlim L δ hδ, h.eventually_ge_atTop L] with n hn hn' t ht
        have := hn t ht
        simp only [hγ', min_eq_left (by linarith [ht.2] : τ n + t ≤ d (φ n))] at this
        exact this
      obtain ⟨L, hL⟩ := hI.exists_drop φ hφ τ v hv hne hτ (hcd φ τ h) hlim'
      refine ⟨L, ?_⟩
      filter_upwards [hL, h.eventually_ge_atTop |L|] with n hn hn'
      simp only [hE', min_eq_left (by linarith [neg_abs_le L] : τ n - L ≤ d (φ n)),
        min_eq_left (by linarith [le_abs_self L] : τ n + L ≤ d (φ n))]
      exact hn
  obtain ⟨ψ, hψ, g₁, -, hch⟩ := hI'.exists_chain k id strictMono_id b g w hg
    (Eventually.of_forall fun n => le_rfl)
    (fun L δ hδ => by
      filter_upwards [hconv L δ hδ, hdb.eventually_ge_atTop L] with n hn hn' t ht
      simp only [hγ', id_eq, min_eq_left (by linarith [ht.2] : b n + t ≤ d n)]
      exact hn t ht)
    hw (hE.mono fun n hn => by simpa [hE', min_eq_left (hdI n).1] using hn)
  have hlast : Tendsto (fun n => γ (ψ n) (d (ψ n))) atTop (𝓝 g') := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [hψ.tendsto_atTop.eventually (hdlim (δ / 2) (half_pos hδ) 0)] with n hn
    exact lt_of_le_of_lt (hn _ ⟨by simp, le_rfl⟩) (half_lt_self hδ)
  obtain rfl := hch.end_eq_of_tendsto (fun n => tendsto_nhds_of_eventually_eq
    ((eventually_ge_atTop (d (ψ n))).mono fun t ht => by
      simp [hγ', min_eq_right ht])) hlast
  refine ⟨ψ, fun n => d (ψ n), hψ, hdb.comp hψ.tendsto_atTop, hdc.comp hψ.tendsto_atTop,
    fun δ hδ => ?_, hch.of_const_or fun v hv => hv.imp_right fun ⟨p, _, hp⟩ => ⟨p, hp⟩⟩
  obtain ⟨L, hL⟩ := hnear δ hδ
  refine ⟨L, ?_⟩
  filter_upwards [hψ.tendsto_atTop.eventually hL, hψ.tendsto_atTop.eventually hdeq]
    with n hn hdn t ht
  exact hn t ⟨by linarith [ht.1, (m (ψ n)).cast_nonneg (α := ℝ)], ht.2⟩

end CornerBreaking

end FloerAnalysis
