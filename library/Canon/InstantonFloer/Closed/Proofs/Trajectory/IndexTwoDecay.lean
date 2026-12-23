/-
Trajectories of index two decay about one or two centres.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Trajectory.Continuations
import Canon.InstantonFloer.Closed.Proofs.Trajectory.JetBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BubbleLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.IndexOneRadius
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.TwoCentreDecay

/-!
# Trajectories of index two decay about one or two centres

Let moving trajectories have index at least one and let trajectories of index at most two between
two classes be translated so that at the time zero they have lost an amount below the least
positive drop.  Then before large negative times they are slow, the limit at the time zero moves,
and at most one sequence of times escapes, to plus infinity.  So along a subsequence all
derivatives of the velocities decay exponentially away from zero and that sequence.

## Main results

* `FarTopology.InstantonClosed.exists_radius_velocity_le_before`: nothing moves long before the
  centres.
* `FarTopology.InstantonClosed.exists_subseq_decay_of_index_two`: decay about the centres.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] {e : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}

/-- **Nothing moves long before the centres.**  Where trajectories of bounded velocity have by the
time zero lost an amount below the least positive drop, their velocity is uniformly small before
large negative times. -/
theorem exists_radius_velocity_le_before {α β : ℕ → Form M} {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsFlowLine P π (α n) (β n) (A n))
    (hlim : HasBubbleLimits P π A (fun n => (hA n).1) fun _ => univ) {V : ℝ} (hV : 0 ≤ V)
    (hAV : ∀ n t i x, ‖vectorField P π (A n t) i x‖ ≤ V) (hα : ∀ n, IsConnection (α n))
    (hβ : ∀ n, IsConnection (β n)) {η : ℝ} (hη : 0 < η)
    (hquantum : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
      0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
        2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k)
    (hcentre : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (A n 0) = η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ᶠ n in atTop, ∀ t ≤ -T, ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ε := by
  by_contra hne
  push Not at hne
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently fun k : ℕ => hne k
  choose τ hτ i x hbad using hbad
  obtain ⟨ψ, p, q, w, h, S, ℓ, hψ, hp, hq, hl⟩ :=
    hlim φ τ hφ fun _ => .of_forall fun _ => subset_univ _
  obtain rfl := eq_empty_of_velocity_le (A := fun k => A (φ (ψ k))) (fun k => hA _) hV
    (fun k => hAV _) (τ := fun k => τ (ψ k)) h hl
  have hlt : perturbedChernSimons P π q < perturbedChernSimons P π p := by
    refine lt_of_le_of_ne (perturbedChernSimons_le_of_isFlowLine h hp.1 hq.1) fun heq => ?_
    obtain ⟨k, hk⟩ := (hl.velocity {0} isCompact_singleton (by simp) ε hε).exists
    have h0 := hk 0 rfl (i (ψ k)) (x (ψ k))
    rw [eq_left_of_perturbedChernSimons_eq h hp.1 hq.1 heq.symm 0, hp.2] at h0
    simp only [add_zero, Pi.zero_apply, norm_zero, sub_zero, abs_norm] at h0
    exact absurd h0 (not_le.2 (hbad (ψ k)))
  have hle : perturbedChernSimons P π p - perturbedChernSimons P π q ≤ η := by
    refine le_of_tendsto (x := atTop)
      (((tendsto_perturbedChernSimons_atBot h hp.1).comp tendsto_neg_atTop_atBot).sub
        (tendsto_perturbedChernSimons_atTop h hq.1)) ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    have ht := hl.drop (-R) R (by linarith) (by simp) (by simp)
    simp only [Finset.filter_empty, Finset.sum_empty, add_zero] at ht
    refine le_of_tendsto ht ((hψ.tendsto_atTop.eventually
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop R)).mono fun k hk => ?_)
    have h1 := (perturbedChernSimons_mem_Icc (hA (φ (ψ k))) (hα _) (hβ _) (τ (ψ k) + -R)).2
    have h2 := antitone_perturbedChernSimons (hA (φ (ψ k)))
      (show τ (ψ k) + R ≤ 0 by linarith [hτ (ψ k)])
    linarith [hcentre (φ (ψ k))]
  have := hquantum p hp q hq 0 (by push_cast; linarith)
  push_cast at this
  linarith

variable [ConnectedSpace M] (d : OrientationData P π) (a c : IrreducibleCriticalClass P π)

/-- **Trajectories of index at most two decay about one or two centres**, along a subsequence:
about the time at which they have lost an amount below the least positive drop and perhaps about a
sequence of times going to plus infinity. -/
theorem exists_subseq_decay_of_index_two (hπ : IsAdmissible P π) {f : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    {η : ℝ} (hη : 0 < η) (hquantum : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
      0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
        2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k)
    {A : ℕ → ℝ → Form M} {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M)
    (hA : ∀ n, IsFlowLine P π (d.rep a) (gaugeTransform e (g n) (d.rep c)) (A n))
    (hindex : ∀ n, f (d.rep a) - f (d.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P π (gaugeTransform e (g n) (d.rep c))) ≤ 2)
    (hlost : ∀ n, perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (A n 0) = η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|)) := by
  have := finite_criticalClass P π hπ
  have hgap := exists_gap_of_isGeneric P π hπ.2
  have ha := rep_mem_criticalSet d a
  have hc := rep_mem_criticalSet d c
  have hb := fun n => gaugeTransform_mem_criticalSet P π (hg n) hc
  have hbub := hasBubbleLimits_of_isFlowLine (P := P) (π := π) (hasJetBounds P π)
    (hasContinuations P π) hgap
  obtain ⟨V, hV, hVb⟩ := exists_bound_vectorField hinv
    (fun p hp q hq w hw hlt => zero_le_one.trans (hone p hp q hq w hw hlt))
    (show (2 : ℝ) < 8 by norm_num) hbub
  have hAV : ∀ n t i x, ‖vectorField P π (A n t) i x‖ ≤ V := fun n =>
    hVb _ ha _ (hb n) _ (hA n) (by rw [hinv _ (hg n) _ hc.1]; exact hindex n)
  have hlim := hbub ((2 - f (d.rep a) + f (d.rep c)) / 8) (fun _ => d.rep a)
    (fun n => gaugeTransform e (g n) (d.rep c)) A hA (fun _ => ha) hb
    fun n => by linarith [hindex n]
  have hflow : ∀ n t, formVelocity (A n) t = vectorField P π (A n t) := fun n t =>
    formVelocity_of_isFlowLine (hA n) t
  have hend : ∀ n, IsEndedSolution P π P π 0 (d.rep a) (gaugeTransform e (g n) (d.rep c)) (A n) :=
    fun n => ⟨(hA n).1, (hA n).2.1, fun t _ => hflow n t, fun t _ => hflow n t, (hA n).2.2.2.1,
      (hA n).2.2.2.2⟩
  -- at most one sequence of times escapes, as the middle uses one of the two units
  obtain ⟨φ, s, hφ, hs, hslow⟩ := exists_subseq_slow_outside (f := f) (f' := fun X => f X + 1)
    hinv (fun u hu X hX => by rw [hinv u hu X hX]) hone
    (fun p hp q hq w hw hlt => by linarith [hone p hp q hq w hw hlt]) (N := 1) hend
    (hlim.comp strictMono_id fun _ => subset_univ _)
    (hlim.comp strictMono_id fun _ => subset_univ _) (fun _ => ha.1) (fun n => (hb n).1) ha hc
    (fun _ => rfl) (fun n => GaugeSpace.point_gaugeTransform hc.1 (hg n))
    (fun n => by linarith [hindex n]) one_lt_two fun χ hχ => by
      obtain ⟨ψ, p, q, w, h, hψ, hp, hq, hlt, hl⟩ := exists_movingLimit_of_centre hA hlim hV hAV
        (fun _ => ha) ha (fun _ => rfl) hη hquantum hlost hχ
      exact ⟨ψ, p, q, w, ⟨h.1, h.2.1, fun t _ => formVelocity_of_isFlowLine h t,
        fun t _ => formVelocity_of_isFlowLine h t, h.2.2.2.1, h.2.2.2.2⟩, 0, 0, hψ, le_rfl, hp,
        hq, by linarith [hone p hp q hq w h hlt], hl⟩
  -- it does not go to minus infinity
  obtain ⟨χ, S, hχ, hS0, hS, hslow⟩ : ∃ (χ : ℕ → ℕ) (S : ℕ → ℝ), StrictMono χ ∧ (∀ n, 0 ≤ S n) ∧
      ((∀ n, S n = 0) ∨ Tendsto S atTop atTop) ∧
      ∀ ε > 0, ∃ T : ℝ, ∀ᶠ n in atTop, ∀ t, T ≤ |t| → T ≤ |t - S n| →
        ∀ i x, ‖vectorField P π (A (χ n) t) i x‖ ≤ ε := by
    have hleft : ∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ t ≤ -T,
        ∀ i x, ‖vectorField P π (A (φ n) t) i x‖ ≤ ε := fun ε hε =>
      (exists_radius_velocity_le_before hA hlim hV hAV (fun _ => ha.1) (fun n => (hb n).1) hη
        hquantum hlost hε).imp fun T hT => hφ.tendsto_atTop.eventually hT
    obtain ⟨η', hη', hcase⟩ : ∃ η' : ℕ → ℕ, StrictMono η' ∧
        ((∀ n, s (η' n) ≤ 0) ∨ (∀ n, 0 ≤ s (η' n)) ∧ Tendsto (fun n => s (η' n)) atTop atTop) := by
      rcases hs with hs | hs | hs
      · exact ⟨id, strictMono_id, Or.inl fun n => (hs n).le⟩
      · obtain ⟨η', hη', h⟩ := extraction_of_frequently_atTop
          (hs.eventually (eventually_le_atBot 0)).frequently
        exact ⟨η', hη', Or.inl h⟩
      · obtain ⟨η', hη', h⟩ := extraction_of_frequently_atTop
          (hs.eventually (eventually_ge_atTop 0)).frequently
        exact ⟨η', hη', Or.inr ⟨h, hs.comp hη'.tendsto_atTop⟩⟩
    refine ⟨φ ∘ η', fun n => max (s (η' n)) 0, hφ.comp hη', fun n => le_max_right _ _, ?_,
      fun ε hε => ?_⟩
    · rcases hcase with h | h
      · exact Or.inl fun n => max_eq_right (h n)
      · exact Or.inr (tendsto_atTop_mono (fun n => le_max_left _ _) h.2)
    obtain ⟨T₁, hT₁⟩ := hleft ε hε
    obtain ⟨T₂, hT₂⟩ := hslow ε hε
    refine ⟨max (max T₁ T₂) 0, (hη'.tendsto_atTop.eventually (hT₁.and hT₂)).mono
      fun n hn t ht hts => ?_⟩
    simp only [max_le_iff] at ht hts
    rcases le_total t 0 with h0 | h0
    · rw [abs_of_nonpos h0] at ht
      exact hn.1 t (by linarith [ht.1.1])
    · rw [abs_of_nonneg h0] at ht
      refine hn.2.2 t ht.1.2 ?_
      rcases le_total (s (η' n)) 0 with h1 | h1
      · rw [abs_of_nonneg (by linarith)]
        linarith [ht.1.2]
      · simpa only [max_eq_left h1] using hts.1.2
  -- decay from the two centres
  obtain ⟨B, hB⟩ := hasJetBounds P π V 3 1 one_pos
  have hjets : ∀ n t, ∃ h ∈ gaugeGroup M, ∀ r ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun r => gaugeTransform e h (A n r)) r i) x‖ ≤ B k u := fun n t => by
    obtain ⟨h, hh, hhB⟩ := hB (A n) (hA n).2.1 (hA n).1 (t - 1) (t + 2) (by linarith)
      (fun r _ => hflow n r) (fun r _ i x => by rw [hflow n r]; exact hAV n r i x)
    exact ⟨h, hh, fun r hr => hhB r ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  have hfix : ∀ n, fixedComponents e (fun _ => e) (A n) = A n := fun n => funext fun r => by
    rw [fixedComponents, symmMatrix, transition_self_eq_one]
    exact matForm_one _
  obtain ⟨δ, hδ, ε, hε, hK⟩ := exists_velocity_le_of_slow_outside (P := P) (π := π) hgap hgap
    (F := fun _ => e) (isSmoothFramePath_of_smooth fun a b =>
      (contMDiff_transition e e a b).comp contMDiff_snd) (R₀ := 0) (fun _ _ => rfl)
    (fun _ _ => rfl) B
  obtain ⟨T, hT⟩ := hslow ε hε
  obtain ⟨K, hK⟩ := hK (max T 0)
  obtain ⟨C, G, hC⟩ := exists_jets_decay_of_velocity_le (e := e) ha.1 B hδ K
  obtain ⟨N, hN⟩ := eventually_atTop.1 hT
  have hdecay : ∀ n, N ≤ n → ∀ j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (χ n)) t i) x‖ ≤
        C j w * (Real.exp (-(δ / 12) * |t|) + Real.exp (-(δ / 12) * |t - S n|)) := by
    intro n hn j w t i x
    have hv : ∀ t i x, ‖formVelocity (A (χ n)) t i x‖ ≤
        K * (Real.exp (-δ * |t - S n|) + Real.exp (-δ * |t|)) := fun t i x => by
      have h := hK (A (χ n)) _ _ (hend _) (fun r => by simpa only [hfix] using hjets (χ n) r) (S n)
        (fun r hr hr' => hN n hn r
          ((le_max_left T 0).trans ((le_neg.1 hr).trans (neg_le_abs r)))
          ((le_max_left T 0).trans hr'))
        (fun r hr hr' => hN n hn r
          ((le_max_left T 0).trans (hr.trans (le_abs_self r))) ((le_max_left T 0).trans hr'))
        t i x
      rwa [hfix] at h
    have h := (hC (A (χ n)) (hA _).2.1 (hA _).1
      (fun w i x => tendsto_iteratedDeriv_of_isExpSmall (fun t i => ((hA _).1 t i).1) ha.1
        (S := Iic 0) (s := id) (Iic_mem_atBot 0) tendsto_abs_atBot_atTop (hA _).2.2.2.1 w i x)
      (hjets _) 0 (S n) (hS0 n)
      (fun t i x => (hv t i x).trans_eq (by rw [sub_zero, add_comm])) t i x).1 j w
    simpa only [sub_zero] using h
  rcases hS with hS | hS
  · refine ⟨fun n => χ (N + n), hχ.comp fun _ _ h => Nat.add_lt_add_left h N, δ / 12,
      by positivity, fun j w => C j w * 2, Or.inl fun n j w t i x =>
        (hdecay _ (Nat.le_add_right N n) j w t i x).trans_eq ?_⟩
    rw [hS, sub_zero]
    ring
  · exact ⟨fun n => χ (N + n), hχ.comp fun _ _ h => Nat.add_lt_add_left h N, δ / 12,
      by positivity, C, Or.inr ⟨fun n => S (N + n), fun n => hS0 _,
        hS.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id),
        fun n => hdecay _ (Nat.le_add_right N n)⟩⟩

end FarTopology.InstantonClosed

end
