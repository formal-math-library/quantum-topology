/-
Near normalised trajectories of index two are uniformly near, with velocities of bounded integral.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryEnds
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryIsolation
import Canon.InstantonFloer.Closed.Proofs.Trajectory.IndexTwoDecay

/-!
# Normalised trajectories of index two near one of them

Along a subsequence trajectories of index two which have lost a fixed small amount at the time
zero decay from one or two centres, so their velocities have rates with one bound on the
integral.  If they converge on bounded times to a trajectory of index two then nothing is left
for a second moving piece, as a moving piece has value at least one, so they converge uniformly on
all times.

## Main results

* `FarTopology.InstantonClosed.exists_rate_trajectoryModuli`: the rates of all the trajectories.
* `FarTopology.InstantonClosed.eventually_norm_sub_le_trajectoryModuli`: uniform nearness.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} (d : OrientationData P π) (hπ : IsAdmissible P π)
  {f : Form M → ℝ} (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    InstantonFloer.Closed.IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hindexTwo : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
    IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
      (IsIndexTwoTrajectory P π p q w ↔
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 2))
  {η : ℝ} (hη : 0 < η)
  (hquantum : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
    0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
      2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k)
  {a c : IrreducibleCriticalClass P π}

include hπ hinv hone hindexTwo hη hquantum

/-- **Sequences of normalised trajectories of index two decay about one or two centres.** -/
theorem exists_subseq_decay_trajectoryModuli {A : ℕ → ℝ → Form M} {g : ℕ → M → ℍ[ℝ]}
    (hg : ∀ n, g n ∈ gaugeGroup M)
    (hA : ∀ n, IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e (g n) (d.rep c)) (A n))
    (hlost : ∀ n, perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (A n 0) = η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|)) := by
  refine exists_subseq_decay_of_index_two d a c hπ hinv hone hη hquantum hg (fun n => (hA n).1)
    (fun n => ?_) hlost
  have hc := rep_mem_criticalSet d c
  have h := (hindexTwo _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _
    (gaugeTransform_mem_criticalSet P π (hg n) hc)
    (isIrreducible_gaugeTransform (isIrreducible_rep d c) (hg n)) _ (hA n).1).1 (hA n)
  rw [hinv _ (hg n) _ hc.1] at h
  exact h.le

/-- **The rates.**  The velocities of all normalised trajectories of index two have continuous
rates with one bound on their primitives. -/
theorem exists_rate_trajectoryModuli :
    ∃ K, ∀ y : trajectoryModuli d η a c, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K) ∧
      ∀ t i z, ‖vectorField P π (pathForm y.1 t) i z‖ ≤ ν t := by
  by_contra hne
  push Not at hne
  choose y hbad using fun k : ℕ => hne k
  choose A g hg hA hlost hy using fun k => (y k).2
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ :=
    exists_subseq_decay_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum hg hA hlost
  obtain ⟨ν, N, K, hν, hν0, hN, hNK, hle⟩ := exists_primitive_bound hδ (abs_nonneg (C 0 []))
  obtain ⟨k, hk⟩ := exists_nat_ge (K + K)
  have hK : K + K ≤ (φ k : ℝ) := hk.trans (Nat.cast_le.2 hφ.le_apply)
  have hvel : ∀ t i z, ‖vectorField P π (pathForm (y (φ k)).1 t) i z‖ =
      ‖e.iteratedDeriv [] (formVelocity^[0 + 1] (A (φ k)) t i) z‖ := fun t i z => by
    rw [show pathForm (y (φ k)).1 t = A (φ k) t from funext fun i => funext fun x => hy _ t x i]
    simp [OrientedFrame.iteratedDeriv, formVelocity_of_isFlowLine (hA (φ k)).1]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ t i z, ‖vectorField P π (pathForm (y (φ k)).1 t) i z‖ ≤
      |C 0 []| * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - s|)) := by
    rcases hC with hC | ⟨S, -, -, hC⟩
    · refine ⟨0, fun t i z => ((hvel t i z).trans_le (hC k 0 [] t i z)).trans ?_⟩
      rw [sub_zero]
      exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_right (Real.exp_pos _).le)
        (Real.exp_pos _).le (abs_nonneg _)
    · exact ⟨S k, fun t i z => ((hvel t i z).trans_le (hC k 0 [] t i z)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))⟩
  obtain ⟨t, i, z, h⟩ := hbad (φ k) (fun t => ν t + ν (t - s)) (fun t => N t + N (t - s))
    (hν.add (hν.comp (continuous_id.sub continuous_const))) (fun t => add_nonneg (hν0 _) (hν0 _))
    (fun t => (hN t).add ((hN (t - s)).comp_sub_const t s))
    (fun t => ⟨add_nonneg (hNK t).1 (hNK _).1, (add_le_add (hNK t).2 (hNK _).2).trans hK⟩)
  refine h.not_ge ((hs t i z).trans ?_)
  rw [mul_add]
  exact add_le_add (hle t) (hle (t - s))

/-- **Uniform nearness.**  Near a normalised trajectory of index two on bounded times the others
are near it on all times. -/
theorem eventually_norm_sub_le_trajectoryModuli (x : trajectoryModuli d η a c) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, ∀ t z i, ‖y.1 (t, z) i - x.1 (t, z) i‖ ≤ ε := by
  by_contra hne
  rw [not_eventually] at hne
  choose u hu hbad using fun n : ℕ => ((tendsto_pathSpace_iff.1
    (continuous_subtype_val.tendsto x) (n : ℝ) (1 / (n + 1)) (by positivity)).and_frequently
      hne).exists
  choose A g hg hA hlost huA using fun n => (u n).2
  obtain ⟨B, k₀, hk₀, hB, -, hxB⟩ := x.2
  have hpt : ∀ t z i, Tendsto (fun n => A n t i z) atTop (𝓝 (B t i z)) := fun t z i => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun n => norm_nonneg _)
      ?_ tendsto_one_div_add_atTop_nhds_zero_nat)
    filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with n hn
    have ht : |t| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    rw [← huA, ← hxB]
    exact (norm_le_pi_norm ((u n).1 (t, z) - x.1 (t, z)) i).trans (hu n t (abs_le.1 ht) z)
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ :=
    exists_subseq_decay_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum hg hA hlost
  obtain ⟨H, hf, hc'⟩ := exists_constantData P π
  have ha := rep_mem_criticalSet d a
  have hc := rep_mem_criticalSet d c
  have hline : ∀ n, H.IsFlowLine (d.rep a) (gaugeTransform e (g (φ n)) (d.rep c)) (A (φ n)) :=
    fun n => (isFlowLine_constantData_iff hf hc' _ _ _).2 (hA _).1
  -- nearness along a subsequence contradicts the choice
  suffices ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᶠ n in atTop, ∀ t z i, ‖A (φ (ψ n)) t i z - B t i z‖ ≤ ε by
    obtain ⟨ψ, -, h⟩ := this
    obtain ⟨n, hn⟩ := h.exists
    exact hbad (φ (ψ n)) fun t z i => by rw [huA, hxB]; exact hn t z i
  rcases hC with hC | ⟨S, hS, hS', hC⟩
  · obtain ⟨ψ, L, γ, hψ, -, -, -, huni⟩ := exists_subseq_isFlowLine_of_decay H ha.1 hline hδ hC
    have huni0 : ∀ i, TendstoUniformly (fun n (p : ℝ × M) => A (φ (ψ n)) p.1 i p.2)
        (fun p => L p.1 i p.2) atTop := fun i => by
      simpa [OrientedFrame.iteratedDeriv] using huni 0 [] i
    refine ⟨ψ, hψ, (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (huni0 i) ε hε).mono
      fun n hn t z i => ?_⟩
    rw [tendsto_nhds_unique ((hpt t z i).comp (hφ.comp hψ).tendsto_atTop)
      ((huni0 i).tendsto_at (t, z)), ← dist_eq_norm, dist_comm]
    exact (hn i (t, z)).le
  obtain ⟨ψ, L, L', ζ, γ, hψ, hζ, hγ, hL, hL', hend, hclose⟩ :=
    exists_subseq_rightBroken_of_decay H ha.1
      (fun n => isConnection_gaugeTransform e (hg (φ n)) hc.1) hline hS hS' hδ hC
  rw [isFlowLine_constantData_iff hf hc'] at hL
  have hS2 := hS'.comp hψ.tendsto_atTop
  have hLB : L = B := funext fun t => funext fun i => funext fun z => by
    refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
      ((hpt t z i).comp (hφ.comp hψ).tendsto_atTop)
    refine Metric.tendsto_nhds.2 fun r hr => ?_
    filter_upwards [hclose 0 [] (r / 2) (half_pos hr),
      hS2.eventually (eventually_ge_atTop (2 * (t + 1)))] with n hn hS
    have h := hn t i z
    simp only [Function.iterate_zero, id_eq, OrientedFrame.iteratedDeriv, List.foldr_nil] at h
    rw [preglue_of_le _ _ _ _ (by simp only [Function.comp_apply] at hS; linarith),
      sub_add_cancel] at h
    rw [Real.dist_0_eq_abs, abs_norm]
    exact lt_of_le_of_lt h (half_lt_self hr)
  subst hLB
  obtain ⟨k, hk, rfl⟩ :=
    exists_gauge_eq_of_tendstoUniformly hc.1 (fun n => hg (φ (ψ n))) hγ hend
  obtain ⟨-, rfl⟩ := ends_eq_of_isFlowLine hL hB.1
  by_cases hmove : ∃ t, L' t ≠ gaugeTransform e k (d.rep c)
  · exfalso
    have hγc := gaugeTransform_mem_criticalSet P π hk hc
    have h₁ := hone _ hζ _ hγc L' hL' (perturbedChernSimons_lt_of_ne_right hL' hζ.1 hγc.1 hmove)
    have h₂ := (hindexTwo _ ha (isIrreducible_rep d a) _ hζ
      (isIrreducible_gaugeTransform (isIrreducible_rep d c) hk₀) _ hB.1).1 hB
    have h₃ := value_eq_two_of_tendsto_end d hinv hindexTwo (fun n => hg (φ (ψ n)))
      (fun n => hA (φ (ψ n))) hk hend
    linarith
  push Not at hmove
  obtain rfl : L' = fun _ => gaugeTransform e k (d.rep c) := funext hmove
  have hk₀k : gaugeTransform e k (d.rep c) = gaugeTransform e k₀ (d.rep c) :=
    eq_of_isExpSmall_const (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hγ hζ.1 hL'.2.2.2.1
  rw [hk₀k] at hclose hγ
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hclose 0 [] (ε / 2) (half_pos hε), eventually_jet_preglue_const_right hγ
    hL.2.1 hL.2.2.2.2 hS2 0 [] (half_pos hε)] with n h₁ h₂ t z i
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h₁ t i z) (h₂ t i z))
  simpa [OrientedFrame.iteratedDeriv] using h

end FarTopology.InstantonClosed

end
