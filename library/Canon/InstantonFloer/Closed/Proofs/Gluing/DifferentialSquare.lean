/-
The differential squares to zero: the assembly.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.DistinctClasses
import Canon.InstantonFloer.Closed.Proofs.Gluing.FiniteIndexOne
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryEnds
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectorySwitch
import Canon.InstantonFloer.Closed.Proofs.Trajectory.IndexTwoDecay

/-!
# The differential squares to zero

For admissible data the positive drops of trajectories between critical points have a positive
minimum, and the trajectories of index two are normalised by having lost half of it at the time
zero.  With readings of their moduli spaces and half-lines at the broken pairs these spaces are
one-manifolds whose ends are the pairs, so the differential squares to zero.

## Main results

* `FarTopology.InstantonClosed.differential_comp_differential_of_isAdmissible`: the law.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {f : Form M → ℝ}

/-- **The differential squares to zero** for admissible data, given what a potential of the
spectral flow bounds and readings of the moduli spaces of index two with half-lines at the broken
pairs. -/
theorem differential_comp_differential_of_isAdmissible (hπ : IsAdmissible P π)
    (hS : HasSwitchTheory P π) (d : OrientationData P π)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      InstantonFloer.Closed.IsFlowLine P π p q w →
        perturbedChernSimons P π q < perturbedChernSimons P π p →
          1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hred : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
      ¬ IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
        2 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hindexOne : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
      IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
        (HasIndexOne P π w ↔
          f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 1))
    (hindexTwo : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
      IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
        (IsIndexTwoTrajectory P π p q w ↔
          f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 2))
    (hhalf : ∀ η : ℝ, 0 < η → (∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π,
        perturbedChernSimons P π q < perturbedChernSimons P π p →
          η < perturbedChernSimons P π p - perturbedChernSimons P π q) →
      (∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
        0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
          2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k) →
      ∀ a c, ∃ (G : trajectoryModuli d η a c → ℝ → trajectoryModuli d η a c)
      (g : trajectoryModuli d η a c → trajectoryModuli d η a c → ℝ),
      (∀ x, ContinuousOn (G x) (Icc (-1) 1)) ∧ (∀ x, InjOn (G x) (Icc (-1) 1)) ∧
      (∀ x, G x 0 = x) ∧ (∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      (∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, (0 < g x (G x u) ↔ 0 < u) ∧ (g x (G x u) < 0 ↔ u < 0)) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g (G x r) (G x (r + h))) ∧
      ∀ (p : brokenPairs d a c) σ τ, IsOrbitSign d a p.1.1 p.1.2.1 σ →
        IsOrbitSign d p.1.1 c p.1.2.2 τ →
        ∃ (E : ℝ → trajectoryModuli d η a c) (T₀ : ℝ) (A B : ℝ → Form M) (h k' : M → ℍ[ℝ]),
          (A, h) ∈ indexOneTrajectories d a p.1.1 ∧ translationOrbit A = p.1.2.1 ∧
          (B, k') ∈ indexOneTrajectories d p.1.1 c ∧ translationOrbit B = p.1.2.2 ∧
          ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
          (∀ hA : ∀ t, IsConnection (A t), ∀ t, Tendsto (fun T => GaugeSpace.point (e := e)
              (pathForm (E T).1 t) (isConnection_pathForm_of_mem_trajectoryModuli d _ (E T).2 t))
            atTop (𝓝 (GaugeSpace.point (A t) (hA t)))) ∧
          (∀ hB : ∀ t, IsConnection (B t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
              (GaugeSpace.point (e := e) (pathForm (E T).1 (-1 * (t + -(2 * T))))
                (isConnection_pathForm_of_mem_trajectoryModuli d _ (E T).2 _))
              (GaugeSpace.point (B (-t)) (hB (-t))) ≤ ε) ∧
          (∀ (u : ℕ → trajectoryModuli d η a c) (B' : ℕ → ℝ → Form M) (S : ℕ → ℝ)
            (L L₀ : ℝ → Form M) (k k₀ : M → ℍ[ℝ]), (L, k) ∈ indexOneTrajectories d a p.1.1 →
            translationOrbit L = p.1.2.1 → (L₀, k₀) ∈ indexOneTrajectories d p.1.1 c →
            translationOrbit L₀ = p.1.2.2 →
            perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (L 0) = η →
            Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = B' n t i x) →
            (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
              ‖e.iteratedDeriv w (formVelocity^[j] (B' n) t i) x -
                e.iteratedDeriv w (formVelocity^[j] (fun s =>
                  preglue (gaugeTransform e k (d.rep p.1.1)) L (fun t => gaugeTransform e k (L₀ t))
                    (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
            ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
          ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
            σ * τ = 1 ∧ 0 < g (E T) (E T') ∨ σ * τ = -1 ∧ g (E T) (E T') < 0) :
    differential d ∘ₗ differential d = 0 := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_criticalClass P π hπ
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.2.1 _ hA
  have hindex : ∀ a b, ∀ p ∈ indexOneTrajectories d a b,
      f (d.rep a) - f (gaugeTransform e p.2 (d.rep b)) + 8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P π (gaugeTransform e p.2 (d.rep b))) = 1 := fun a b p hp =>
    (hindexOne _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _
      (gaugeTransform_mem_criticalSet P π hp.1 (rep_mem_criticalSet d b))
      (isIrreducible_gaugeTransform (isIrreducible_rep d b) hp.1) _ hp.2.1).1 hp.2.2
  have hO : ∀ a b, (trajectoryOrbits d a b).Finite := fun a b =>
    finite_trajectoryOrbits_of_isAdmissible hπ d a b hinv hone (hindex a b)
  obtain ⟨ħ, hħ, hquantum⟩ := exists_quantum_drop_add (P := P) (π := π)
  have hη : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π,
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        ħ / 2 < perturbedChernSimons P π p - perturbedChernSimons P π q := fun p hp q hq h =>
    (half_lt_self hħ).trans_le (by simpa using hquantum p hp q hq 0 (by simpa using h))
  classical
  let s := fun a b O => if h : O ∈ trajectoryOrbits d a b then
    (hS.existsUnique_isOrbitSign hπ d h).choose else 0
  have hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O := fun a b O h => by
    simp only [s, dif_pos h]
    exact (hS.existsUnique_isOrbitSign hπ d h).choose_spec
  refine differential_comp_differential_of_curves d hO s hs fun a c => ?_
  obtain ⟨G, g, hc, hi, h0, hn, hg, hinc, hpair⟩ := hhalf _ (half_pos hħ) hη
    (fun p hp q hq k hk => by linarith [hquantum p hp q hq k hk]) a c
  obtain ⟨E, T₀, hEc, hEi, hleave, hdisj, hseq, hsign⟩ := exists_trajectoryEnds d hinv hone hred
    hindexOne hindexTwo (half_pos hħ) (finite_pairsOver (hO a) fun b => hO b c)
    (fun b => ne_of_trajectoryOrbits_nonempty d hδ) g
    (fun p => s a p.1.1 p.1.2.1 * s p.1.1 c p.1.2.2) (fun A hA => by
      choose h hh hA hlost using hA
      exact exists_subseq_decay_of_index_two d a c hπ hinv (fun p hp q hq => hone p hp q hq)
        (half_pos hħ) (fun p hp q hq k hk => by linarith [hquantum p hp q hq k hk]) hh
        (fun n => (hA n).1) (fun n => by
          have h2 := (hindexTwo _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _
            (gaugeTransform_mem_criticalSet P π (hh n) (rep_mem_criticalSet d c))
            (isIrreducible_gaugeTransform (isIrreducible_rep d c) (hh n)) _ (hA n).1).1 (hA n)
          rw [hinv _ (hh n) _ (rep_mem_criticalSet d c).1] at h2
          exact h2.le) hlost)
    fun p => hpair p _ _ (hs a _ _ p.2.1).1 (hs _ c _ p.2.2).1
  exact ⟨_, G, g, E, T₀, hc, hi, h0, hn, hg, hinc, hEc, hEi, hleave, hdisj, hseq, hsign⟩

end FarTopology.InstantonClosed

end
