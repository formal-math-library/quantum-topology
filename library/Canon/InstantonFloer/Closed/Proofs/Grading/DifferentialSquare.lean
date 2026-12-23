/-
The differential squares to zero, from curves and phases.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.DifferentialSquare
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryReading
import Canon.InstantonFloer.Closed.Proofs.Grading.TrajectoryValue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PairReading

/-!
# The differential of admissible data squares to zero

The potential of the spectral flow bounds the values of trajectories, readings of the moduli
spaces of index two come from their curves, and the direction of the half-line at a broken pair
from two phases of the velocity.  So curves with their derivatives and half-lines with their
phases give the law.

## Main results

* `FarTopology.InstantonClosed.differential_comp_differential_of_phases`: the law.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **The differential squares to zero** for admissible data on an integral homology sphere, given
curves through the normalised trajectories of index two with positive tangents and half-lines at
the broken pairs whose phases move as those of the two pieces. -/
theorem differential_comp_differential_of_phases
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
    (hS : HasSwitchTheory P π) (d : OrientationData P π)
    (hcurves : ∀ η : ℝ, 0 < η → (∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π,
        perturbedChernSimons P π q < perturbedChernSimons P π p →
          η < perturbedChernSimons P π p - perturbedChernSimons P π q) →
      (∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
        0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
          2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k) →
      ∀ a c, ∃ G : trajectoryModuli d η a c → ℝ → trajectoryModuli d η a c,
      (∀ x, ContinuousOn (G x) (Icc (-1) 1)) ∧ (∀ x, InjOn (G x) (Icc (-1) 1)) ∧
      (∀ x, G x 0 = x) ∧ (∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ k, IsPositiveTangent d a c (G x r).1 k ∧
        ∀ (t : ℝ) (h : Form M), IsConnection h →
          (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
            l2Inner e (covDeriv e (pathForm (G x r).1 t) ψ) h = 0) →
          HasDerivAt (fun s => l2Inner e (pathForm (G x s).1 t) h) (l2Inner e (k t).2 h) r) ∧
      ∀ x, ∃ k, IsPositiveTangent d a c x.1 k ∧
        ∀ (ρ : ℝ → ℝ) (R t : ℝ) (V : ℝ → Form M), Continuous ρ → (∀ s, R < |s| → ρ s = 0) →
          (∀ i, Continuous fun p : ℝ × M => V p.1 i p.2) →
          (∀ s, |s| ≤ R → IsConnection (V (t + s)) ∧
            ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
              l2Inner e (covDeriv e (pathForm x.1 (t + s)) ψ) (V (t + s)) = 0) →
          HasDerivAt (fun r => neckPhase e ρ 1 (fun _ => V) t (G x r).1)
            (-∫ s, ρ s * l2Inner e (k (t + s)).2 (V (t + s))) 0)
    (hpairs : ∀ η : ℝ, 0 < η → (∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π,
        perturbedChernSimons P π q < perturbedChernSimons P π p →
          η < perturbedChernSimons P π p - perturbedChernSimons P π q) →
      (∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
        0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
          2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k) →
      ∀ a c, ∀ (p : brokenPairs d a c) σ τ, IsOrbitSign d a p.1.1 p.1.2.1 σ →
        IsOrbitSign d p.1.1 c p.1.2.2 τ →
        ∃ (E : ℝ → trajectoryModuli d η a c) (T₀ : ℝ) (A B : ℝ → Form M) (h k' : M → ℍ[ℝ])
          (ρ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (v : ℝ → PairPath M) (ta tb : ℝ → ℝ),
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
          Continuous ρ ∧ (∀ s, R < |s| → ρ s = 0) ∧
          (∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2) ∧
          (∀ᶠ T in atTop, ∀ t ∈ ({ta T, tb T} : Set ℝ), ∀ s, |s| ≤ R →
            IsConnection (V T (t + s)) ∧ ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
              l2Inner e (covDeriv e (pathForm (E T).1 (t + s)) ψ) (V T (t + s)) = 0) ∧
          (∃ c > 0, ∃ C, ∀ᶠ T in atTop,
            c ≤ ∫ s, ρ s * l2Inner e (v T (ta T + s)).2 (V T (ta T + s)) ∧
              |∫ s, ρ s * l2Inner e (v T (tb T + s)).2 (V T (tb T + s))| ≤ C) ∧
          (∃ k > 0, ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
            k * (T' - T) ≤ neckPhase e ρ 1 (fun _ => V T) (tb T) (E T').1 -
              neckPhase e ρ 1 (fun _ => V T) (tb T) (E T).1) ∧
          (∀ ε > 0, ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
            |neckPhase e ρ 1 (fun _ => V T) (ta T) (E T').1 -
              neckPhase e ρ 1 (fun _ => V T) (ta T) (E T).1| ≤ ε * (T' - T)) ∧
          ∀ᶠ T in atTop, ∀ u, IsPositiveTangent d a c (E T).1 u →
            0 < ((σ * τ : ℤ) : ℝ) *
              ((∫ s, ρ s * l2Inner e (v T (tb T + s)).2 (V T (tb T + s))) *
                  (∫ s, ρ s * l2Inner e (u (ta T + s)).2 (V T (ta T + s))) -
                (∫ s, ρ s * l2Inner e (v T (ta T + s)).2 (V T (ta T + s))) *
                  (∫ s, ρ s * l2Inner e (u (tb T + s)).2 (V T (tb T + s))))) :
    differential d ∘ₗ differential d = 0 := by
  obtain ⟨f, hinv, hone, hred, hindexOne, hindexTwo⟩ := exists_trajectoryPotential hM hπ
  refine differential_comp_differential_of_isAdmissible hπ hS d hinv hone hred hindexOne hindexTwo
    fun η hη hquantum hperiod a c => ?_
  obtain ⟨G, hc, hi, h0, hn, hcurve, hphase⟩ := hcurves η hη hquantum hperiod a c
  obtain ⟨G', g, h1, h2, h3, h4, h5, h6, hdirection⟩ := exists_trajectoryReading hS G hc hi h0 hn
    fun x => (hcurve x).mono fun r ⟨k, hk, hd⟩ => ⟨k, hk, fun t h hh horth _ => hd t h hh horth⟩
  refine ⟨G', g, h1, h2, h3, h4, h5, h6, fun p σ τ hσ hτ => ?_⟩
  obtain ⟨E, T₀, A, B, h, k', ρ, R, V, v, ta, tb, hA, hAO, hB, hBO, hEc, hEi, hlimA, hlimB,
    hseq, hρ, hρR, hV, horth, ⟨c₀, hc₀, C, hv⟩, ⟨k, hk, hlate⟩, hearly, hsign⟩ :=
    hpairs η hη hquantum hperiod a c p σ τ hσ hτ
  refine ⟨E, T₀, A, B, h, k', hA, hAO, hB, hBO, hEc, hEi, hlimA, hlimB, hseq, ?_⟩
  have hs : σ * τ = 1 ∨ σ * τ = -1 := by
    obtain ⟨⟨q, hq, hqO⟩, hσ'⟩ := hσ
    obtain ⟨⟨q', hq', hqO'⟩, hτ'⟩ := hτ
    exact Int.isUnit_iff.1 ((hσ' q hq hqO).1.mul (hτ' q' hq' hqO').1)
  obtain ⟨ℓ, hgrow, hderiv⟩ := eventually_pairPhase_direction G E hs
    (fun T t W => ∫ s, ρ s * l2Inner e (W (t + s)).2 (V T (t + s))) hc₀ hk hv hlate hearly
    (horth.mono fun T hT => by
      obtain ⟨u, hu, hd⟩ := hphase (E T)
      exact ⟨u, hu, fun t ht => hd ρ R t (V T) hρ hρR (hV T) (hT t ht)⟩)
    hsign
  exact hdirection E T₀ ℓ (σ * τ) hEc hgrow hderiv

end FarTopology.InstantonClosed

end
