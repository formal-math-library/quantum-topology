/-
Solutions of long composites between critical points have no negative value.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeDecay
import Canon.InstantonFloer.Closed.Proofs.Gluing.GoodPathNonneg

/-!
# Long composites have no negative values

A sequence of solutions of longer and longer composite data of negative value has, along a
subsequence, one pair of critical classes as ends and values at most a negative bound.  The two
limits have no negative value and the segments between pay for their drops, so there is none.

* `FarTopology.InstantonClosed.eventually_pathValue_nonneg_composite_critical`: no negative value
  between any two critical points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **Solutions of long composites between any two critical points have no negative value**,
where the trajectories that lose drop have value at least one and the two data no negative
value. -/
theorem eventually_pathValue_nonneg_composite_critical (H : Homotopy P π P' π')
    (K : Homotopy P' π' P π) (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') {f f' : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hone' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
      perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
        1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hnonneg' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P π, ∀ w, K.IsFlowLine p q w →
      0 ≤ f' p - f q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P π q)) :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ u,
          IsPathSolution e F (concatGradient H K T) p q u → 0 ≤ pathValue P π f p q := by
  have := finite_criticalClass P π hπ
  have := finite_criticalClass P' π' hπ'
  by_contra h
  have hlong : ∀ n : ℕ, ∃ T : ℝ, 4 + n ≤ T ∧ ∃ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) ∧ (∀ t, 0 ≤ t → F t = K.frame (t - T)) ∧
      ∃ p q, ∃ u, p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
        IsPathSolution e F (concatGradient H K T) p q u ∧ pathValue P π f p q < 0 := fun n => by
    by_contra hn
    refine h ((eventually_ge_atTop (4 + n : ℝ)).mono fun T hT F hl hr p hp q hq u hu => ?_)
    by_contra hneg
    exact hn ⟨T, hT, F, hl, hr, p, q, u, hp, hq, hu, not_le.1 hneg⟩
  choose T hT F hl hr p q u hp hq hu hneg using hlong
  obtain ⟨φ, hφ, a, ha, b, hb, N, hN0, hN⟩ := exists_subseq_pathValue_le hinv hp hq hneg
  have hT4 : ∀ n, 4 ≤ T (φ n) := fun n => le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (hT (φ n))
  have hTtop : Tendsto (fun n => T (φ n)) atTop atTop :=
    (tendsto_atTop_mono hT (tendsto_atTop_add_const_left _ 4 tendsto_natCast_atTop_atTop)).comp
      hφ.tendsto_atTop
  have hflow := fun n =>
    flow_of_isPathSolution_concat H K (hT4 n) (hl (φ n)) (hr (φ n)) (hu (φ n))
  exact hN0.not_ge (exists_subseq_composite_quiet H K (hasJetBounds P π) (hasJetBounds P' π')
    (hasFieldJetBounds_continuationField H) (hasFieldJetBounds_continuationField K)
    (hasContinuations P π) (hasContinuations P' π') (hasFieldContinuations_continuationField H)
    (hasFieldContinuations_continuationField K) (exists_gap_of_isGeneric P π hπ.2)
    (exists_gap_of_isGeneric P' π' hπ'.2) hinv hinv' hone hone' hnonneg hnonneg' hT4 hTtop
    (fun n => (hu (φ n)).2.1) (fun n => (hu (φ n)).1) (fun n => (hflow n).1)
    (fun n => (hflow n).2) (fun n => (hu (φ n)).2.2.2.1) (fun n => (hu (φ n)).2.2.2.2)
    (fun n => (hp (φ n)).1) (fun n => (hq (φ n)).1) ha hb (fun n => (hN n).1) (fun n => (hN n).2.1)
    hN0.le (fun n => (hN n).2.2) (fun _ => 0) one_pos).1

end FarTopology.InstantonClosed

end
