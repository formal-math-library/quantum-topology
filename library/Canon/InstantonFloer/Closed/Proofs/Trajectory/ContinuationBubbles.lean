/-
Solutions of index zero of interpolating data decay uniformly.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationJets
import Canon.InstantonFloer.Closed.Proofs.Trajectory.HomotopyContinuations
import Canon.InstantonFloer.Closed.Proofs.Trajectory.JetBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBubbleLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking

/-!
# Bubbles of solutions of interpolating data

Assume that the two ends have gaps at their critical points.  As limits of solutions of the field
of the data continue across a bad time, solutions of index less than eight
have limits with bubbles and therefore bounded velocity; so they have all derivatives bounded near
each time, and those of index zero decay at one exponential rate along a subsequence.

## Main results

* `FarTopology.InstantonClosed.eventually_components_velocity_le`: no bubbles below index eight.
* `FarTopology.InstantonClosed.exists_subseq_decay_of_continuations`: uniform decay at index zero.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  [Finite (CriticalClass P π)] [Finite (CriticalClass P' π')]
  (H : Homotopy P π P' π') {f f' : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
  (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
    ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
      ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
  (hgap' : ∀ γ ∈ criticalSet P' π', ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
    ∫ x, pairInner u u x ∂Manifold.frameVolume e'.toFun ≤ C₀ *
      ∫ x, pairInner (hessian P' π' γ u) (hessian P' π' γ u) x ∂Manifold.frameVolume e'.toFun)
  (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
    0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))

include hinv hinv' hgap hgap' hnonneg

/-- **No bubbles below the index eight.**  The components in the first frame of solutions of index
at most `N < 8` have eventually bounded velocity. -/
theorem eventually_components_velocity_le
    (hpos : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        0 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hpos' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
      perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
        0 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))
    {A : ℕ → ℝ → Form M} {α β : ℕ → Form M} (hA : ∀ n, H.IsFlowLine (α n) (β n) (A n))
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {a b : Form M}
    (ha : a ∈ criticalSet P π) (hb : b ∈ criticalSet P' π')
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n) = GaugeSpace.point a ha.1)
    (hβb : ∀ n, GaugeSpace.point (e := e') (β n) (hβ n) = GaugeSpace.point b hb.1)
    {N : ℝ} (hN : ∀ n, f a - f' b +
      8 * (perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n)) ≤ N) (hN8 : N < 8) :
    ∃ V : ℝ, ∀ᶠ n in atTop, ∀ t i x,
      ‖formVelocity (fixedComponents e H.frame (A n)) t i x‖ ≤ V := by
  have hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n) ≤
      (N - f a + f' b) / 8 := fun n => by linarith [hN n]
  have hends := hasBubbleLimits_continuation H (hasJetBounds P π) (hasJetBounds P' π')
    (hasContinuations P π) (hasContinuations P' π') hgap hgap' hA hα hβ hE
  obtain ⟨V, hV⟩ := exists_bound_continuation_velocity H hinv hinv' hpos hpos' hA hends.1 hends.2
    (fun φ _ => exists_isContinuationBubbleLimit H (hasJetBounds P π) (hasJetBounds P' π')
      (hasFieldJetBounds_continuationField H)
      (hasFieldContinuations_continuationField H) hgap hgap' (fun k => hA (φ k)) (fun k => hα _)
      (fun k => hβ _) fun k => hE _)
    hnonneg hα hβ ha hb hαa hβb hN hN8
  obtain ⟨C, hC, hF⟩ := exists_isFramePathBounded_homotopy H
  refine ⟨C * ∑ _b : Fin 3, V, hV.mono fun n hn t i x => ?_⟩
  rw [formVelocity_fixedComponents]
  refine (norm_matForm_le (fun a b => (hF.entries t x a b).2.1) _ i).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hC)
  rw [movingVelocity_eq_of_flow H (hA n).2.1 (hA n).1
    (funext fun i => funext fun x => (hA n).2.2.1 t i x),
    show formVelocity (A n) t = matForm (H.frameVelocity t) (A n t) +
      starCurvature (H.frame t) (A n t) + H.gradient t (A n t) from
      funext fun i => funext fun x => (hA n).2.2.1 t i x]
  refine le_trans (le_of_eq (congrArg norm ?_)) (hn t j x)
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

/-- **Solutions of index zero decay uniformly along a subsequence.** -/
theorem exists_subseq_decay_of_continuations (d : OrientationData P π) (d' : OrientationData P' π')
    (a : IrreducibleCriticalClass P π) (b : IrreducibleCriticalClass P' π')
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hone' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
      perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
        1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))
    (hindex : ∀ p ∈ H.indexZeroSolutions d d' a b,
      f (d.rep a) - f' (gaugeTransform e' p.2 (d'.rep b)) +
      8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P' π' (gaugeTransform e' p.2 (d'.rep b))) ≤ 0)
    {A : ℕ → ℝ → Form M} (hA : ∀ n, A n ∈ Prod.fst '' H.indexZeroSolutions d d' a b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|) := by
  have ha := rep_mem_criticalSet d a
  have hb := rep_mem_criticalSet d' b
  choose p hp hpA using hA
  obtain rfl : (fun n => (p n).1) = A := funext hpA
  have hline : ∀ n, H.IsFlowLine (d.rep a) (gaugeTransform e' (p n).2 (d'.rep b)) (p n).1 :=
    fun n => (hp n).2.1
  have hβ : ∀ n, IsConnection (gaugeTransform e' (p n).2 (d'.rep b)) := fun n =>
    isConnection_gaugeTransform e' (hp n).1 hb.1
  have hN : ∀ n, f (d.rep a) - f' (d'.rep b) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P' π' (gaugeTransform e' (p n).2 (d'.rep b))) ≤ 0 := fun n => by
    simpa only [hinv' _ (hp n).1 _ hb.1] using hindex _ (hp n)
  obtain ⟨V, hV⟩ := eventually_components_velocity_le H hinv hinv'
    hgap hgap' hnonneg
    (fun p hp q hq w h hlt => zero_le_one.trans (hone p hp q hq w h hlt))
    (fun p hp q hq w h hlt => zero_le_one.trans (hone' p hp q hq w h hlt))
    hline (fun _ => ha.1) hβ ha hb (fun _ => rfl)
    (fun n => GaugeSpace.point_gaugeTransform hb.1 (hp n).1) hN (by norm_num)
  obtain ⟨N, hN'⟩ := eventually_atTop.1 hV
  obtain ⟨B, hB⟩ := hasFieldJetBounds_continuationField H V 3 1 one_pos
  obtain ⟨C₀, hC₀, hgap₀⟩ := hgap _ ha
  obtain ⟨C₁, hC₁, hgap₁⟩ := hgap' _ hb
  have hends := fun φ : ℕ → ℕ => hasBubbleLimits_continuation H (hasJetBounds P π)
    (hasJetBounds P' π') (hasContinuations P π) (hasContinuations P' π') hgap hgap'
    (fun n => hline (φ n)) (fun _ => ha.1) (fun n => hβ _)
    (E := (0 - f (d.rep a) + f' (d'.rep b)) / 8) fun n => by linarith [hN (φ n)]
  obtain ⟨φ, hφ, hdecay⟩ := exists_subseq_decay_indexZeroSolutions H d d' a b hinv hinv' hone hone'
    hnonneg hindex hC₀ hgap₀ hC₁ hgap₁ (A := fun n => (p (N + n)).1)
    (fun n => ⟨_, hp _, rfl⟩) (fun n => (hline _).1) (hends (N + ·)).1 (hends (N + ·)).2
    (fun φ _ => exists_isContinuationBubbleLimit H (hasJetBounds P π) (hasJetBounds P' π')
      (hasFieldJetBounds_continuationField H)
      (hasFieldContinuations_continuationField H) hgap hgap' (fun k => hline (N + φ k))
      (fun _ => ha.1) (fun k => hβ _)
      (E := (0 - f (d.rep a) + f' (d'.rep b)) / 8) fun k => by linarith [hN (N + φ k)])
    (B := B) fun n t => by
      obtain ⟨g, hg, hgB⟩ := hB (fixedComponents e H.frame (p (N + n)).1)
        (isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) (hline _).2.1)
        (isConnection_fixedComponents (hline _).1) (t - 1) (t + 2) (by linarith)
        (fun s _ => (formVelocity_fixedComponents_eq_iff H isOpen_univ
          (fun i => ((hline _).2.1 i).contMDiffOn) (fun r _ => (hline _).1 r) (mem_univ s)).2
          (funext fun i => funext fun x => (hline _).2.2.1 s i x))
        fun s _ => hN' _ (Nat.le_add_right N n) s
      exact ⟨g, hg, fun s hs => hgB s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  exact ⟨fun n => N + φ n, fun m n h => Nat.add_lt_add_left (hφ h) N, hdecay⟩

end FarTopology.InstantonClosed

end
