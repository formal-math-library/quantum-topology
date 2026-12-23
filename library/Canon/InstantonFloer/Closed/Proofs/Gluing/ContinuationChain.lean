/-
The continuation map of regular data commutes with the differentials: the assembly.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BrokenPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.DistinctClasses
import Canon.InstantonFloer.Closed.Proofs.Gluing.FiniteIndexOne
import Canon.InstantonFloer.Closed.Proofs.Gluing.FiniteIndexZero
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectorySwitch
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ClosedIndexOne
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLines
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSequences
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.TwoCentreDecay

/-!
# The continuation map is a chain map

For admissible ends, potentials of the spectral flows bound the indices below, so solutions of
index one subconverge or break once, at an irreducible class, and both kinds of broken solutions
are finite in number.  With readings of the moduli spaces of index one and half-lines at their
broken solutions this makes the continuation map commute with the differentials.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_decay_of_index_one`: solutions of index at most one
  decay uniformly from one or two centres along a subsequence.
* `FarTopology.InstantonClosed.continuationMap_comm_of_isAdmissible`: the chain map law.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {f f' : Form M → ℝ}

/-- **Solutions of index one between two classes decay from one or two centres**, along a
subsequence and uniformly. -/
theorem exists_subseq_decay_of_index_one (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π')
    (H : Homotopy P π P' π') (d : OrientationData P π) (d' : OrientationData P' π')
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
    (a : IrreducibleCriticalClass P π) (c : IrreducibleCriticalClass P' π')
    {A : ℕ → ℝ → Form M} {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M)
    (hA : ∀ n, H.IsFlowLine (d.rep a) (gaugeTransform e' (g n) (d'.rep c)) (A n))
    (hindex : ∀ n, f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P' π' (gaugeTransform e' (g n) (d'.rep c))) ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))) := by
  have := finite_criticalClass P π hπ
  have := finite_criticalClass P' π' hπ'
  have hgap := exists_gap_of_isGeneric P π hπ.2
  have hgap' := exists_gap_of_isGeneric P' π' hπ'.2
  have hjetH := hasFieldJetBounds_continuationField H
  have ha := rep_mem_criticalSet d a
  have hc := rep_mem_criticalSet d' c
  have hβ : ∀ n, IsConnection (gaugeTransform e' (g n) (d'.rep c)) := fun n =>
    isConnection_gaugeTransform e' (hg n) hc.1
  obtain ⟨V, hV⟩ := eventually_components_velocity_le H hinv hinv' hgap hgap'
    hnonneg (fun p hp q hq w h hlt => zero_le_one.trans (hone p hp q hq w h hlt))
    (fun p hp q hq w h hlt => zero_le_one.trans (hone' p hp q hq w h hlt))
    hA (fun _ => ha.1) hβ ha hc (fun _ => rfl)
    (fun n => GaugeSpace.point_gaugeTransform hc.1 (hg n)) hindex (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hV
  obtain ⟨B, hB⟩ := hjetH V 3 1 one_pos
  have hE : ∀ n, perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P' π' (gaugeTransform e' (g n) (d'.rep c)) ≤
        (1 - f (d.rep a) + f' (d'.rep c)) / 8 := fun n => by linarith [hindex n]
  have hends := hasBubbleLimits_continuation H (hasJetBounds P π) (hasJetBounds P' π')
    (hasContinuations P π) (hasContinuations P' π') hgap hgap' (fun n => hA (N + n))
    (fun _ => ha.1) (fun n => hβ _) fun n => hE _
  obtain ⟨φ, hφ, hdecay⟩ := exists_subseq_decay_of_index_lt_two hgap hgap' H hinv hinv' hone hone'
    hnonneg ha hc (fun n => hg (N + n)) (A := fun n => A (N + n)) (fun n => hA _)
    (fun n => hindex _) one_lt_two hends.1 hends.2
    (fun φ _ => exists_isContinuationBubbleLimit H (hasJetBounds P π) (hasJetBounds P' π') hjetH
      (hasFieldContinuations_continuationField H) hgap hgap' (fun k => hA (N + φ k))
      (fun _ => ha.1) (fun k => hβ _) fun k => hE _)
    (B := B) fun n t => by
      obtain ⟨h, hh, hhB⟩ := hB (fixedComponents e H.frame (A (N + n)))
        (isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) (hA _).2.1)
        (isConnection_fixedComponents (hA _).1) (t - 1) (t + 2) (by linarith)
        (fun s _ => (formVelocity_fixedComponents_eq_iff H isOpen_univ
          (fun i => ((hA _).2.1 i).contMDiffOn) (fun r _ => (hA _).1 r) (mem_univ s)).2
          (funext fun i => funext fun x => (hA _).2.2.1 s i x))
        fun s _ => hN _ (Nat.le_add_right N n) s
      exact ⟨h, hh, fun s hs => hhB s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  exact ⟨fun n => N + φ n, fun m n h => Nat.add_lt_add_left (hφ h) N, hdecay⟩

/-- **The continuation map of regular data commutes with the differentials**, given what
potentials of the spectral flows bound, the signs and the isolation of its solutions of index zero,
and readings of the moduli spaces of index one with half-lines at the broken solutions. -/
theorem continuationMap_comm_of_isAdmissible (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π')
    (hS : HasSwitchTheory P π) (hS' : HasSwitchTheory P' π')
    (H : Homotopy P π P' π') (d : OrientationData P π) (d' : OrientationData P' π')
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
    (hindex : ∀ a b, ∀ p ∈ indexOneTrajectories d a b,
      f (d.rep a) - f (gaugeTransform e p.2 (d.rep b)) + 8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P π (gaugeTransform e p.2 (d.rep b))) = 1)
    (hindex' : ∀ a b, ∀ p ∈ indexOneTrajectories d' a b,
      f' (d'.rep a) - f' (gaugeTransform e' p.2 (d'.rep b)) +
        8 * (perturbedChernSimons P' π' (d'.rep a) -
          perturbedChernSimons P' π' (gaugeTransform e' p.2 (d'.rep b))) = 1)
    (hindexZero : ∀ a b, ∀ p ∈ H.indexZeroSolutions d d' a b,
      f (d.rep a) - f' (gaugeTransform e' p.2 (d'.rep b)) +
        8 * (perturbedChernSimons P π (d.rep a) -
          perturbedChernSimons P' π' (gaugeTransform e' p.2 (d'.rep b))) ≤ 0)
    (hindexH : ∀ a c, ∀ g ∈ gaugeGroup M, ∀ w,
      H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
        (IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) w ↔
          f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
            perturbedChernSimons P' π' (gaugeTransform e' g (d'.rep c))) = 1))
    (hkernel : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
      IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
        f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) = 0 →
          ∀ v ∈ sections e, H.linearizedOperator w v = 0 → v = 0)
    (hred : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
      ¬ IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
        2 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hred' : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
      ¬ IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
        1 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hindexOne : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
      IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 1 →
          HasIndexOne P π w)
    (hindexOne' : ∀ p ∈ criticalSet P' π', IsIrreducible e' p → ∀ q ∈ criticalSet P' π',
      IsIrreducible e' q → ∀ w, InstantonFloer.Closed.IsFlowLine P' π' p q w →
        f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q) = 1 →
          HasIndexOne P' π' w)
    (hiso : ∀ a b, ∀ g ∈ gaugeGroup M, ∀ L,
      H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep b)) L →
      ∀ A : ℕ → ℝ → Form M, (∀ n, A n ∈ Prod.fst '' H.indexZeroSolutions d d' a b) →
        (∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
          ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
            C j w * Real.exp (-δ * |t|)) →
        (∀ j w i, TendstoUniformly
          (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
          (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop) →
        ∀ᶠ n in atTop, A n = L)
    (hsigns : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      ∃! σ, H.IsSolutionSign d d' a b A σ)
    (hhalf : ∀ a c, ∃ (G : moduliSpace H d d' a c → ℝ → moduliSpace H d d' a c)
      (g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ),
      (∀ x, ContinuousOn (G x) (Icc (-1) 1)) ∧ (∀ x, InjOn (G x) (Icc (-1) 1)) ∧
      (∀ x, G x 0 = x) ∧ (∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      (∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, (0 < g x (G x u) ↔ 0 < u) ∧ (g x (G x u) < 0 ↔ u < 0)) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g (G x r) (G x (r + h))) ∧
      (∀ (p : brokenBefore H d d' a c) σ τ, IsOrbitSign d a p.1.1 p.1.2.1 σ →
        H.IsSolutionSign d d' p.1.1 c p.1.2.2 τ →
        ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ)
          (A : ℝ → Form M) (h : M → ℍ[ℝ]), (A, h) ∈ indexOneTrajectories d a p.1.1 ∧
          translationOrbit A = p.1.2.1 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
          (∀ hp : ∀ t, IsConnection (p.1.2.2 t), ∀ t ≤ 0, Tendsto
            (fun T => GaugeSpace.point (e := e) (pathForm (E T).1 t)
              (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
            atTop (𝓝 (GaugeSpace.point (p.1.2.2 t) (hp t)))) ∧
          (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
              (GaugeSpace.point (e := e) (pathForm (E T).1 (1 * (t + -(2 * T))))
                (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
              (GaugeSpace.point (A t) (hA t)) ≤ ε) ∧
          (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
            (k : M → ℍ[ℝ]), (L, k) ∈ indexOneTrajectories d a p.1.1 →
            translationOrbit L = p.1.2.1 → Tendsto S atTop atTop →
            (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
            (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
              ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
                e.iteratedDeriv w (formVelocity^[j] (fun s =>
                  preglue (gaugeTransform e k (d.rep p.1.1)) L
                    (fun t => gaugeTransform (H.frame t) k (p.1.2.2 t))
                    (S n / 2) (s + S n / 2)) t i) x‖ ≤ ε) →
            ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
          ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
            σ * τ = 1 ∧ 0 < g (E T) (E T') ∨ σ * τ = -1 ∧ g (E T) (E T') < 0) ∧
      ∀ (p : brokenAfter H d d' a c) σ τ, H.IsSolutionSign d d' a p.1.1 p.1.2.1 σ →
        IsOrbitSign d' p.1.1 c p.1.2.2 τ →
        ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ)
          (A : ℝ → Form M) (h : M → ℍ[ℝ]), (A, h) ∈ indexOneTrajectories d' p.1.1 c ∧
          translationOrbit A = p.1.2.2 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
          (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t ≤ 0, Tendsto
            (fun T => GaugeSpace.point (e := e) (pathForm (E T).1 t)
              (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
            atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
          (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t, 1 ≤ t → Tendsto
            (fun T => GaugeSpace.point (e := e') (pathForm (E T).1 t)
              (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
            atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
          (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
              (GaugeSpace.point (e := e') (pathForm (E T).1 (-1 * (t + -(2 * T))))
                (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
              (GaugeSpace.point (A (-t)) (hA (-t))) ≤ ε) ∧
          (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
            (k k' : M → ℍ[ℝ]), (p.1.2.1, k) ∈ H.indexZeroSolutions d d' a p.1.1 →
            (L, k') ∈ indexOneTrajectories d' p.1.1 c → translationOrbit L = p.1.2.2 →
            Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
            (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
              ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
                e.iteratedDeriv w (formVelocity^[j] (fun s =>
                  preglue (gaugeTransform e' k (d'.rep p.1.1)) p.1.2.1
                    (fun t => gaugeTransform e' k (L t)) (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
            ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
          ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
            -(σ * τ) = 1 ∧ 0 < g (E T) (E T') ∨ -(σ * τ) = -1 ∧ g (E T) (E T') < 0) :
    H.continuationMap d d' ∘ₗ differential d = differential d' ∘ₗ H.continuationMap d d' := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.2.1 _ hA
  obtain ⟨δ', hδ'⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 _ hA
  have hO : ∀ a b, (trajectoryOrbits d a b).Finite := fun a b =>
    finite_trajectoryOrbits_of_isAdmissible hπ d a b hinv hone (hindex a b)
  have hO' : ∀ a b, (trajectoryOrbits d' a b).Finite := fun a b =>
    finite_trajectoryOrbits_of_isAdmissible hπ' d' a b hinv' hone' (hindex' a b)
  have hZ : ∀ a b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite := fun a b =>
    finite_fst_indexZeroSolutions_of_isAdmissible hπ hπ' H d d' a b hinv hinv' hone hone' hnonneg
      (hindexZero a b) (hiso a b)
  classical
  let s := fun a b O => if h : O ∈ trajectoryOrbits d a b then
    (hS.existsUnique_isOrbitSign hπ d h).choose else 0
  let s' := fun a b O => if h : O ∈ trajectoryOrbits d' a b then
    (hS'.existsUnique_isOrbitSign hπ' d' h).choose else 0
  let t := fun a b A => if h : A ∈ Prod.fst '' H.indexZeroSolutions d d' a b then
    (hsigns a b A h).choose else 0
  have hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O := fun a b O h => by
    simp only [s, dif_pos h]
    exact (hS.existsUnique_isOrbitSign hπ d h).choose_spec
  have hs' : ∀ a b, ∀ O ∈ trajectoryOrbits d' a b,
      IsOrbitSign d' a b O (s' a b O) ∧ ∀ σ, IsOrbitSign d' a b O σ → σ = s' a b O :=
    fun a b O h => by
    simp only [s', dif_pos h]
    exact (hS'.existsUnique_isOrbitSign hπ' d' h).choose_spec
  have ht : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      H.IsSolutionSign d d' a b A (t a b A) ∧
        ∀ σ, H.IsSolutionSign d d' a b A σ → σ = t a b A := fun a b A h => by
    simp only [t, dif_pos h]
    exact (hsigns a b A h).choose_spec
  refine continuationMap_comm_of_curves H d d' hO hO' hZ s s' t hs hs' ht fun a c => ?_
  obtain ⟨G, g, hc, hi, h0, hn, hg, hinc, hbefore, hafter⟩ := hhalf a c
  obtain ⟨E, T₀, hEc, hEi, hleave, hdisj, hleft, hright, hsb, hsa⟩ := exists_halfLines H d d'
    (finite_brokenBefore H d d' (hO a) fun b => hZ b c)
    (finite_brokenAfter H d d' (hZ a) fun b => hO' b c)
    (fun b => ne_of_trajectoryOrbits_nonempty d hδ)
    (fun b => ne_of_trajectoryOrbits_nonempty d' hδ') g
    (fun p => s a p.1.1 p.1.2.1 * t p.1.1 c p.1.2.2)
    (fun q => -(t a q.1.1 q.1.2.1 * s' q.1.1 c q.1.2.2))
    (fun p => hbefore p _ _ (hs a _ _ p.2.1).1 (ht _ c _ p.2.2).1)
    (fun q => hafter q _ _ (ht a _ _ q.2.1).1 (hs' _ c _ q.2.2).1)
    (pieces_of_leftBroken_limit H d d' a c (fun k hk w hw => (hindexH a c k hk w hw).1) hinv'
      hnonneg hkernel hone hred hindexOne)
    (pieces_of_rightBroken_limit H d d' a c (fun k hk w hw => (hindexH a c k hk w hw).1) hinv'
      hnonneg hkernel hone' hred' hindexOne')
  refine ⟨G, g, E, T₀, hc, hi, h0, hn, hg, hinc, hEc, hEi, hleave, hdisj, ?_, hsb, hsa⟩
  refine exists_subseq_tendsto_or_mem_ends H d d' a c E T₀ (fun A hA => ?_)
    (fun A B k hk hA hB huni => isIndexOneSolution_of_tendstoUniformly H d d' a c (hindexH a c)
      hk hA hB fun i => huni 0 [] i) hleft hright
  choose k hk hline using hA
  exact exists_subseq_decay_of_index_one hπ hπ' H d d' hinv hinv' hone hone' hnonneg
    a c hk (fun n => (hline n).1)
    fun n => ((hindexH a c _ (hk n) _ (hline n).1).1 (hline n)).le

end FarTopology.InstantonClosed

end
