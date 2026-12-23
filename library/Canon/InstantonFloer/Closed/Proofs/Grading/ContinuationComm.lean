/-
The continuation map of regular data commutes with the differentials.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContinuationChain
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopySwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexZeroIsolation
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingRegularAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionSigns
import Canon.InstantonFloer.Closed.Proofs.Grading.ReducibleValue

/-!
# Continuation maps are chain maps

Admissible ends and regular data have potentials of the spectral flows, solutions of index zero
have one sign and solutions of bounded energy continue across bad times.  So the continuation map
commutes with the differentials where the moduli spaces of index one have half-lines at their
broken solutions: the adjoint equation along solutions of index zero of regular data is solvable.

## Main results

* `FarTopology.InstantonClosed.continuationMap_comm_of_inputs`: the chain map law.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The continuation map of regular data commutes with the differentials**, from the switch
theories and the half-lines at broken solutions. -/
theorem continuationMap_comm_of_inputs (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (H : Homotopy P π P' π')
    (hreg : H.IsRegular) (d : OrientationData P π) (d' : OrientationData P' π')
    (hS : HasSwitchTheory P π) (hS' : HasSwitchTheory P' π')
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
  obtain ⟨f, f', h⟩ := exists_isFlowPotentialPair_of_isAdmissible H hM hreg hπ hπ'
  exact continuationMap_comm_of_isAdmissible hπ hπ' hS hS' H d d' h.invariant h.invariant'
    h.one_le h.one_le' h.nonneg (fun _ _ _ hp => h.indexOneTrajectories_value d hp)
    (fun _ _ _ hp => h.indexOneTrajectories_value' d' hp)
    (fun _ _ _ hp => (h.indexZeroSolutions_value d d' hp).le)
    (h.isIndexOneSolution_rep_iff d d') h.kernel_eq_zero h.two_le_of_reducible
    h.one_le_of_reducible
    (fun p hp hpi q hq hqi w hw => (h.hasIndexOne_iff p hp hpi q hq hqi w hw).2)
    (fun p hp hpi q hq hqi w hw => (h.hasIndexOne_iff' p hp hpi q hq hqi w hw).2)
    (fun a b g hg L hL A hA hdec huni => by
      obtain ⟨K₂, hK₂, hD⟩ := exists_isSliceData_homotopy H
      exact eventually_eq_of_indexZero H d d' h.invariant' h.nonneg h.kernel_eq_zero hK₂ hD
        (fun hα hαi hβ hβi hL' hk => exists_hasTestAdjoint_of_isRegular H hM
          hπ hπ' hreg hD hα hαi hβ hβi hL'
          hk)
        a b
        (fun p hp => (h.indexZeroSolutions_value d d' hp).le) g hg L hL A hA hdec huni)
    (fun _ _ _ hA => (hasMovingSwitchTheory_homotopy H hπ hπ').existsUnique_isSolutionSign hM hπ
      hπ' hreg d d' hA)
    hhalf

end FarTopology.InstantonClosed

end
