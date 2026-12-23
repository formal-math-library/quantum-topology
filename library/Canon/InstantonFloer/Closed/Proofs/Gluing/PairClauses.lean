/-
The clauses asked of the half-line at a broken pair.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairPhases
import Canon.InstantonFloer.Closed.Proofs.Grading.DifferentialSquare

/-!
# The clauses at a broken pair

Trajectories of index two near the paths spliced from a broken pair give, normalised, the
half-line at the pair and, on windows about the times `0` and `2 T`, the phases of the velocity
along it: all that `differential_comp_differential_of_phases` asks of a broken pair, given that
their translates contain what comes near the pair and the sign of the determinant of the phases.

## Main results

* `FarTopology.InstantonClosed.exists_pairClauses_of_trajectories`: the clauses.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **The clauses at a broken pair.**  Let `A` be the first piece, normalised, `B` the second and
`Z T` trajectories of index two as in `exists_pairHalfLine`.  Let the determinant of the two
phases have the sign `σ * τ'` on positive tangents along every half-line which is a translate of
`Z` by small times and has on the windows velocities near those of the pieces.  Then the pair has
a half-line with phases as `differential_comp_differential_of_phases` asks. -/
theorem exists_pairClauses_of_trajectories (d : OrientationData P π)
    {a c : IrreducibleCriticalClass P π} {η : ℝ} (hη : 0 < η) (p : brokenPairs d a c)
    (hne : p.1.1 ≠ c) {A B : ℝ → Form M} {h k' : M → ℍ[ℝ]}
    (hA : (A, h) ∈ indexOneTrajectories d a p.1.1) (hAO : translationOrbit A = p.1.2.1)
    (hA0 : perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (A 0) = η)
    (hB : (B, k') ∈ indexOneTrajectories d p.1.1 c) (hBO : translationOrbit B = p.1.2.2)
    {T₁ : ℝ} {Z P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {g : ℝ → M → ℍ[ℝ]}
    (hZ : ContinuousOn Z (Ici T₁)) (hg : ∀ T, T₁ ≤ T → g T ∈ gaugeGroup M)
    (hindex : ∀ T, T₁ ≤ T →
      IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e (g T) (d.rep c)) (pathForm (Z T)))
    (hdrop : ∀ T, T₁ ≤ T → η < perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P π (gaugeTransform e (g T) (d.rep c)))
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform e h (B s)) T (t - T) i x)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖Z T z - P₀ T z‖ ≤ ε)
    (hslow : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ z,
      ‖(Z (T + Δ) z - P₀ (T + Δ) z) - (Z T z - P₀ T z)‖ ≤ ε * Δ)
    (hbound : ∀ T₀ ∈ Ici T₁, ∀ t, ∃ V : ℝ, ∀ᶠ T in 𝓝[Ici T₁] T₀, ∀ i y,
      ‖vectorField P π (pathForm (Z T) t) i y‖ ≤ V)
    (hvel : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
      ‖vectorField P π (pathForm (Z T) t) i y - vectorField P π (A t) i y‖ ≤ ε)
    (hvel' : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
      ‖vectorField P π (pathForm (Z T) (2 * T + t)) i y -
        vectorField P π (gaugeTransform e h (B t)) i y‖ ≤ ε)
    (hsurj : ∀ (u : ℕ → trajectoryModuli d η a c) (B' : ℕ → ℝ → Form M) (S : ℕ → ℝ) (r : ℝ),
      Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = B' n t i x) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖(u n).1 z - P₀ (S n / 2 + -(r / 2)) z‖ ≤ ε) →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (B' n) t i) x - e.iteratedDeriv w
          (formVelocity^[j] (fun s => preglue (gaugeTransform e h (d.rep p.1.1)) A
            (fun t => gaugeTransform e h (B (t + r))) (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
      ∀ T, ∀ᶠ n in atTop, ∃ R, T < R ∧ ∃ s, (u n).1 = timeTranslate s (Z R))
    {σ τ' : ℤ}
    (hsign : ∀ (E : ℝ → trajectoryModuli d η a c) (τ : ℝ → ℝ) (ρ : ℝ → ℝ) (R : ℝ),
      (∀ T, T₁ ≤ T → (E T).1 = timeTranslate (τ T) (Z T)) → Tendsto τ atTop (𝓝 0) →
      Continuous ρ → (∀ s, R < |s| → ρ s = 0) →
      0 < (∫ s, ρ s * l2Inner e (velocity A s).2 (velocity A s).2) →
      0 < (∫ s, ρ s * l2Inner e (velocity (fun r => gaugeTransform e h (B r)) s).2
        (velocity (fun r => gaugeTransform e h (B r)) s).2) →
      (∀ T i, Continuous fun q : ℝ × M => (velocity (pathForm (E T).1) q.1).2 i q.2) →
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
        ‖(velocity (pathForm (E T).1) (0 + s)).2 i x - (velocity A s).2 i x‖ ≤ ε ∧
          ‖(velocity (pathForm (E T).1) (2 * T + s)).2 i x -
            (velocity (fun r => gaugeTransform e h (B r)) s).2 i x‖ ≤ ε) →
      ∀ᶠ T in atTop, ∀ u, IsPositiveTangent d a c (E T).1 u →
        0 < ((σ * τ' : ℤ) : ℝ) *
          ((∫ s, ρ s * l2Inner e (velocity (pathForm (E T).1) (2 * T + s)).2
              (velocity (pathForm (E T).1) (2 * T + s)).2) *
              (∫ s, ρ s * l2Inner e (u (0 + s)).2 (velocity (pathForm (E T).1) (0 + s)).2) -
            (∫ s, ρ s * l2Inner e (velocity (pathForm (E T).1) (0 + s)).2
              (velocity (pathForm (E T).1) (0 + s)).2) *
              (∫ s, ρ s * l2Inner e (u (2 * T + s)).2
                (velocity (pathForm (E T).1) (2 * T + s)).2))) :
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
        0 < ((σ * τ' : ℤ) : ℝ) *
          ((∫ s, ρ s * l2Inner e (v T (tb T + s)).2 (V T (tb T + s))) *
              (∫ s, ρ s * l2Inner e (u (ta T + s)).2 (V T (ta T + s))) -
            (∫ s, ρ s * l2Inner e (v T (ta T + s)).2 (V T (ta T + s))) *
              (∫ s, ρ s * l2Inner e (u (tb T + s)).2 (V T (tb T + s)))) := by
  have hβ : IsConnection (gaugeTransform e h (d.rep p.1.1)) :=
    isConnection_gaugeTransform e hA.1 (isConnection_rep d p.1.1)
  have hend : IsConnection (gaugeTransform e k' (d.rep c)) :=
    isConnection_gaugeTransform e hB.1 (isConnection_rep d c)
  have hAflow : InstantonFloer.Closed.IsFlowLine P π (d.rep a)
    (gaugeTransform e h (d.rep p.1.1)) A := hA.2.1
  have hAne : d.rep a ≠ gaugeTransform e h (d.rep p.1.1) := fun heq => by
    have := perturbedChernSimons_lt_of_ne_left hAflow (isConnection_rep d a) hβ ⟨0, fun h0 => by
      rw [h0, sub_self] at hA0
      linarith⟩
    rw [← heq] at this
    exact lt_irrefl _ this
  have hL : InstantonFloer.Closed.IsFlowLine P π (gaugeTransform e h (d.rep p.1.1))
      (gaugeTransform e h (gaugeTransform e k' (d.rep c))) fun s => gaugeTransform e h (B s) :=
    isFlowLine_gaugeTransform hA.1 (isConnection_rep d p.1.1) hend hB.2.1
  have hLne : gaugeTransform e h (d.rep p.1.1) ≠
      gaugeTransform e h (gaugeTransform e k' (d.rep c)) := fun heq => by
    rw [← gaugeTransform_mul e hB.1 hA.1] at heq
    exact hne (eq_of_gauge_reps_eq d hA.1 (mul_mem_gaugeGroup hB.1 hA.1) heq)
  obtain ⟨E, τ, T₀, hE, hτ, hτs, hEc, hEi, hlimA, hlimB, hseq⟩ := exists_pairHalfLine d hη p hne
    hA hAO hA0 hB hBO hZ hg hindex hdrop hP hEP hslow hbound hvel hvel' hsurj
  have hEflow : ∀ T, ∃ α β, InstantonFloer.Closed.IsFlowLine P π α β (pathForm (E T).1) := by
    intro T
    obtain ⟨B₁, g₁, -, hB₁, -, hFB⟩ := (E T).2
    refine ⟨_, _, show InstantonFloer.Closed.IsFlowLine P π (d.rep a)
      (gaugeTransform e g₁ (d.rep c)) (pathForm (E T).1) from ?_⟩
    rw [show pathForm (E T).1 = B₁ from funext fun t => funext fun i => funext fun x =>
      hFB t x i]
    exact hB₁.1
  obtain ⟨ρ, R, hρ, hρs, hposA, hposL, hV, horth, hnear, hprod, hlate, hearly⟩ :=
    exists_pairPhases hAflow hAne hL hLne (fun T hT => ⟨_, (hindex T hT).1⟩) hP hslow hvel hvel'
      hτ hτs (E := fun T => (E T).1) hE hEflow
  exact ⟨E, T₀, A, B, h, k', ρ, R, fun T t => (velocity (pathForm (E T).1) t).2,
    fun T => velocity (pathForm (E T).1), fun _ => 0, fun T => 2 * T, hA, hAO, hB, hBO, hEc, hEi,
    hlimA, hlimB, hseq, hρ, hρs, hV, .of_forall fun T t _ s _ => horth T (t + s), hprod, hlate,
    hearly, hsign E τ ρ R hE hτ hρ hρs hposA hposL hV hnear⟩

end FarTopology.InstantonClosed

end
