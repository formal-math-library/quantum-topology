/-
The phase clause of the half-lines at broken exceptional solutions of a segment.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentSurjective

/-!
# The phases along glued points of a contraction

Near the spliced paths of a trajectory and an exceptional solution the gauge action is bounded
below, so where the adjoint equation is solved up to the test path of the moved window the phase
singles out points.  With the sign of the derivative of the phase along the curves this is what
`exists_segmentHalfLine_before` and `exists_segmentHalfLine_after` ask of glued points.

* `FarTopology.InstantonClosed.exists_segmentPhases_before`,
  `FarTopology.InstantonClosed.exists_segmentPhases_after`: the clauses on the phase.
-/

open Set MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T R₀ : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → OrientedFrame o} {d : OrientationData P π} {a b z : IrreducibleCriticalClass P π}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  (hT : 1 ≤ T) {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ)
  (hc : ∀ r t i, c r t i = (σ (r, t)).1 i) (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
  (hD : ∀ r ∈ Icc (0 : ℝ) 1, IsSliceData e F (contractionGradient H K T c r) K₁)
  (hdec : ∀ u : ℕ → parametrisedModuli H K T c (fun _ => F) d a z, ∀ r₀ ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w
        (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))))
  {G : parametrisedModuli H K T c (fun _ => F) d a z → ℝ →
    parametrisedModuli H K T c (fun _ => F) d a z}
  {s : ℤ} {E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z}
  {Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {τ₂ : ℝ} {x : ℝ × (ℝ → Form M)} {A : ℝ → Form M}
  {h g : M → ℍ[ℝ]} (hx₁ : x.1 ∈ Ioo (0 : ℝ) 1)
  (hl : Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1))
  (hEQ : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε)

include hF hT hσ hc hσout hFe hK₁ hD hdec hx₁ hl hEQ

/-- **The phases before**: a trajectory, then an exceptional solution. -/
theorem exists_segmentPhases_before (hA : (A, h) ∈ indexOneTrajectories d a b)
    (hg : g ∈ gaugeGroup M)
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep b)
      (gaugeTransform e g (d.rep z)) x.2)
    (hQ : ∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e h (d.rep b)) A
      (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) i y)
    (hsign : ∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₃ : ℝ), τ₂ ≤ τ₃ → ContDiff ℝ ∞ χ →
      (∀ t, 0 ≤ χ t) → (∀ t, R < |t| → χ t = 0) →
      0 < ∫ t, χ t * l2Inner e (vectorField P π (A t)) (vectorField P π (A t)) →
      (∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2) →
      (∀ τ, τ₃ ≤ τ → ∀ t, R₀ ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) →
      (∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ,
          neckPhase e χ (-2) V τ (E τ).1.2 < neckPhase e χ (-2) V τ (E τ').1.2) →
        ∀ᶠ τ in atTop, ∃ q,
          HasDerivAt (fun r => neckPhase e χ (-2) V τ (G (E τ) r).1.2) q 0 ∧
          (s = 1 ∧ 0 < q ∨ s = -1 ∧ q < 0))
    (hadj : ∀ (χ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ χ → (∀ t, 0 ≤ χ t) → (∀ t, R < |t| → χ t = 0) →
      0 < ∫ t, χ t * l2Inner e (vectorField P π (A t)) (vectorField P π (A t)) →
      ∃ c₀ ≥ 0, ∀ᶠ τ in atTop, ∀ v : ℝ → formFields e,
        (∀ t, (toPair (v t : PairFields e)).2 = -(parameterColumn e (fun _ => F)
          (contractionGradient H K T c) (E τ).1.1 (pathForm (E τ).1.2) t).2) →
        let hE := isConnection_pathForm_of_mem_parametrisedModuli (E τ).2
        let hl := hD _ (Ioo_subset_Icc_self (E τ).2.1)
        HasColumnAdjoint hl hE
          (fun t => χ (t - (-2) * τ) • scaleForms e (density hl t) (moverField hl t (hE t)))
          v (-(T + 2)) (T + 2) c₀) :
    ∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₃ : ℝ), τ₂ ≤ τ₃ → ContDiff ℝ ∞ χ →
      (∀ t, 0 ≤ χ t) → (∀ t, R < |t| → χ t = 0) →
      0 < ∫ t, χ t * l2Inner e (vectorField P π (A t)) (vectorField P π (A t)) →
      (∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2) →
      (∀ τ, τ₃ ≤ τ → ∀ t, R₀ ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) →
      ((∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ,
          neckPhase e χ (-2) V τ (E τ).1.2 < neckPhase e χ (-2) V τ (E τ').1.2) →
        ∀ᶠ τ in atTop, ∃ q,
          HasDerivAt (fun r => neckPhase e χ (-2) V τ (G (E τ) r).1.2) q 0 ∧
          (s = 1 ∧ 0 < q ∨ s = -1 ∧ q < 0)) ∧
      ∀ (w : ℕ → parametrisedModuli H K T c (fun _ => F) d a z) (S S' : ℕ → ℝ) (r : ℝ),
        Tendsto (fun n => (w n).1.1) atTop (𝓝 x.1) → Tendsto S atTop atTop →
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ q, ‖(w n).1.2 q - Q (S n) q‖ ≤ ε) →
        Tendsto S' atTop atTop →
        (∀ j k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv k
          (formVelocity^[j] (fun t i y => (w n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv k (formVelocity^[j] (fun q => preglue (gaugeTransform e h (d.rep b))
              (fun q => A (q + r)) (fun q => gaugeTransform (F q) h (x.2 q))
              (S' n) (q + S' n)) t i) y‖ ≤ ε) →
        ∃ ε₀ > 0, ∀ᶠ n in atTop, ∀ τ, τ₃ ≤ τ → |τ - S n| ≤ 1 →
          (∀ q, ‖(w n).1.2 q - (E τ).1.2 q‖ ≤ ε₀) →
          neckPhase e χ (-2) V τ (w n).1.2 = neckPhase e χ (-2) V τ (E τ).1.2 → w n = E τ := by
  intro χ R V τ₃ hτ₃ hχ hχ0 hχs hpos hV hVE
  refine ⟨hsign χ R V τ₃ hτ₃ hχ hχ0 hχs hpos hV hVE, fun w S _ _ hw hS hwQ _ _ => ?_⟩
  obtain ⟨hgauge, hQb⟩ := exists_bounds_spliced_before hF hσ hc hσout hFe hA hg hx hQ
  exact exists_eq_of_phases_contraction hF hT hσ hc hσout hFe hK₁ hD hdec hx₁ hgauge hQb hEQ hl
    hχ.continuous hχs (by norm_num) hV hVE (hadj χ R hχ hχ0 hχs hpos) hw hS hwQ

/-- **The phases after**: an exceptional solution, then a trajectory. -/
theorem exists_segmentPhases_after (hA : (A, h) ∈ indexOneTrajectories d b z)
    (hg : g ∈ gaugeGroup M)
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2)
    (hQ : ∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e g (d.rep b)) x.2
      (fun r => gaugeTransform e g (A r)) τ (t - τ) i y)
    (hsign : ∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₃ : ℝ), τ₂ ≤ τ₃ → ContDiff ℝ ∞ χ →
      (∀ t, 0 ≤ χ t) → (∀ t, R < |t| → χ t = 0) →
      0 < ∫ t, χ t * l2Inner e (vectorField P π (gaugeTransform e g (A t)))
        (vectorField P π (gaugeTransform e g (A t))) →
      (∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2) →
      (∀ τ, τ₃ ≤ τ → ∀ t, R₀ ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) →
      (∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ,
          neckPhase e χ 2 V τ (E τ).1.2 < neckPhase e χ 2 V τ (E τ').1.2) →
        ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => neckPhase e χ 2 V τ (G (E τ) r).1.2) q 0 ∧
          (s = 1 ∧ 0 < q ∨ s = -1 ∧ q < 0))
    (hadj : ∀ (χ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ χ → (∀ t, 0 ≤ χ t) → (∀ t, R < |t| → χ t = 0) →
      0 < ∫ t, χ t * l2Inner e (vectorField P π (gaugeTransform e g (A t)))
        (vectorField P π (gaugeTransform e g (A t))) →
      ∃ c₀ ≥ 0, ∀ᶠ τ in atTop, ∀ v : ℝ → formFields e,
        (∀ t, (toPair (v t : PairFields e)).2 = -(parameterColumn e (fun _ => F)
          (contractionGradient H K T c) (E τ).1.1 (pathForm (E τ).1.2) t).2) →
        let hE := isConnection_pathForm_of_mem_parametrisedModuli (E τ).2
        let hl := hD _ (Ioo_subset_Icc_self (E τ).2.1)
        HasColumnAdjoint hl hE
          (fun t => χ (t - 2 * τ) • scaleForms e (density hl t) (moverField hl t (hE t)))
          v (-(T + 2)) (T + 2) c₀) :
    ∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₃ : ℝ), τ₂ ≤ τ₃ → ContDiff ℝ ∞ χ →
      (∀ t, 0 ≤ χ t) → (∀ t, R < |t| → χ t = 0) →
      0 < ∫ t, χ t * l2Inner e (vectorField P π (gaugeTransform e g (A t)))
        (vectorField P π (gaugeTransform e g (A t))) →
      (∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2) →
      (∀ τ, τ₃ ≤ τ → ∀ t, R₀ ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) →
      ((∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ,
          neckPhase e χ 2 V τ (E τ).1.2 < neckPhase e χ 2 V τ (E τ').1.2) →
        ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => neckPhase e χ 2 V τ (G (E τ) r).1.2) q 0 ∧
          (s = 1 ∧ 0 < q ∨ s = -1 ∧ q < 0)) ∧
      ∀ (w : ℕ → parametrisedModuli H K T c (fun _ => F) d a z) (S S' : ℕ → ℝ) (r : ℝ),
        Tendsto (fun n => (w n).1.1) atTop (𝓝 x.1) → Tendsto S atTop atTop →
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ q, ‖(w n).1.2 q - Q (S n) q‖ ≤ ε) →
        Tendsto S' atTop atTop →
        (∀ j k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv k
          (formVelocity^[j] (fun t i y => (w n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv k (formVelocity^[j] (fun q => preglue (gaugeTransform e g (d.rep b))
              x.2 (fun q => gaugeTransform e g (A (q + r))) (S' n) (q - S' n)) t i) y‖ ≤ ε) →
        ∃ ε₀ > 0, ∀ᶠ n in atTop, ∀ τ, τ₃ ≤ τ → |τ - S n| ≤ 1 →
          (∀ q, ‖(w n).1.2 q - (E τ).1.2 q‖ ≤ ε₀) →
          neckPhase e χ 2 V τ (w n).1.2 = neckPhase e χ 2 V τ (E τ).1.2 → w n = E τ := by
  intro χ R V τ₃ hτ₃ hχ hχ0 hχs hpos hV hVE
  refine ⟨hsign χ R V τ₃ hτ₃ hχ hχ0 hχs hpos hV hVE, fun w S _ _ hw hS hwQ _ _ => ?_⟩
  obtain ⟨hgauge, hQb⟩ := exists_bounds_spliced_after hF hσ hc hσout hFe hA hg hx hQ
  exact exists_eq_of_phases_contraction hF hT hσ hc hσout hFe hK₁ hD hdec hx₁ hgauge hQb hEQ hl
    hχ.continuous hχs (by norm_num) hV hVE (hadj χ R hχ hχ0 hχs hpos) hw hS hwQ

end FarTopology.InstantonClosed

end
