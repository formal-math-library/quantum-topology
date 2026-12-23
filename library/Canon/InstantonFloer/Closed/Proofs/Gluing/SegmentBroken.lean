/-
The half-lines at the broken exceptional solutions of a segment from small sections and phases.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionPoints
import Canon.InstantonFloer.Closed.Proofs.Gluing.DistinctClasses
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionHalfLine

/-!
# The half-lines at broken exceptional solutions at fixed frames

Along a contraction at fixed frames small decaying sections at slowly moving parameters correct
the spliced paths of a broken exceptional solution to glued points.  If at such points the phase
on the moved window directs the curves by one sign and singles out points, these are a half-line
as asked for in `exists_brokenHalfLines`, which gives the broken half-lines of a contraction with
their continuity, injectivity, escape, separation and parameters.

* `FarTopology.InstantonClosed.exists_segmentHalfLine_before`,
  `FarTopology.InstantonClosed.exists_segmentHalfLine_after`: the half-lines.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → OrientedFrame o} {R₀ : ℝ} {d : OrientationData P π}
  {a b z : IrreducibleCriticalClass P π}
  (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : ℝ × M => e.transition (F p.1) p.2 i j)
  (hFT : ∀ t, R₀ ≤ |t| → F t = e) {δ₀ : ℝ} (hshift : IsShift P π δ₀)
  {G : parametrisedModuli H K T c (fun _ => F) d a z → ℝ →
    parametrisedModuli H K T c (fun _ => F) d a z}
  {σ : ℤ} {δ τ₁ : ℝ} {v : ℝ → PairPath M} {ρ l : ℝ → ℝ}

include hF hFT hshift

/-- **The half-line before**: a trajectory, then an exceptional solution. -/
theorem exists_segmentHalfLine_before {x : ℝ × (ℝ → Form M)} {A : ℝ → Form M}
    {h g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hx₁ : x.1 ∈ Ioo (0 : ℝ) 1)
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep b)
      (gaugeTransform e g (d.rep z)) x.2)
    (hA : (A, h) ∈ indexOneTrajectories d a b)
    (hδ : 0 < δ) (hl : ∀ τ, τ₁ ≤ τ → |l τ - x.1| ≤ ρ τ) (hlc : ContinuousOn l (Ici τ₁))
    (hρ : Tendsto ρ atTop (𝓝 0)) (hρK : ∃ C, ∀ τ, τ₁ ≤ τ → ρ τ ≤ C)
    (hsol : ∀ τ, τ₁ ≤ τ → v τ ∈ sections e ∧ ∀ t i y,
      deriv (fun s => preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (F r) h (x.2 r)) τ (s + τ) i y) t -
        pathField e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) i y +
        (pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) (v τ) t).2 i y -
        (pathRemainder e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) (v τ t)).2 i y = 0)
    (hline : ∀ τ, τ₁ ≤ τ → ∃ (μ : ℝ) (k : PairPath M), k ∈ sections e ∧ (μ ≠ 0 ∨ k ≠ 0) ∧
      pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) k +
          timeBracket (fun t => (v τ t).1) k +
        μ • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
          (fun t => preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) = 0 ∧
      ∀ ν, ∀ w ∈ sections e,
        pathLinearization e F (contractionGradient H K T c (l τ))
            (fun t => preglue (gaugeTransform e h (d.rep b)) A
                (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) w +
            timeBracket (fun t => (v τ t).1) w +
          ν • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
            (fun t => preglue (gaugeTransform e h (d.rep b)) A
                (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) = 0 →
          ∃ s : ℝ, ν = s * μ ∧ w = s • k)
    (hv : ∀ τ, τ₁ ≤ τ → ∀ t y, ‖(v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧ ‖(v τ t).2 i y‖ ≤ ρ τ ∧
        ∀ k, ‖e.deriv k ((v τ t).2 i) y‖ ≤ ρ τ)
    (hd : ∀ τ, τ₁ ≤ τ → ∀ τ' ∈ Icc τ (τ + 1), ∀ t y,
      ‖(v τ t).1 y - (v τ' t).1 y‖ ≤ ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 y - e.deriv i (v τ' t).1 y‖ ≤
          ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
        ‖(v τ t).2 i y - (v τ' t).2 i y‖ ≤ ρ τ * |τ - τ'| ∧
        ∀ k, ‖e.deriv k ((v τ t).2 i) y - e.deriv k ((v τ' t).2 i) y‖ ≤ ρ τ * |τ - τ'|)
    (hphase : ∀ (τ₂ : ℝ) (E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z)
      (Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (u : ℝ → ℝ → M → ℍ[ℝ]),
      τ₁ ≤ τ₂ → ContinuousOn E (Ici τ₂) → (∀ τ, τ₂ ≤ τ → (E τ).1.1 = l τ) →
      (∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) i y) →
      (∀ τ, τ₂ ≤ τ → ∀ t y i, (E τ).1.2 (t, y) i = gaugeTransform (F t) (u τ t)
        (preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) i y) →
      (∀ τ, τ₂ ≤ τ → IsSmoothFamily (fun t => (v τ t).1) ∧ (∀ t y, ((v τ t).1 y).re = 0) ∧
        IsSmoothFamily (u τ) ∧ (∀ t, u τ t ∈ gaugeGroup M) ∧
        (∀ t y, HasDerivAt (fun r => u τ r y) (-(v τ t).1 y * u τ t y) t) ∧
        (∀ y, Tendsto (fun t => u τ t y) atBot (𝓝 1)) ∧
        ∀ i y, Tendsto (fun t => e.deriv i (u τ t) y) atBot (𝓝 0)) →
      (∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε) →
      ∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₃ : ℝ), τ₂ ≤ τ₃ → ContDiff ℝ ∞ χ →
      (∀ s, 0 ≤ χ s) → (∀ s, R < |s| → χ s = 0) →
      0 < ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s)) →
      (∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2) →
      (∀ τ, τ₃ ≤ τ → ∀ t, R₀ ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) →
      ((∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ,
          neckPhase e χ (-2) V τ (E τ).1.2 < neckPhase e χ (-2) V τ (E τ').1.2) →
        ∀ᶠ τ in atTop, ∃ q,
          HasDerivAt (fun r => neckPhase e χ (-2) V τ (G (E τ) r).1.2) q 0 ∧
          (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)) ∧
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
          neckPhase e χ (-2) V τ (w n).1.2 = neckPhase e χ (-2) V τ (E τ).1.2 → w n = E τ) :
    ∃ (E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z) (Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ]))
      (φ : ℝ → parametrisedModuli H K T c (fun _ => F) d a z → ℝ) (τ₀ : ℝ) (A' : ℝ → Form M)
      (h : M → ℍ[ℝ]),
      (A', h) ∈ indexOneTrajectories d a b ∧ translationOrbit A' = translationOrbit A ∧
      ContinuousOn E (Ici τ₀) ∧
      (∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e h (d.rep b)) A'
        (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) i y) ∧
      (∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε) ∧
      Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1) ∧
      (∃ η > 0, ∃ τ₂, ∀ τ, τ₂ ≤ τ → ∀ τ', τ < τ' → τ' ≤ τ + η → E τ ≠ E τ') ∧
      (∀ (v : ℕ → parametrisedModuli H K T c (fun _ => F) d a z) (S S' : ℕ → ℝ) (r : ℝ),
        Tendsto (fun n => (v n).1.1) atTop (𝓝 x.1) → Tendsto S atTop atTop →
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ q, ‖(v n).1.2 q - Q (S n) q‖ ≤ ε) →
        Tendsto S' atTop atTop →
        (∀ j k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv k
          (formVelocity^[j] (fun t i y => (v n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv k (formVelocity^[j] (fun q => preglue (gaugeTransform e h (d.rep b))
              (fun q => A' (q + r)) (fun q => gaugeTransform (F q) h (x.2 q))
              (S' n) (q + S' n)) t i) y‖ ≤ ε) →
        ∀ τ, ∀ᶠ n in atTop, v n ∈ E '' Ioi τ) ∧
      (∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ, φ τ (E τ) < φ τ (E τ')) ∧
      ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => φ τ (G (E τ) r)) q 0 ∧
        (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0) := by
  obtain ⟨τ₂, L₀, E, Q, B, u, hτ₂, hEc, hEl, hB, hQ, hQ', hE, hu, hγ, hγc, hBs, hBc, hBA, hEQ,
    hl', hw⟩ :=
    exists_contractionPoints_before hF hFT hg hx₁ hx hA hδ hl hlc hρ hρK hsol hline hv hd
  exact exists_contractionHalfLine_before_of_points (fun _ => hFT)
    (ne_of_mem_indexOneTrajectories d hshift hA) hA hδ hEc hQ hQ' hE hu hγ hρ hγc hBs hBc hBA hEQ
    hl' hw (hphase τ₂ E Q u hτ₂ hEc hEl hQ (fun τ hτ t y i => hB τ t ▸ hE τ hτ t y i) hu hEQ)

/-- **The half-line after**: an exceptional solution, then a trajectory. -/
theorem exists_segmentHalfLine_after {x : ℝ × (ℝ → Form M)} {A : ℝ → Form M}
    {h g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hx₁ : x.1 ∈ Ioo (0 : ℝ) 1)
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2)
    (hA : (A, h) ∈ indexOneTrajectories d b z)
    (hδ : 0 < δ) (hl : ∀ τ, τ₁ ≤ τ → |l τ - x.1| ≤ ρ τ) (hlc : ContinuousOn l (Ici τ₁))
    (hρ : Tendsto ρ atTop (𝓝 0)) (hρK : ∃ C, ∀ τ, τ₁ ≤ τ → ρ τ ≤ C)
    (hsol : ∀ τ, τ₁ ≤ τ → v τ ∈ sections e ∧ ∀ t i y,
      deriv (fun s => preglue (gaugeTransform e g (d.rep b)) x.2
          (fun r => gaugeTransform e g (A r)) τ (s - τ) i y) t -
        pathField e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ)) i y +
        (pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ)) (v τ) t).2 i y -
        (pathRemainder e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ)) (v τ t)).2 i y = 0)
    (hline : ∀ τ, τ₁ ≤ τ → ∃ (μ : ℝ) (k : PairPath M), k ∈ sections e ∧ (μ ≠ 0 ∨ k ≠ 0) ∧
      pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) k +
          timeBracket (fun t => (v τ t).1) k +
        μ • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
          (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) = 0 ∧
      ∀ ν, ∀ w ∈ sections e,
        pathLinearization e F (contractionGradient H K T c (l τ))
            (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
                (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) w +
            timeBracket (fun t => (v τ t).1) w +
          ν • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
            (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
                (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) = 0 →
          ∃ s : ℝ, ν = s * μ ∧ w = s • k)
    (hv : ∀ τ, τ₁ ≤ τ → ∀ t y, ‖(v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧ ‖(v τ t).2 i y‖ ≤ ρ τ ∧
        ∀ k, ‖e.deriv k ((v τ t).2 i) y‖ ≤ ρ τ)
    (hd : ∀ τ, τ₁ ≤ τ → ∀ τ' ∈ Icc τ (τ + 1), ∀ t y,
      ‖(v τ t).1 y - (v τ' t).1 y‖ ≤ ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 y - e.deriv i (v τ' t).1 y‖ ≤
          ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
        ‖(v τ t).2 i y - (v τ' t).2 i y‖ ≤ ρ τ * |τ - τ'| ∧
        ∀ k, ‖e.deriv k ((v τ t).2 i) y - e.deriv k ((v τ' t).2 i) y‖ ≤ ρ τ * |τ - τ'|)
    (hphase : ∀ (τ₂ : ℝ) (E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z)
      (Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (u : ℝ → ℝ → M → ℍ[ℝ]),
      τ₁ ≤ τ₂ → ContinuousOn E (Ici τ₂) → (∀ τ, τ₂ ≤ τ → (E τ).1.1 = l τ) →
      (∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e g (d.rep b)) x.2
          (fun r => gaugeTransform e g (A r)) τ (t - τ) i y) →
      (∀ τ, τ₂ ≤ τ → ∀ t y i, (E τ).1.2 (t, y) i = gaugeTransform (F t) (u τ t)
        (preglue (gaugeTransform e g (d.rep b)) x.2
          (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) i y) →
      (∀ τ, τ₂ ≤ τ → IsSmoothFamily (fun t => (v τ t).1) ∧ (∀ t y, ((v τ t).1 y).re = 0) ∧
        IsSmoothFamily (u τ) ∧ (∀ t, u τ t ∈ gaugeGroup M) ∧
        (∀ t y, HasDerivAt (fun r => u τ r y) (-(v τ t).1 y * u τ t y) t) ∧
        (∀ y, Tendsto (fun t => u τ t y) atBot (𝓝 1)) ∧
        ∀ i y, Tendsto (fun t => e.deriv i (u τ t) y) atBot (𝓝 0)) →
      (∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε) →
      ∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₃ : ℝ), τ₂ ≤ τ₃ → ContDiff ℝ ∞ χ →
      (∀ s, 0 ≤ χ s) → (∀ s, R < |s| → χ s = 0) →
      0 < ∫ s, χ s * l2Inner e (vectorField P π (gaugeTransform e g (A s)))
        (vectorField P π (gaugeTransform e g (A s))) →
      (∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2) →
      (∀ τ, τ₃ ≤ τ → ∀ t, R₀ ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) →
      ((∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ,
          neckPhase e χ 2 V τ (E τ).1.2 < neckPhase e χ 2 V τ (E τ').1.2) →
        ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => neckPhase e χ 2 V τ (G (E τ) r).1.2) q 0 ∧
          (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)) ∧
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
          neckPhase e χ 2 V τ (w n).1.2 = neckPhase e χ 2 V τ (E τ).1.2 → w n = E τ) :
    ∃ (E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z) (Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ]))
      (φ : ℝ → parametrisedModuli H K T c (fun _ => F) d a z → ℝ) (τ₀ : ℝ) (A' : ℝ → Form M)
      (h g : M → ℍ[ℝ]),
      (A', h) ∈ indexOneTrajectories d b z ∧ translationOrbit A' = translationOrbit A ∧
      g ∈ gaugeGroup M ∧
      IsPathSolution e F (contractionGradient H K T c x.1) (d.rep a)
        (gaugeTransform e g (d.rep b)) x.2 ∧
      ContinuousOn E (Ici τ₀) ∧
      (∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e g (d.rep b)) x.2
        (fun r => gaugeTransform e g (A' r)) τ (t - τ) i y) ∧
      (∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε) ∧
      Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1) ∧
      (∃ η > 0, ∃ τ₂, ∀ τ, τ₂ ≤ τ → ∀ τ', τ < τ' → τ' ≤ τ + η → E τ ≠ E τ') ∧
      (∀ (v : ℕ → parametrisedModuli H K T c (fun _ => F) d a z) (S S' : ℕ → ℝ) (r : ℝ),
        Tendsto (fun n => (v n).1.1) atTop (𝓝 x.1) → Tendsto S atTop atTop →
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ q, ‖(v n).1.2 q - Q (S n) q‖ ≤ ε) →
        Tendsto S' atTop atTop →
        (∀ j k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv k
          (formVelocity^[j] (fun t i y => (v n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv k (formVelocity^[j] (fun q => preglue (gaugeTransform e g (d.rep b))
              x.2 (fun q => gaugeTransform e g (A' (q + r))) (S' n) (q - S' n)) t i) y‖ ≤ ε) →
        ∀ τ, ∀ᶠ n in atTop, v n ∈ E '' Ioi τ) ∧
      (∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ, φ τ (E τ) < φ τ (E τ')) ∧
      ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => φ τ (G (E τ) r)) q 0 ∧
        (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0) := by
  obtain ⟨τ₂, L₀, E, Q, B, u, hτ₂, hEc, hEl, hB, hQ, hQ', hE, hu, hγ, hγc, hBs, hBc, hBA, hEQ,
    hl', hw⟩ :=
    exists_contractionPoints_after hF hFT hg hx₁ hx hA hδ hl hlc hρ hρK hsol hline hv hd
  exact exists_contractionHalfLine_after_of_points (fun _ => hFT)
    (ne_of_mem_indexOneTrajectories d hshift hA) hA hg hx hδ hEc hQ hQ' hE hu hγ hρ hγc hBs hBc
    hBA hEQ hl' hw (hphase τ₂ E Q u hτ₂ hEc hEl hQ (fun τ hτ t y i => hB τ t ▸ hE τ hτ t y i) hu
      hEQ)

end FarTopology.InstantonClosed

end
