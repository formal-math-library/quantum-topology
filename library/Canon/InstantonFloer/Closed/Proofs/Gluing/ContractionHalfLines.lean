/-
The broken half-lines of one moduli space of a regular contraction at fixed frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionSliceData
import Canon.InstantonFloer.Closed.Proofs.Gluing.FiniteIndexOne
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentBroken
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentEnds
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentHalfLineData
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPhases
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentSplits
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionEndLines

/-!
# The broken half-lines along a regular segment

Along a regular contraction at fixed frames, whose values are at least minus one and nowhere
negative where it rests, let a trajectory of index one and an exceptional solution glue to
half-lines of points along which the phase directs curves by the product of the two signs and
whose adjoint equations are solved up to the column of the parameter.  Then the moduli space has
the broken half-lines, the phases and the solutions far out on them.

## Main results

* `FarTopology.InstantonClosed.exists_brokenHalfLines_segment`: the half-lines from glued ones.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {F : ℝ → OrientedFrame o} {T : ℝ}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π) {δ : ℝ}
  (hδ : IsShift P π δ) {f : Form M → ℝ} (hT : 1 ≤ T) (hF : IsSmoothFramePath e F)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ)
  (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0)
  (hreg : IsRegularContraction H K T (fun r t => (σ (r, t)).1) fun _ => F)
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => σ (s, t)) r = 0)
  (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) p q w →
      -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hnonneg : ∀ r ∈ Icc (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ p ∈ criticalSet P π,
    ∀ q ∈ criticalSet P π, ∀ w,
      IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) p q w →
        0 ≤ pathValue P π f p q)
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}

include hM hπ hδ hT hF hFe hσ hσout hreg hadd

include hinv hrest hleast hnonneg

variable
  (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ a z, ∀ g ∈ gaugeGroup M, ∀ B,
    IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) (d.rep a)
        (gaugeTransform e g (d.rep z)) B →
      pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
          pathLinearization e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) B u = 0 →
            u = 0)

include hgood

/-- **The broken half-lines along a segment from glued half-lines**, along which the phase moves
along the curves `G` with the product of the signs and the adjoint equations are solved up to the
column of the parameter. -/
theorem exists_brokenHalfLines_segment
    (hW : ∀ b b', (exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b b').Finite)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (w : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → ℝ × (ℝ → Form M) → ℤ)
    (G : parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z → ℝ →
      parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z)
    (hcorr : ∀ b, ∀ x : ℝ × (ℝ → Form M),
      x ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z →
      ∀ g ∈ gaugeGroup M, IsPathSolution e F
        (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1) (d.rep b)
          (gaugeTransform e g (d.rep z)) x.2 →
      ∀ (A : ℝ → Form M) (h : M → ℍ[ℝ]), (A, h) ∈ indexOneTrajectories d a b →
      ∃ (δ₁ τ₁ : ℝ) (ρ l : ℝ → ℝ) (v : ℝ → PairPath M), IsSegmentCorrection e F
        (contractionGradient H K T fun r t => (σ (r, t)).1) x.1
        (fun τ t => preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) δ₁ τ₁ ρ l v)
    (hcorr' : ∀ b, ∀ x : ℝ × (ℝ → Form M),
      x ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a b →
      ∀ g ∈ gaugeGroup M, IsPathSolution e F
        (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1) (d.rep a)
          (gaugeTransform e g (d.rep b)) x.2 →
      ∀ (A : ℝ → Form M) (h : M → ℍ[ℝ]), (A, h) ∈ indexOneTrajectories d b z →
      ∃ (δ₁ τ₁ : ℝ) (ρ l : ℝ → ℝ) (v : ℝ → PairPath M), IsSegmentCorrection e F
        (contractionGradient H K T fun r t => (σ (r, t)).1) x.1
        (fun τ t => preglue (gaugeTransform e g (d.rep b)) x.2
          (fun r => gaugeTransform e g (A r)) τ (t - τ)) δ₁ τ₁ ρ l v)
    (hphase : ∀ b, ∀ x : ℝ × (ℝ → Form M),
      x ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z →
      ∀ g ∈ gaugeGroup M, IsPathSolution e F
        (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1) (d.rep b)
          (gaugeTransform e g (d.rep z)) x.2 →
      ∀ (A : ℝ → Form M) (h : M → ℍ[ℝ]), (A, h) ∈ indexOneTrajectories d a b →
      ∀ (δ₁ τ₁ : ℝ) (ρ l : ℝ → ℝ) (v : ℝ → PairPath M)
        (E : ℝ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z)
        (u : ℝ → ℝ → M → ℍ[ℝ]),
      IsSegmentHalfLine x.1 (fun τ t => preglue (gaugeTransform e h (d.rep b)) A
        (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) δ₁ τ₁ ρ l v E u →
      (∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₃ : ℝ), τ₁ ≤ τ₃ → ContDiff ℝ ∞ χ →
        (∀ t, 0 ≤ χ t) → (∀ t, R < |t| → χ t = 0) →
        0 < ∫ t, χ t * l2Inner e (vectorField P π (A t)) (vectorField P π (A t)) →
        (∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2) →
        (∀ τ, τ₃ ≤ τ → ∀ t, T + 1 ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) →
        (∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ,
            neckPhase e χ (-2) V τ (E τ).1.2 < neckPhase e χ (-2) V τ (E τ').1.2) →
          ∀ᶠ τ in atTop, ∃ q,
            HasDerivAt (fun r => neckPhase e χ (-2) V τ (G (E τ) r).1.2) q 0 ∧
            (s a b (translationOrbit A) * w b z x = 1 ∧ 0 < q ∨
              s a b (translationOrbit A) * w b z x = -1 ∧ q < 0)) ∧
      ∀ (K₁ : ℝ), 0 ≤ K₁ → ∀ (hD : ∀ r ∈ Icc (0 : ℝ) 1, IsSliceData e F
          (contractionGradient H K T (fun r t => (σ (r, t)).1) r) K₁)
        (χ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ χ → (∀ t, 0 ≤ χ t) → (∀ t, R < |t| → χ t = 0) →
        0 < ∫ t, χ t * l2Inner e (vectorField P π (A t)) (vectorField P π (A t)) →
        ∃ c₀ ≥ 0, ∀ᶠ τ in atTop, ∀ v : ℝ → formFields e,
          (∀ t, (toPair (v t : PairFields e)).2 = -(parameterColumn e (fun _ => F)
            (contractionGradient H K T fun r t => (σ (r, t)).1) (E τ).1.1
              (pathForm (E τ).1.2) t).2) →
          let hE := isConnection_pathForm_of_mem_parametrisedModuli (E τ).2
          let hl := hD _ (Ioo_subset_Icc_self (E τ).2.1)
          HasColumnAdjoint hl hE
            (fun t => χ (t - (-2) * τ) • scaleForms e (density hl t) (moverField hl t (hE t)))
            v (-(T + 2)) (T + 2) c₀)
    (hphase' : ∀ b, ∀ x : ℝ × (ℝ → Form M),
      x ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a b →
      ∀ g ∈ gaugeGroup M, IsPathSolution e F
        (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1) (d.rep a)
          (gaugeTransform e g (d.rep b)) x.2 →
      ∀ (A : ℝ → Form M) (h : M → ℍ[ℝ]), (A, h) ∈ indexOneTrajectories d b z →
      ∀ (δ₁ τ₁ : ℝ) (ρ l : ℝ → ℝ) (v : ℝ → PairPath M)
        (E : ℝ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z)
        (u : ℝ → ℝ → M → ℍ[ℝ]),
      IsSegmentHalfLine x.1 (fun τ t => preglue (gaugeTransform e g (d.rep b)) x.2
        (fun r => gaugeTransform e g (A r)) τ (t - τ)) δ₁ τ₁ ρ l v E u →
      (∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₃ : ℝ), τ₁ ≤ τ₃ → ContDiff ℝ ∞ χ →
        (∀ t, 0 ≤ χ t) → (∀ t, R < |t| → χ t = 0) →
        0 < ∫ t, χ t * l2Inner e (vectorField P π (gaugeTransform e g (A t)))
          (vectorField P π (gaugeTransform e g (A t))) →
        (∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2) →
        (∀ τ, τ₃ ≤ τ → ∀ t, T + 1 ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) →
        (∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ,
            neckPhase e χ 2 V τ (E τ).1.2 < neckPhase e χ 2 V τ (E τ').1.2) →
          ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => neckPhase e χ 2 V τ (G (E τ) r).1.2) q 0 ∧
            (w a b x * s b z (translationOrbit A) = 1 ∧ 0 < q ∨
              w a b x * s b z (translationOrbit A) = -1 ∧ q < 0)) ∧
      ∀ (K₁ : ℝ), 0 ≤ K₁ → ∀ (hD : ∀ r ∈ Icc (0 : ℝ) 1, IsSliceData e F
          (contractionGradient H K T (fun r t => (σ (r, t)).1) r) K₁)
        (χ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ χ → (∀ t, 0 ≤ χ t) → (∀ t, R < |t| → χ t = 0) →
        0 < ∫ t, χ t * l2Inner e (vectorField P π (gaugeTransform e g (A t)))
          (vectorField P π (gaugeTransform e g (A t))) →
        ∃ c₀ ≥ 0, ∀ᶠ τ in atTop, ∀ v : ℝ → formFields e,
          (∀ t, (toPair (v t : PairFields e)).2 = -(parameterColumn e (fun _ => F)
            (contractionGradient H K T fun r t => (σ (r, t)).1) (E τ).1.1
              (pathForm (E τ).1.2) t).2) →
          let hE := isConnection_pathForm_of_mem_parametrisedModuli (E τ).2
          let hl := hD _ (Ioo_subset_Icc_self (E τ).2.1)
          HasColumnAdjoint hl hE
            (fun t => χ (t - 2 * τ) • scaleForms e (density hl t) (moverField hl t (hE t)))
            v (-(T + 2)) (T + 2) c₀) :
    ∃ (f : BrokenExceptional H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z → ℝ →
        parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z)
      (φ : BrokenExceptional H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z → ℝ →
        parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z → ℝ) (τ₀ : ℝ),
      (∀ i, ContinuousOn (f i) (Ici τ₀)) ∧ (∀ i, InjOn (f i) (Ici τ₀)) ∧
      (∀ i, ∀ S, IsCompact S → ∀ᶠ τ in atTop, f i τ ∉ S) ∧
      (Pairwise fun i j => ∃ τ, Disjoint (f i '' Ici τ) (f j '' Ici τ)) ∧
      (∀ i, ∃ l ∈ Ioo (0 : ℝ) 1, Tendsto (fun τ => (f i τ).1.1) atTop (𝓝 l)) ∧
      (∀ i, ∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ, φ i τ (f i τ) < φ i τ (f i τ')) ∧
      (∀ i, ∀ᶠ τ in atTop, ∃ q,
        HasDerivAt (fun r => φ i τ (G (f i τ) r)) q 0 ∧
          (Sum.elim (fun p => w a p.1 p.2.1.1 * s p.1 z p.2.2.1)
              (fun p => s a p.1 p.2.1.1 * w p.1 z p.2.2.1) i = 1 ∧ 0 < q ∨
            Sum.elim (fun p => w a p.1 p.2.1.1 * s p.1 z p.2.2.1)
              (fun p => s a p.1 p.2.1.1 * w p.1 z p.2.2.1) i = -1 ∧ q < 0)) ∧
      (∀ (u : ℕ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z)
          (S : ℕ → ℝ) (L L' : ℝ → Form M),
        ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M,
        Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
        (∃ t, L t ≠ d.rep a) → InstantonFloer.Closed.IsFlowLine P π (d.rep a) η L →
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r₀) η
          (gaugeTransform e k (d.rep z)) L' →
        (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
          (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv v (formVelocity^[j]
              (fun q => preglue η L L' (S n / 2) (q + S n / 2)) t i) y‖ ≤ ε) →
        ∀ τ, τ₀ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ) ∧
      ∀ (u : ℕ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z)
          (S : ℕ → ℝ) (L L' : ℝ → Form M),
        ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M,
        Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
        (∃ t, L' t ≠ gaugeTransform e k (d.rep z)) →
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r₀) (d.rep a) η
          L →
        InstantonFloer.Closed.IsFlowLine P π η (gaugeTransform e k (d.rep z)) L' →
        (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
          (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv v (formVelocity^[j]
              (fun q => preglue η L L' (S n / 2) (q - S n / 2)) t i) y‖ ≤ ε) →
        ∀ τ, τ₀ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  obtain ⟨K₁, hK₁, hD⟩ := exists_isSliceData_contraction (H := H) (K := K) hF.smooth hT hσ
    (c := fun r t => (σ (r, t)).1) (fun _ _ _ => rfl) hσout hFe
  obtain ⟨hdec, -⟩ := decay_and_line_segment hM hπ hδ hT hF hFe hσ hσout hreg hinv hadd hrest
    hleast d a z hgood
  have hone := one_le_value_of_isAdmissible hπ hδ hadd
  have hexc : ∀ {b b' : IrreducibleCriticalClass P π} {x : ℝ × (ℝ → Form M)},
      x ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b b' →
      ∃ g ∈ gaugeGroup M,
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1) (d.rep b)
          (gaugeTransform e g (d.rep b')) x.2 ∧
        x.1 ∈ Ioo (0 : ℝ) 1 ∧ pathValue P π f (d.rep b) (gaugeTransform e g (d.rep b')) = -1 := by
    rintro b b' x ⟨hx₁, g, hg, hx, hker⟩
    exact ⟨g, hg, hx, hx₁, (mem_Ioo_and_pathValue_eq_neg_one hF.smooth hT hσ (fun _ _ _ => rfl)
      hσout hFe hx hδ hM hπ.1 hadd ⟨rep_mem_criticalSet d b, isIrreducible_rep d b⟩
      ⟨gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d b'),
        isIrreducible_gaugeTransform (isIrreducible_rep d b') hg⟩ hreg hrest hx₁ hker).2⟩
  refine exists_brokenHalfLines (F := fun _ => F) (R := T + 1) (fun _ => hF.smooth) (fun _ => hFe)
    hW (fun b b' => finite_trajectoryOrbits_of_isAdmissible hπ d b b' hinv hone fun p hp =>
      (hasIndexOne_iff_value hδ hadd (rep_mem_criticalSet d b) (isIrreducible_rep d b)
        (gaugeTransform_mem_criticalSet P π hp.1 (rep_mem_criticalSet d b'))
        (isIrreducible_gaugeTransform (isIrreducible_rep d b') hp.1) hp.2.1).1 hp.2.2)
    (fun b b' => ne_of_trajectoryOrbits_nonempty d hδ) G s w (fun b O hO x hx => ?_)
    (fun b x hx O hO => ?_)
    (fun u S L L' r₀ hr₀ η hη k hk hu hS => (pieces_of_broken_segment hM hπ hδ hinv hadd hT hF hFe
      hσ hσout hreg hrest hleast hnonneg d a z u S L L' r₀ hr₀ η hη k hk hu hS).1)
    fun u S L L' r₀ hr₀ η hη k hk hu hS => (pieces_of_broken_segment hM hπ hδ hinv hadd hT hF hFe
      hσ hσout hreg hrest hleast hnonneg d a z u S L L' r₀ hr₀ η hη k hk hu hS).2
  · obtain ⟨⟨A, h⟩, hA, rfl⟩ := mem_trajectoryOrbits_iff.1 hO
    obtain ⟨g, hg, hxs, hx₁, hval⟩ := hexc hx
    obtain ⟨δ₁, τ₁, ρ, l, v, hc₁⟩ := hcorr b x hx g hg hxs A h hA
    obtain ⟨τ₂, hτ₂, hline⟩ := exists_splicedLine_before hF.smooth hT hσ (fun _ _ _ => rfl) hσout
      hFe hδ hM hπ.1 hadd hinv hreg hrest (fun r hr hmid => hgood r hr hmid a z) hg hx₁ hxs hval
      hA hc₁.pos hc₁.parameter hc₁.tendsto hc₁.equation hc₁.bound
    have hc₂ := hc₁.mono hτ₂
    refine exists_segmentHalfLine_before hF.smooth hFe hδ hg hx₁ hxs hA hc₂.pos hc₂.parameter
      hc₂.continuousOn_parameter hc₂.tendsto hc₂.bounded hc₂.equation hline hc₂.bound hc₂.speed
      fun τ₃ E Q u hτ₃ hEc hEl hQ hE hu hEQ => ?_
    have hhl : IsSegmentHalfLine x.1 (fun τ t => preglue (gaugeTransform e h (d.rep b)) A
        (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) δ₁ τ₃ ρ l v E u :=
      { hc₂.mono hτ₃ with
        gauge := hu
        fst := hEl
        snd := hE
        continuousOn := hEc
        near := fun ε hε => (hEQ ε hε).mono fun τ hτ t i y => by
          have h' := (norm_le_pi_norm _ i).trans (hτ (t, y))
          rwa [Pi.sub_apply, hQ] at h' }
    obtain ⟨hsign, hadj⟩ := hphase b x hx g hg hxs A h hA δ₁ τ₃ ρ l v E u hhl
    exact exists_segmentPhases_before hF.smooth hT hσ (fun _ _ _ => rfl) hσout hFe hK₁ hD hdec hx₁
      hhl.tendsto_fst hEQ hA hg hxs hQ hsign (hadj K₁ hK₁ hD)
  · obtain ⟨⟨A, h⟩, hA, rfl⟩ := mem_trajectoryOrbits_iff.1 hO
    obtain ⟨g, hg, hxs, hx₁, hval⟩ := hexc hx
    obtain ⟨δ₁, τ₁, ρ, l, v, hc₁⟩ := hcorr' b x hx g hg hxs A h hA
    obtain ⟨τ₂, hτ₂, hline⟩ := exists_splicedLine_after hF.smooth hT hσ (fun _ _ _ => rfl) hσout
      hFe hδ hM hπ.1 hadd hinv hreg hrest (fun r hr hmid => hgood r hr hmid a z) hg hx₁ hxs hval
      hA hc₁.pos hc₁.parameter hc₁.tendsto hc₁.equation hc₁.bound
    have hc₂ := hc₁.mono hτ₂
    refine exists_segmentHalfLine_after hF.smooth hFe hδ hg hx₁ hxs hA hc₂.pos hc₂.parameter
      hc₂.continuousOn_parameter hc₂.tendsto hc₂.bounded hc₂.equation hline hc₂.bound hc₂.speed
      fun τ₃ E Q u hτ₃ hEc hEl hQ hE hu hEQ => ?_
    have hhl : IsSegmentHalfLine x.1 (fun τ t => preglue (gaugeTransform e g (d.rep b)) x.2
        (fun r => gaugeTransform e g (A r)) τ (t - τ)) δ₁ τ₃ ρ l v E u :=
      { hc₂.mono hτ₃ with
        gauge := hu
        fst := hEl
        snd := hE
        continuousOn := hEc
        near := fun ε hε => (hEQ ε hε).mono fun τ hτ t i y => by
          have h' := (norm_le_pi_norm _ i).trans (hτ (t, y))
          rwa [Pi.sub_apply, hQ] at h' }
    obtain ⟨hsign, hadj⟩ := hphase' b x hx g hg hxs A h hA δ₁ τ₃ ρ l v E u hhl
    exact exists_segmentPhases_after hF.smooth hT hσ (fun _ _ _ => rfl) hσout hFe hK₁ hD hdec hx₁
      hhl.tendsto_fst hEQ hA hg hxs hQ hsign (hadj K₁ hK₁ hD)

end FarTopology.InstantonClosed

end
