/-
Composite data and good coefficients count the same up to homotopy, by segments of coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CoefficientSegment
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeRigidFraming

/-!
# The segments from composite data to good coefficients

At a fixed path of frames a regular segment joins any two paths of coefficients, and its two ends
count the same up to homotopy, given framings and finitely many rigid solutions at both ends and
what the analysis gives along it.  Started at composite data it compares them with good
coefficients, between constant data two good choices with each other.

## Main results

* `FarTopology.InstantonClosed.exists_homotopy_rigidMap_segment`: the two ends of a segment.
* `FarTopology.InstantonClosed.eventually_exists_homotopy_composite`: long composite data and good
  coefficients.
* `FarTopology.InstantonClosed.exists_homotopy_goodPaths`: two good choices.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- From `3/4` on the gradient of a contraction at a connection is that of the perturbation plus
the coefficients. -/
theorem contractionGradient_of_ge (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T r t : ℝ}
    {c : ℝ → ℝ → ℕ → ℝ} (hr : 3 / 4 ≤ r) {η : P.Element} (hη : ∀ i, c r t i = η.1 i) {A : Form M}
    (hA : IsConnection A) : contractionGradient H K T c r t A = P.gradient (π + η) A := by
  have hsum : (fun a x => ∑' i, c r t i • P.grad i A a x) = P.gradient η A := by
    simp only [hη]
    rfl
  rw [gradient_add_element P π η hA, contractionGradient, hsum, contractionStep_of_ge hr]
  simp

variable {d : OrientationData P π}

/-- **The two ends of a segment of coefficients count the same up to homotopy**: gradients `G`
and `G'` that are those of a contraction with the coefficients `η` and `η'` at a fixed path of
frames, given models, framings and finitely many rigid solutions at both, and along regular
coefficients joining them the switch theory, finitely many exceptional solutions and the ends. -/
theorem exists_homotopy_rigidMap_segment [Finite (IrreducibleCriticalClass P π)]
    (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ} (hT : 1 ≤ T)
    {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
    {η η' : ℝ → P.Element} (hη : ContDiff ℝ ∞ η) (hη0 : ∀ t, T + 1 ≤ |t| → η t = 0)
    (hη' : ContDiff ℝ ∞ η') (hη'0 : ∀ t, T + 1 ≤ |t| → η' t = 0)
    (hmodel : ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
      ∀ p ∈ contractionPiece H K T
        (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k a,
        HasRegularityModel (contractionPiece H K T
            (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k)
          (fun a p => IsRegularPair H K T
            ((fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) +
              surfaceCoeff P T a) (fun _ => F) p)
          (fun p => (p.1, pathClass e F p.2)) dirs a p)
    {G G' : ℝ → Form M → Form M}
    (hG : ∀ c : ℝ → ℝ → ℕ → ℝ, (∀ t, c 0 t = (η t).1) → ∀ t A, IsConnection A →
      contractionGradient H K T c 0 t A = G t A)
    (hG' : ∀ c : ℝ → ℝ → ℕ → ℝ, (∀ t, c 1 t = (η' t).1) → ∀ t A, IsConnection A →
      contractionGradient H K T c 1 t A = G' t A)
    (hfr : ∀ a b, ∀ A ∈ rigidSolutions F G d a b, ∃ bA : Border (PairPath M) (PairPath M),
      bA.m = 0 ∧ bA.n = 0 ∧ IsPathFraming e (fun t => pathOperatorAt e F G t (A t)) bA)
    (hfr' : ∀ a b, ∀ A ∈ rigidSolutions F G' d a b, ∃ bA : Border (PairPath M) (PairPath M),
      bA.m = 0 ∧ bA.n = 0 ∧ IsPathFraming e (fun t => pathOperatorAt e F G' t (A t)) bA)
    (hR : ∀ a b, (rigidSolutions F G d a b).Finite)
    (hR' : ∀ a b, (rigidSolutions F G' d a b).Finite)
    (hO : ∀ a b, (trajectoryOrbits d a b).Finite)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)
    (hsw : ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      HasMovingSwitchTheory P π P π fun r t A =>
        pathOperatorAt e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) t A)
    (hW : ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = η t) → (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = η' t) →
      IsRegularContraction H K T (fun r t => (σ (r, t)).1) (fun _ => F) →
      ∀ a b, (exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a b).Finite)
    (hends : ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = η t) → (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = η' t) →
      IsRegularContraction H K T (fun r t => (σ (r, t)).1) (fun _ => F) →
      ∃ w, ∀ a z, Nonempty
        (ContractionEnds H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z s w)) :
    ∃ k, rigidMap F G d - rigidMap F G' d = differential d ∘ₗ k + k ∘ₗ differential d := by
  obtain ⟨ε, hε, dirs, hmod⟩ := hmodel
  obtain ⟨σ, hσ, hσout, hσ₀, hσ₁, hreg⟩ :=
    exists_coefficientSegment (H := H) (K := K) hT hF hFe hη hη0 hη' hη'0 hε dirs hmod
  obtain ⟨w, hw⟩ := hends σ hσ hσout hσ₀ hσ₁ hreg
  have h₀ := hG (fun r t => (σ (r, t)).1) fun t => by simp only [hσ₀ 0 (by norm_num)]
  have h₁ := hG' (fun r t => (σ (r, t)).1) fun t => by simp only [hσ₁ 1 (by norm_num)]
  rw [← rigidMap_congr h₀ d, ← rigidMap_congr h₁ d]
  refine exists_homotopy_rigidMap_contraction (F := fun _ => F) (d := d) (zero_le_one.trans hT)
    (fun a b => ?_) hσ.continuous (fun _ _ _ => rfl) (fun _ t ht => hFe t ht)
    (fun r t ht => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (fun r hr => ?_) (fun r hr => ?_)
    (hsw σ hσ hσout) ?_ ?_ (hW σ hσ hσout hσ₀ hσ₁ hreg) hO s hs w hw
  · have h : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : (ℝ × ℝ) × M => (p.1.2, p.2) :=
      ContMDiff.prodMk (f := fun p : (ℝ × ℝ) × M => p.1.2) (g := Prod.snd)
        (contDiff_snd.comp_contMDiff contMDiff_fst) contMDiff_snd
    have hc := (hF.smooth a b).comp h
    simp only [Function.comp_def, pathMatrix] at hc
    exact hc
  · funext i
    rw [hσout r t ht]
    rfl
  · funext t i
    rw [hσ₀ r hr t, hσ₀ 0 (by norm_num) t]
  · funext t i
    rw [hσ₁ r hr t, hσ₁ 1 (by norm_num) t]
  · rintro r (rfl | rfl) a b A hA
    · rw [rigidSolutions_congr h₀] at hA
      obtain ⟨bA, hm, hn, hb⟩ := hfr a b A hA
      obtain ⟨g, -, hsol, -⟩ := hA
      exact ⟨bA, hm, hn, hb.congr fun t v hv =>
        (pathOperatorAt_congr_isConnection h₀ t (hsol.1 t) v hv).symm⟩
    · rw [rigidSolutions_congr h₁] at hA
      obtain ⟨bA, hm, hn, hb⟩ := hfr' a b A hA
      obtain ⟨g, -, hsol, -⟩ := hA
      exact ⟨bA, hm, hn, hb.congr fun t v hv =>
        (pathOperatorAt_congr_isConnection h₁ t (hsol.1 t) v hv).symm⟩
  · rintro r (rfl | rfl) a b
    · rw [rigidSolutions_congr h₀]
      exact hR a b
    · rw [rigidSolutions_congr h₁]
      exact hR' a b

variable [Finite (IrreducibleCriticalClass P π)] {δ : ℝ} {f f' : Form M → ℝ}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) (hδ : IsShift P π δ)
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hO : ∀ a b, (trajectoryOrbits d a b).Finite)
  (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
  (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
    IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)
  (hR : ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
    (∀ t, T + 1 ≤ |t| → F t = e) → ∀ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ →
      (∀ t, T + 1 ≤ |t| → ρ t = 0) → IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
        ∀ a b, (rigidSolutions F (fun t => P.gradient (π + ρ t)) d a b).Finite)

include hM hπ hδ hadd hO hs hR

/-- **Long composite data count as good coefficients at their frames up to homotopy**, when their
rigid solutions are finitely many and decay away from the two interpolations, given models and,
along regular coefficients from none to the good ones, the switch theory, finitely many
exceptional solutions and the ends. -/
theorem eventually_exists_homotopy_composite (H : Homotopy P π P' π') (K : Homotopy P' π' P π)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hnonneg' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P π, ∀ w, K.IsFlowLine p q w →
      0 ≤ f' p - f q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P π q))
    (hdec : ∀ a z, ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ᶠ T in atTop,
      ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
        (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z, ∀ j w t i x,
          ‖e.iteratedDeriv w (formVelocity^[j + 1] u t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)))
    (hmodel : ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t, T + 1 ≤ |t| → F t = e) → ∀ η η' : ℝ → P.Element, ContDiff ℝ ∞ η →
      (∀ t, T + 1 ≤ |t| → η t = 0) → ContDiff ℝ ∞ η' → (∀ t, T + 1 ≤ |t| → η' t = 0) →
      ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
        ∀ p ∈ contractionPiece H K T
          (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k a,
          HasRegularityModel (contractionPiece H K T
              (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k)
            (fun a p => IsRegularPair H K T
              ((fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) +
                surfaceCoeff P T a) (fun _ => F) p)
            (fun p => (p.1, pathClass e F p.2)) dirs a p)
    (hsw : ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t, T + 1 ≤ |t| → F t = e) → ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ →
      (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) → HasMovingSwitchTheory P π P π fun r t A =>
        pathOperatorAt e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) t A)
    (hW : ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = 0) → ∀ ρ : ℝ → P.Element,
      (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ t) →
      IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
      IsRegularContraction H K T (fun r t => (σ (r, t)).1) (fun _ => F) →
      ∀ a b, (exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a b).Finite)
    (hends : ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = 0) → ∀ ρ : ℝ → P.Element,
      (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ t) →
      IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
      IsRegularContraction H K T (fun r t => (σ (r, t)).1) (fun _ => F) →
      ∃ w, ∀ a z, Nonempty
        (ContractionEnds H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z s w)) :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      (∀ a z, (rigidSolutions F (concatGradient H K T) d a z).Finite) →
      ∀ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ → (∀ t, T + 1 ≤ |t| → ρ t = 0) →
        IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
        ∃ k, rigidMap F (concatGradient H K T) d -
          rigidMap F (fun t => P.gradient (π + ρ t)) d =
            differential d ∘ₗ k + k ∘ₗ differential d := by
  have hfr := eventually_all.2 fun a : IrreducibleCriticalClass P π => eventually_all.2 fun z =>
    eventually_exists_isPathFraming_composite H K d hinv hnonneg hnonneg' (hdec a z) hM hπ hδ hadd
  filter_upwards [hfr, hW, hends, eventually_ge_atTop (1 : ℝ)] with T hfrT hWT hendsT hT
  intro F hF hl hr hfin ρ hρ hρ0 hgood
  have hFe : ∀ t, T + 1 ≤ |t| → F t = e := fun t ht => compositeFrame_eq H K hl hr ht
  refine exists_homotopy_rigidMap_segment H K hT hF hFe (η := fun _ => 0) contDiff_const
    (fun _ _ => rfl) hρ hρ0
    (hmodel T hT F hF hFe (fun _ => 0) ρ contDiff_const (fun _ _ => rfl) hρ hρ0)
    (fun c hc t A _ => congrFun (contractionGradient_zero H K (funext hc) t) A)
    (fun c hc t A hA => contractionGradient_of_ge H K (by norm_num)
      (fun i => congrFun (hc t) i) hA)
    (fun a z A hA => hfrT a z F hl hr A hA)
    (fun a b A hA => exists_isPathFraming_of_mem_rigidSolutions hF.smooth (by linarith) hFe hδ hM
      hπ hadd hρ hρ0 (fun _ _ _ => rfl) hgood hA)
    hfin (hR T hT F hF hFe ρ hρ hρ0 hgood) hO s hs (hsw T hT F hF hFe)
    (fun σ hσ hσ0 h₀ h₁ => hWT F hF hl hr σ hσ hσ0 h₀ ρ h₁ hgood)
    fun σ hσ hσ0 h₀ h₁ => hendsT F hF hl hr σ hσ hσ0 h₀ ρ h₁ hgood

/-- **Two good choices of coefficients at one path of frames count the same up to homotopy**,
given models and, along regular coefficients between them with constant data, the switch theory,
finitely many exceptional solutions and the ends. -/
theorem exists_homotopy_goodPaths {C : Homotopy P π P π} (hC : ∀ t, C.coeff t = 0) {T : ℝ}
    (hT : 1 ≤ T) {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
    {ρ ρ' : ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, T + 1 ≤ |t| → ρ t = 0)
    (hρ' : ContDiff ℝ ∞ ρ') (hρ'0 : ∀ t, T + 1 ≤ |t| → ρ' t = 0)
    (hgood : IsGoodPath P π f F fun t => P.gradient (π + ρ t))
    (hgood' : IsGoodPath P π f F fun t => P.gradient (π + ρ' t))
    (hmodel : ∀ η η' : ℝ → P.Element, ContDiff ℝ ∞ η → (∀ t, T + 1 ≤ |t| → η t = 0) →
      ContDiff ℝ ∞ η' → (∀ t, T + 1 ≤ |t| → η' t = 0) →
      ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
        ∀ p ∈ contractionPiece C C T
          (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k a,
          HasRegularityModel (contractionPiece C C T
              (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k)
            (fun a p => IsRegularPair C C T
              ((fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) +
                surfaceCoeff P T a) (fun _ => F) p)
            (fun p => (p.1, pathClass e F p.2)) dirs a p)
    (hsw : ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      HasMovingSwitchTheory P π P π fun r t A =>
        pathOperatorAt e F (contractionGradient C C T (fun r t => (σ (r, t)).1) r) t A)
    (hW : ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = ρ t) → (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ' t) →
      IsRegularContraction C C T (fun r t => (σ (r, t)).1) (fun _ => F) →
      ∀ a b, (exceptionalSolutions C C T (fun r t => (σ (r, t)).1) (fun _ => F) d a b).Finite)
    (hends : ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = ρ t) → (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ' t) →
      IsRegularContraction C C T (fun r t => (σ (r, t)).1) (fun _ => F) →
      ∃ w, ∀ a z, Nonempty
        (ContractionEnds C C T (fun r t => (σ (r, t)).1) (fun _ => F) d a z s w)) :
    ∃ k, rigidMap F (fun t => P.gradient (π + ρ t)) d -
      rigidMap F (fun t => P.gradient (π + ρ' t)) d =
        differential d ∘ₗ k + k ∘ₗ differential d :=
  exists_homotopy_rigidMap_segment C C hT hF hFe hρ hρ0 hρ' hρ'0
    (hmodel ρ ρ' hρ hρ0 hρ' hρ'0)
    (fun _ hc t _ hA => contractionGradient_constantData hC (fun i => congrFun (hc t) i) hA)
    (fun _ hc t _ hA => contractionGradient_constantData hC (fun i => congrFun (hc t) i) hA)
    (fun _ _ _ hA => exists_isPathFraming_of_mem_rigidSolutions hF.smooth (by linarith) hFe hδ hM
      hπ hadd hρ hρ0 (fun _ _ _ => rfl) hgood hA)
    (fun _ _ _ hA => exists_isPathFraming_of_mem_rigidSolutions hF.smooth (by linarith) hFe hδ hM
      hπ hadd hρ' hρ'0 (fun _ _ _ => rfl) hgood' hA)
    (hR T hT F hF hFe ρ hρ hρ0 hgood) (hR T hT F hF hFe ρ' hρ' hρ'0 hgood') hO s hs hsw hW hends

end FarTopology.InstantonClosed

end
