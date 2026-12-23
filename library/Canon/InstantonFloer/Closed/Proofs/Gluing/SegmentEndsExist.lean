/-
The ends of the moduli spaces along regular segments of coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionHalfLines
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentColumnAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentEnds
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentGluedSolutions
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentKernelConcentration
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPhaseSign

/-!
# The ends along regular segments

Along a regular segment which rests well near its two ends and has no value below minus one let
the moduli spaces have curves along positive tangents.  Then they have ends with the signs of the
exceptional solutions.

## Main results

* `FarTopology.InstantonClosed.nonneg_segment_constantData`: no negative value at rest.
* `FarTopology.InstantonClosed.exists_contractionEnds_segment_of_curves`: the ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π) {δ : ℝ}
  (hδ : IsShift P π δ) {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (d : OrientationData P π)
  {s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ}
  (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
    IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Where a segment between good coefficients rests, no value is negative. -/
theorem nonneg_segment_constantData {f : Form M → ℝ} {C : Homotopy P π P π}
    (hC : ∀ t, C.coeff t = 0) {T : ℝ} {F : ℝ → OrientedFrame o} {σ : ℝ × ℝ → P.Element}
    {ρ ρ' : ℝ → P.Element}
    (h₀ : ∀ r ≤ 1 / 4, ∀ t, σ (r, t) = ρ t) (h₁ : ∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ' t)
    (hg : IsGoodPath P π f F fun t => P.gradient (π + ρ t))
    (hg' : IsGoodPath P π f F fun t => P.gradient (π + ρ' t)) {r : ℝ}
    (hr : r ∉ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      IsPathSolution e F (contractionGradient C C T (fun r t => (σ (r, t)).1) r) p q w →
        0 ≤ pathValue P π f p q := by
  rcases le_or_gt r (1 / 4) with h | h
  · exact (hg.congr_gradient fun t B hB => (contractionGradient_constantData hC (η := ρ t)
      (fun i => by rw [h₀ r h t]) hB).symm).nonneg
  · have h' : (3 / 4 : ℝ) ≤ r := not_lt.1 fun h' => hr ⟨h, h'⟩
    exact (hg'.congr_gradient fun t B hB =>
      (contractionGradient_of_ge C C h' (fun i => by rw [h₁ r h' t]) hB).symm).nonneg

include hM hπ hδ hinv hadd hs

/-- **A regular segment has ends** once its moduli spaces have curves along positive tangents. -/
theorem exists_contractionEnds_segment_of_curves {H : Homotopy P π P' π'} {K : Homotopy P' π' P π}
    {T : ℝ} (hT : 1 ≤ T) {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ)
    (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0)
    (hreg : IsRegularContraction H K T (fun r t => (σ (r, t)).1) fun _ => F)
    (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
      ∀ t, deriv (fun s => σ (s, t)) r = 0)
    (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) p q w →
        -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hnonneg : ∀ r ∈ Icc (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ p ∈ criticalSet P π,
      ∀ q ∈ criticalSet P π, ∀ w,
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) p q w →
          0 ≤ pathValue P π f p q)
    (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ a z, ∀ g ∈ gaugeGroup M, ∀ B,
      IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) (d.rep a)
          (gaugeTransform e g (d.rep z)) B →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
          pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
            pathLinearization e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) B u = 0 →
              u = 0)
    (hcurves : ∀ a z, ∃
      (G : parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z → ℝ →
        parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z)
      (ρ : parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z →
        parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z → ℝ),
      (∀ x, ρ x x = 0) ∧ (∀ x, ContinuousOn (G x) (Icc (-1) 1)) ∧
      (∀ x, InjOn (G x) (Icc (-1) 1)) ∧ (∀ x, G x 0 = x) ∧
      (∀ x η, 0 < η → η ≤ 1 → G x '' Ioo (-η) η ∈ 𝓝 x) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ q > 0, HasDerivAt (fun u => ρ (G x r) (G x u)) q r) ∧
      (∀ x, x.1.1 ∉ Icc (1 / 4 : ℝ) (3 / 4) → ∀ h ∈ gaugeGroup M, ∀ B,
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1.1) (d.rep a)
          (gaugeTransform e h (d.rep z)) B →
        (∀ t y i, x.1.2 (t, y) i = B t i y) → ∀ ε,
        IsParameterSign e
          (fun t => pathOperatorAt e F
            (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1.1) t (B t))
          (parameterColumn e (fun _ => F) (contractionGradient H K T fun r t => (σ (r, t)).1)
            x.1.1 B)
          (d.framing a) ((d.framing z).transport (gaugeConj h) (gaugeConj h⁻¹)) 1 0 ε →
        ∃ q, HasDerivAt (fun u => (G x u).1.1) q 0 ∧ (ε = 1 ∧ 0 < q ∨ ε = -1 ∧ q < 0)) ∧
      AreSegmentTangentsPositive G) :
    ∃ w, ∀ a z, Nonempty
      (ContractionEnds H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z s w) := by
  obtain ⟨w, hw⟩ := exists_exceptionalSigns_segment hM hπ hT hF hFe hσ hσout hreg hrest d
  refine ⟨w, fun a z => ?_⟩
  obtain ⟨hdecay, hline⟩ := decay_and_line_segment hM hπ hδ hT hF hFe hσ hσout hreg hinv hadd
    hrest hleast d a z hgood
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have hone := one_le_value_of_isAdmissible hπ hδ hadd
  have hW : ∀ b b', (exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b
      b').Finite := fun b b' =>
    finite_exceptionalSolutions_segment hF.smooth hT hσ (fun _ _ _ => rfl) hσout hFe hδ hM hπ hadd
      hinv hone hreg hrest hleast fun r hr hmid g hg B hB hle =>
        (hgood r hr hmid b b' g hg B hB hle).1
  obtain ⟨G, ρG, hself, hcont, hinj, hzero, hfill, hread, hpar, hpos'⟩ := hcurves a z
  obtain ⟨br, φ, τ₀, hbc, hbi, hbl, hbd, hbp, hlt, hderiv, hl, hr⟩ :=
    exists_brokenHalfLines_segment hM hπ hδ hT hF hFe hσ hσout hreg hinv hadd hrest hleast hnonneg
      hgood hW s w G
      (fun b x hx g hg hxs A h hA => exists_segmentCorrection_before hF.smooth hT hσ
        (fun _ _ _ => rfl) hσout hFe hδ hM hπ hinv hadd hreg hrest hg hx.1 hxs
        (by obtain ⟨-, -, -, -, hker⟩ := hx; exact hker) hA)
      (fun b x hx g hg hxs A h hA => exists_segmentCorrection_after hF.smooth hT hσ
        (fun _ _ _ => rfl) hσout hFe hδ hM hπ hinv hadd hreg hrest hg hx.1 hxs
        (by obtain ⟨-, -, -, -, hker⟩ := hx; exact hker) hA)
      (fun b x hx g hg hxs A h hA δ₁ τ₁ ρ l v E u hE =>
        ⟨fun χ R V τ₃ _ hχ _ hχs hpos hV hVE _ =>
          hE.eventually_phaseDirection_before hM hπ hT hF hFe hσ hσout hreg hrest hdecay hpos' hg
            hx hxs (hw b z x hx).1 hA
            ((hs a b _ (mem_trajectoryOrbits_iff.2 ⟨(A, h), hA, rfl⟩)).1.2 (A, h) hA rfl)
            (hE.kernel_near_velocity_before hF.smooth hT hσ (fun _ _ _ => rfl) hσout hFe hδ hM hπ
              hinv hadd hreg hrest hdecay hx hg hxs hA)
            χ R V τ₃ hχ.continuous hχs hpos hV hVE,
          fun _ _ hD χ R hχ _ hχs hpos => exists_segmentColumnAdjoint_before hF.smooth hT hσ
            (fun _ _ _ => rfl) hσout hFe hδ hM hπ hinv hadd hreg hrest hdecay hg hx.1
            (by obtain ⟨-, -, -, -, hker⟩ := hx; exact hker) hE.tendsto_fst hxs hA hE.near hD hχ
            hχs hpos⟩)
      (fun b x hx g hg hxs A h hA δ₁ τ₁ ρ l v E u hE =>
        ⟨fun χ R V τ₃ _ hχ _ hχs hpos hV hVE _ =>
          hE.eventually_phaseDirection_after hM hπ hT hF hFe hσ hσout hreg hrest hdecay hpos' hg
            hx hxs (hw a b x hx).1 hA
            ((hs b z _ (mem_trajectoryOrbits_iff.2 ⟨(A, h), hA, rfl⟩)).1.2 (A, h) hA rfl)
            (hE.kernel_near_velocity_after hF.smooth hT hσ (fun _ _ _ => rfl) hσout hFe hδ hM hπ
              hinv hadd hreg hrest hdecay hx hg hxs hA)
            χ R V τ₃ hχ.continuous hχs hpos hV hVE,
          fun _ _ hD χ R hχ _ hχs hpos => exists_segmentColumnAdjoint_after hF.smooth hT hσ
            (fun _ _ _ => rfl) hσout hFe hδ hM hπ hinv hadd hreg hrest hdecay hg hx.1
            (by obtain ⟨-, -, -, -, hker⟩ := hx; exact hker) hE.tendsto_fst hxs hA hE.near hD hχ
            hχs hpos⟩)
  exact ⟨⟨G, ρG, br, φ, τ₀, hself, hcont, hinj, hzero, hfill, hread, hpar, hbc, hbi, hbl, hbd, hbp,
    hlt, hderiv, hdecay, hline, hl, hr⟩⟩

end FarTopology.InstantonClosed

end
