/-
The composite continuation is homotopic to the identity.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionCurves
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentEndsExist
import Canon.InstantonFloer.Closed.Proofs.Grading.ContinuationFromEnds

/-!
# The composite continuation is homotopic to the identity

The moduli spaces along a regular segment that rests near its ends have ends: the curves turned to
positive tangents, the broken half-lines and the splits of the exceptional solutions. Applied to
segments between good coefficients at constant data and from long composite data to good
coefficients, this gives the homotopy between the composite of two continuations and the identity.

## Main results

* `FarTopology.InstantonClosed.exists_contractionEnds_segment`: the ends of a regular segment.
* `FarTopology.InstantonClosed.exists_homotopy_continuation_perturbationSpace`: the homotopy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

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

include hM hπ hδ hinv hadd hs

/-- **A regular segment resting near its ends has ends.** -/
theorem exists_contractionEnds_segment {H : Homotopy P π P' π'} {K : Homotopy P' π' P π}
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
              u = 0) :
    ∃ w, ∀ a z, Nonempty
      (ContractionEnds H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z s w) :=
  exists_contractionEnds_segment_of_curves hM hπ hδ hinv hadd d hs hT hF hFe hσ hσout hreg hrest
    hleast hnonneg hgood fun a z => exists_segmentCurves hF.smooth hT hσ (fun _ _ _ => rfl) hσout
      hFe hδ hM hπ hadd hreg hrest
      (fun r hr hmid g hg B hB => hgood r hr hmid a z g hg B hB)
      (one_le_value_of_isAdmissible hπ hδ hadd) hinv hleast (hasSwitchTheory_of_isAdmissible hπ)

/-- **Between good coefficients at constant data** the moduli spaces have ends. -/
theorem exists_contractionEnds_constantData {C : Homotopy P π P π} (hC : ∀ t, C.coeff t = 0)
    {T : ℝ} (hT : 1 ≤ T) {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ)
    (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) {ρ ρ' : ℝ → P.Element}
    (h₀ : ∀ r ≤ 1 / 4, ∀ t, σ (r, t) = ρ t) (h₁ : ∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ' t)
    (hg : IsGoodPath P π f F fun t => P.gradient (π + ρ t))
    (hg' : IsGoodPath P π f F fun t => P.gradient (π + ρ' t))
    (hreg : IsRegularContraction C C T (fun r t => (σ (r, t)).1) fun _ => F) :
    ∃ w, ∀ a z, Nonempty
      (ContractionEnds C C T (fun r t => (σ (r, t)).1) (fun _ => F) d a z s w) :=
  exists_contractionEnds_segment hM hπ hδ hinv hadd d hs hT hF hFe hσ hσout hreg
    (fun _ _ hr => deriv_eq_zero_of_rest h₀ h₁ hr)
    (neg_one_le_value_segment_constantData hM hπ hδ hinv hadd hC hT hF hFe hσ hσout h₀ h₁ hg hg'
      hreg)
    (fun _ _ hr => nonneg_segment_constantData hC h₀ h₁ hg hg' hr)
    (good_segment_constantData hC h₀ h₁ hg hg' d)

/-- **From long composite data to good coefficients** the moduli spaces have ends. -/
theorem eventually_exists_contractionEnds_composite (hπ' : IsAdmissible P' π')
    {H : Homotopy P π P' π'} (hH : H.IsRegular) {K : Homotopy P' π' P π} (hK : K.IsRegular)
    (d' : OrientationData P' π') :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = 0) → ∀ ρ : ℝ → P.Element,
      (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ t) →
      IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
      IsRegularContraction H K T (fun r t => (σ (r, t)).1) (fun _ => F) →
      ∃ w, ∀ a z, Nonempty
        (ContractionEnds H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z s w) := by
  obtain ⟨f', hf, hf'⟩ := exists_flowPotential_companion hM hπ hπ' hH hK hδ hinv hadd
  filter_upwards [eventually_pathValue_nonneg_composite_critical H K hπ
      hπ' hinv hf.invariant' hf.one_le hf.one_le' hf.nonneg hf'.nonneg,
    eventually_good_segment_composite hM hπ hδ hπ' hH hK d d' hf hf',
    eventually_neg_one_le_value_segment_composite hM hπ hδ hinv hadd H K
      hπ' hf.invariant' hf.one_le hf.one_le' hf.nonneg hf'.nonneg,
    eventually_ge_atTop (1 : ℝ)] with T hlong hgood hleast hT
  intro F hF hl hr σ hσ hσout h₀ ρ h₁ hg hreg
  refine exists_contractionEnds_segment hM hπ hδ hinv hadd d hs hT hF
    (fun t ht => compositeFrame_eq H K hl hr ht) hσ hσout hreg
    (fun _ _ hr' => deriv_eq_zero_of_rest (η := fun _ => 0) h₀ h₁ hr')
    (hleast F hF hl hr σ hσ hσout h₀ ρ h₁ hg hreg) (fun r _ hr' => ?_) (hgood F hl hr σ h₀ ρ h₁ hg)
  rcases le_or_gt r (1 / 4) with h | h
  · have hG : contractionGradient H K T (fun r t => (σ (r, t)).1) r = concatGradient H K T := by
      rw [contractionGradient_congr H K (r := r) (r₀ := 0)
        (by rw [contractionStep_of_le h, contractionStep_of_le (by norm_num)])
        (funext fun t => by simp only [h₀ r h t, h₀ 0 (by norm_num) t])]
      exact funext fun t => contractionGradient_zero H K
        (funext fun t => by simp only [h₀ 0 (by norm_num) t]; rfl) t
    rw [hG]
    exact hlong F hl hr
  · have h' : (3 / 4 : ℝ) ≤ r := not_lt.1 fun h' => hr' ⟨h, h'⟩
    exact (hg.congr_gradient fun t B hB =>
      (contractionGradient_of_ge H K h' (fun i => by rw [h₁ r h' t]) hB).symm).nonneg

omit hπ hδ hinv hadd hs

/-- **Regular data there and back induce a continuation homotopic to the identity.** -/
theorem exists_homotopy_continuation_perturbationSpace (Q : PerturbationSpace e) (π : Q.Element)
    (Q' : PerturbationSpace e') (π' : Q'.Element) (d : OrientationData Q.toPerturbationFamily π)
    (d' : OrientationData Q'.toPerturbationFamily π') (hπ : IsAdmissible Q.toPerturbationFamily π)
    (hπ' : IsAdmissible Q'.toPerturbationFamily π')
    (H : Homotopy Q.toPerturbationFamily π Q'.toPerturbationFamily π') (hH : H.IsRegular)
    (K : Homotopy Q'.toPerturbationFamily π' Q.toPerturbationFamily π) (hKr : K.IsRegular)
    (hK : AreFramesJoined e' e K.frame fun t => H.frame (1 - t)) :
    ∃ k : (IrreducibleCriticalClass Q.toPerturbationFamily π →₀ ℤ) →ₗ[ℤ]
        (IrreducibleCriticalClass Q.toPerturbationFamily π →₀ ℤ),
      K.continuationMap d' d ∘ₗ H.continuationMap d d' - LinearMap.id =
        differential d ∘ₗ k + k ∘ₗ differential d :=
  exists_homotopy_continuation_of_ends hM ⟨Q, rfl⟩ hπ hπ' H hH K hKr hK d d'
    fun _ hδ _ hinv hadd _ hs =>
      ⟨fun _ _ hC _ hT _ hF hFe _ hσ hσout _ _ h₀ h₁ hg hg' hreg =>
          exists_contractionEnds_constantData hM hπ hδ hinv hadd d hs hC hT hF hFe hσ hσout h₀ h₁
            hg hg' hreg,
        eventually_exists_contractionEnds_composite hM hπ hδ hinv hadd d hs hπ' hH hKr d'⟩

end FarTopology.InstantonClosed

end
