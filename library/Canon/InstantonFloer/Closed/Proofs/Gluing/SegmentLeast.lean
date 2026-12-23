/-
Solutions along regular segments of coefficients have value at least minus one.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeExist
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeNonneg
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeSegment
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionEndsDecay
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials
import Canon.InstantonFloer.Closed.Proofs.Grading.ParameterReducibleValue

/-!
# The least value along regular segments

Where a contraction moves, a solution that is irreducible at some time is transversely cut out
with its parameter, so its value is at least minus one, whatever its two ends; a solution that is
reducible at all times has value zero.  Where the contraction rests its data are good or a long
composite and no value is negative.  So all values along regular segments are at least minus one.

## Main results

* `FarTopology.InstantonClosed.neg_one_le_pathValue_contraction`: the bound for a regular
  contraction at fixed frames.
* `FarTopology.InstantonClosed.neg_one_le_value_segment_constantData`: between good coefficients.
* `FarTopology.InstantonClosed.eventually_neg_one_le_value_segment_composite`: from long composite
  data to good coefficients.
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

include hM hπ hδ hinv hadd

variable {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} (hT : 1 ≤ T)
  {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  {c : ℝ → ℝ → ℕ → ℝ} {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)

include hT hF hFe hρ hc hρout

omit hM hδ hadd in
/-- A solution of a contraction reducible at one time has value zero. -/
theorem pathValue_eq_zero_contraction {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {p q : Form M}
    (hp : p ∈ criticalSet P π) (hq : q ∈ criticalSet P π) {w : ℝ → Form M}
    (hw : IsPathSolution e F (contractionGradient H K T c r) p q w) {t : ℝ}
    (hred : ¬IsIrreducible (F t) (w t)) : pathValue P π f p q = 0 := by
  have hG := isGradientFamily_contraction_Icc H K hT hρ hc hρout
  have h0 : ∀ x : Icc (0 : ℝ) 1, IsPathSolution e F (contractionGradient H K T c x.1) p q w →
      pathValue P π f p q = 0 := fun x hx => hG.pathValue_eq_zero hF hFe
    (hasOnlyTrivialReducible_of_isAdmissible hπ) hinv hp hq hx hred
  exact h0 ⟨r, hr⟩ hw

omit hinv in
/-- A solution of a regular pair has value at least minus one. -/
theorem neg_one_le_pathValue_of_isRegularPair {r : ℝ} {p q : Form M} (hp : p ∈ criticalSet P π)
    (hq : q ∈ criticalSet P π) {w : ℝ → Form M}
    (hw : IsPathSolution e F (contractionGradient H K T c r) p q w)
    (hpair : IsRegularPair H K T c (fun _ => F) (r, w)) : -1 ≤ pathValue P π f p q := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction (H := H) (K := K) hT hρ hc hρout
  obtain ⟨hcol, -⟩ :=
    parameterColumn_contraction_mem_sections hF.smooth hT hρ hc hρout hFe hw hp.1 hq.1
  have hslice : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ψ : ℝ × ℝ → X) (x : X),
      ContDiff ℝ ∞ Ψ → (∀ t, T + 1 < |t| → Ψ (r, t) = x) →
        ∀ j, IsBddSmooth j fun t => Ψ (r, t) := fun {X} _ _ Ψ x hΨ hx j => by
    simpa using isBddSmooth_add_of_support x ((hΨ.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
      (r, t))).sub contDiff_const) (a := T + 2)
      (fun t ht => sub_eq_zero.2 (hx t (by linarith))) j
  refine neg_one_le_twoGradient_value hF.smooth (by linarith : 0 ≤ T + 2)
    (fun t ht => hFe t (by linarith)) (hG r) (hslice Φ π hΦ fun t ht => (hfar r t ht).1)
    (hslice Φ' 0 hΦ' fun t ht => (hfar r t ht).2) (fun t ht => (hfar r t (by linarith)).1)
    (fun t ht => (hfar r t (by linarith)).2) hw hM hδ hπ.1
    (hasOnlyTrivialReducible_of_isAdmissible hπ) hp hq (hπ.2.1 p hp) (hπ.2.1 q hq) hadd hcol
    fun u hu => ?_
  obtain ⟨τ, v, hv, h⟩ := hpair u hu
  refine ⟨τ, v, hv, fun t => ?_⟩
  rw [← h t, parametrisedLinearization_eq_add_column]
  rfl

/-- **Along a regular contraction at fixed frames the values are at least minus one**, if none is
negative where the contraction rests. -/
theorem neg_one_le_pathValue_contraction (hreg : IsRegularContraction H K T c fun _ => F)
    (hrest : ∀ r ∈ Icc (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ p ∈ criticalSet P π,
      ∀ q ∈ criticalSet P π, ∀ w, IsPathSolution e F (contractionGradient H K T c r) p q w →
        0 ≤ pathValue P π f p q) :
    ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      IsPathSolution e F (contractionGradient H K T c r) p q w →
        -1 ≤ pathValue P π f p q := by
  intro r hr p hp q hq w hw
  have h01 : (-1 : ℝ) ≤ 0 := by norm_num
  by_cases hmid : r ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  swap
  · exact h01.trans (hrest r hr hmid p hp q hq w hw)
  by_cases hirr : ∃ t, IsIrreducible (F t) (w t)
  · exact neg_one_le_pathValue_of_isRegularPair hM hπ hδ hadd hT hF hFe hρ hc hρout hp hq hw
      (hreg r hmid p hp q hq w hw hirr)
  · exact h01.trans (pathValue_eq_zero_contraction hπ hinv hT hF hFe hρ hc hρout hr hp hq hw
      fun h => hirr ⟨0, h⟩).ge

omit hT hF hFe hρ hc hρout

/-- **Between good coefficients at constant data the values are at least minus one.** -/
theorem neg_one_le_value_segment_constantData {C : Homotopy P π P π} (hC : ∀ t, C.coeff t = 0)
    {T : ℝ} (hT : 1 ≤ T) {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ)
    (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) {ρ ρ' : ℝ → P.Element}
    (h₀ : ∀ r ≤ 1 / 4, ∀ t, σ (r, t) = ρ t) (h₁ : ∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ' t)
    (hg : IsGoodPath P π f F fun t => P.gradient (π + ρ t))
    (hg' : IsGoodPath P π f F fun t => P.gradient (π + ρ' t))
    (hreg : IsRegularContraction C C T (fun r t => (σ (r, t)).1) fun _ => F) :
    ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      IsPathSolution e F (contractionGradient C C T (fun r t => (σ (r, t)).1) r) p q w →
        -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) := by
  refine neg_one_le_pathValue_contraction hM hπ hδ hinv hadd hT hF hFe hσ (fun _ _ _ => rfl)
    hσout hreg fun r _ hr => ?_
  rcases le_or_gt r (1 / 4) with h | h
  · exact (hg.congr_gradient fun t B hB => (contractionGradient_constantData hC (η := ρ t)
      (fun i => by rw [h₀ r h t]) hB).symm).nonneg
  · have h' : (3 / 4 : ℝ) ≤ r := not_lt.1 fun h' => hr ⟨h, h'⟩
    exact (hg'.congr_gradient fun t B hB =>
      (contractionGradient_of_ge C C h' (fun i => by rw [h₁ r h' t]) hB).symm).nonneg

/-- **From long composite data to good coefficients the values are at least minus one**, where
the trajectories that lose drop have value at least one and the two data no negative value. -/
theorem eventually_neg_one_le_value_segment_composite (H : Homotopy P π P' π')
    (K : Homotopy P' π' P π) (hπ' : IsAdmissible P' π') {f' : Form M → ℝ}
    (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hone' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
      perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
        1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hnonneg' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P π, ∀ w, K.IsFlowLine p q w →
      0 ≤ f' p - f q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P π q)) :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = 0) → ∀ ρ : ℝ → P.Element,
      (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ t) →
      IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
      IsRegularContraction H K T (fun r t => (σ (r, t)).1) (fun _ => F) →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) p q w →
          -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) := by
  filter_upwards [eventually_pathValue_nonneg_composite_critical H K
    hπ hπ' hinv hinv' hone hone' hnonneg hnonneg',
    eventually_ge_atTop (1 : ℝ)] with T hlong hT
  intro F hF hl hr σ hσ hσout h₀ ρ h₁ hgood hreg
  have hFe : ∀ t, T + 1 ≤ |t| → F t = e := fun t ht => compositeFrame_eq H K hl hr ht
  refine neg_one_le_pathValue_contraction hM hπ hδ hinv hadd hT hF hFe hσ (fun _ _ _ => rfl)
    hσout hreg fun r _ hr' => ?_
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
    exact (hgood.congr_gradient fun t B hB =>
      (contractionGradient_of_ge H K h' (fun i => by rw [h₁ r h' t]) hB).symm).nonneg

end FarTopology.InstantonClosed

end
