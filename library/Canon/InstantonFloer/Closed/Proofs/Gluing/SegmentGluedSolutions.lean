/-
The corrections of spliced paths at the broken exceptional solutions of a contraction.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionJets
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularOpen
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentGluedFields
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionTails
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPathGauge

/-!
# Corrections at broken exceptional solutions

Along a regular contraction at fixed frames, an exceptional solution and a trajectory of index one
before or after it, carried to one connection between them, are a solution of value minus one and
a regular trajectory of index one.  So their spliced paths have small slowly moving corrections to
solutions at parameters near that of the exceptional solution.

## Main results

* `FarTopology.InstantonClosed.exists_segmentCorrection_before`: a trajectory first.
* `FarTopology.InstantonClosed.exists_segmentCorrection_after`: the exceptional solution first.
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
  {F : ℝ → OrientedFrame o} {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ}
  {c : ℝ → ℝ → ℕ → ℝ} {σ : ℝ × ℝ → P.Element}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Far out the gradient of a contraction is that of the first perturbation. -/
theorem contractionGradient_of_lt (hT : 0 ≤ T) (r : ℝ) {t : ℝ} (ht : T + 1 < |t|)
    (hc0 : c r t = 0) : contractionGradient H K T c r t = P.gradient π := by
  funext A a x
  simp only [contractionGradient, hc0, concatGradient_of_lt H K hT ht, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, zero_smul, tsum_zero, add_zero]
  rw [← add_smul, sub_add_cancel, one_smul]

variable (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) (hT : 1 ≤ T)
  (hσ : ContDiff ℝ ∞ σ) (hc : ∀ r t i, c r t i = (σ (r, t)).1 i)
  (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsAdmissible P π) {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => σ (s, t)) r = 0)
  {d : OrientationData P π} {a b z : IrreducibleCriticalClass P π}

include hF hT hσ hc hσout hFe hδ hM hπ hinv hadd hreg hrest

/-- A carried exceptional solution is transversely cut out without kernel with the parameter. -/
theorem isRegularPair_gauge_exceptional {x : ℝ × (ℝ → Form M)} {α β : Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
    (hx₁ : x.1 ∈ Ioo (0 : ℝ) 1)
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) α β x.2)
    (hker : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) x.1 x.2 τ u = 0 →
        τ = 0 ∧ u = 0)
    {h : M → ℍ[ℝ]} (hh : h ∈ gaugeGroup M) :
    IsPathSolution e F (contractionGradient H K T c x.1) (gaugeTransform e h α)
        (gaugeTransform e h β) (fun t => gaugeTransform (F t) h (x.2 t)) ∧
      IsRegularPair H K T c (fun _ => F) (x.1, fun t => gaugeTransform (F t) h (x.2 t)) ∧
      ∀ τ, ∀ u ∈ sections e, parametrisedLinearization e (fun _ => F)
          (contractionGradient H K T c) x.1 (fun t => gaugeTransform (F t) h (x.2 t)) τ u = 0 →
        τ = 0 ∧ u = 0 := by
  obtain ⟨hmid, hval⟩ := mem_Ioo_and_pathValue_eq_neg_one hF hT hσ hc hσout hFe hx hδ hM hπ.1
    hadd hα hβ hreg hrest hx₁ hker
  have hsol := isPathSolution_gaugeTransform hF hFe hh
    (fun t _ hB => contractionGradient_gaugeTransform H K T c hh x.1 t hB) hα.1.1 hβ.1.1 hx
  have hirr : ∀ {γ : Form M}, γ ∈ criticalSet P π ∧ IsIrreducible e γ →
      gaugeTransform e h γ ∈ criticalSet P π ∧ IsIrreducible e (gaugeTransform e h γ) :=
    fun hγ => ⟨gaugeTransform_mem_criticalSet P π hh hγ.1, isIrreducible_gaugeTransform hγ.2 hh⟩
  have hpair := isRegularPair_contraction hF hσ hc hσout hFe hsol (hirr hα) (hirr hβ) hreg hmid
  exact ⟨hsol, hpair, (parameterKernel_contraction_value hF hT hσ hc hσout hFe hsol hδ hM hπ.1
    hadd (hirr hα) (hirr hβ) hpair).2.1.2
      ((pathValue_gaugeTransform hinv hh hα.1.1 hβ.1.1).trans hval)⟩

/-- **Corrections of a trajectory spliced before an exceptional solution.** -/
theorem exists_segmentCorrection_before {x : ℝ × (ℝ → Form M)} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hx₁ : x.1 ∈ Ioo (0 : ℝ) 1)
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep b)
      (gaugeTransform e g (d.rep z)) x.2)
    (hker : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) x.1 x.2 τ u = 0 →
        τ = 0 ∧ u = 0)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a b) :
    ∃ (δ τ₁ : ℝ) (ρ l : ℝ → ℝ) (v : ℝ → PairPath M),
      IsSegmentCorrection e F (contractionGradient H K T c) x.1
        (fun τ t => preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) δ τ₁ ρ l v := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction (H := H) (K := K) hT hσ hc hσout
  have hR : ∀ t : ℝ, T + 2 ≤ |t| → T + 1 < |t| := fun t ht => by linarith
  have hirr : ∀ {γ : Form M} {k : M → ℍ[ℝ]}, γ ∈ criticalSet P π ∧ IsIrreducible e γ →
      k ∈ gaugeGroup M →
        gaugeTransform e k γ ∈ criticalSet P π ∧ IsIrreducible e (gaugeTransform e k γ) :=
    fun hγ hk => ⟨gaugeTransform_mem_criticalSet P π hk hγ.1, isIrreducible_gaugeTransform hγ.2 hk⟩
  have hrep := fun q => (⟨rep_mem_criticalSet d q, isIrreducible_rep d q⟩ :
    d.rep q ∈ criticalSet P π ∧ IsIrreducible e (d.rep q))
  obtain ⟨hsol, hpair, hker'⟩ := isRegularPair_gauge_exceptional hF hT hσ hc hσout hFe hδ hM hπ
    hinv hadd hreg hrest (hrep b) (hirr (hrep z) hg) hx₁ hx hker hA.1
  exact exists_twoSegmentCorrection_before (π := π) hF (R := T + 2) (by linarith)
    (fun t ht => hFe t (hR t ht).le) hΦ (fun r t ht => (hfar r t (hR t ht)).1) hΦ'
    (fun r t ht => (hfar r t (hR t ht)).2) hG
    (fun r t ht => contractionGradient_of_lt (by linarith) r (hR t ht) (funext fun i => by
      rw [hc, hσout r t (hR t ht).le]; rfl))
    hδ hM (hrep a) (hirr (hrep b) hA.1) (hirr (hirr (hrep z) hg) hA.1)
    (fun c hc _ => hπ.2.1 c hc) hA.2.1
    (hπ.2.2 _ (hrep a).1 _ (hirr (hrep b) hA.1).1 _ hA.2.1) hA.2.2 hsol hpair hker'

/-- **Corrections of an exceptional solution spliced before a trajectory.** -/
theorem exists_segmentCorrection_after {x : ℝ × (ℝ → Form M)} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hx₁ : x.1 ∈ Ioo (0 : ℝ) 1)
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2)
    (hker : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) x.1 x.2 τ u = 0 →
        τ = 0 ∧ u = 0)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d b z) :
    ∃ (δ τ₁ : ℝ) (ρ l : ℝ → ℝ) (v : ℝ → PairPath M),
      IsSegmentCorrection e F (contractionGradient H K T c) x.1
        (fun τ t => preglue (gaugeTransform e g (d.rep b)) x.2
          (fun r => gaugeTransform e g (A r)) τ (t - τ)) δ τ₁ ρ l v := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction (H := H) (K := K) hT hσ hc hσout
  have hR : ∀ t : ℝ, T + 2 ≤ |t| → T + 1 < |t| := fun t ht => by linarith
  have hirr : ∀ {γ : Form M} {k : M → ℍ[ℝ]}, γ ∈ criticalSet P π ∧ IsIrreducible e γ →
      k ∈ gaugeGroup M →
        gaugeTransform e k γ ∈ criticalSet P π ∧ IsIrreducible e (gaugeTransform e k γ) :=
    fun hγ hk => ⟨gaugeTransform_mem_criticalSet P π hk hγ.1, isIrreducible_gaugeTransform hγ.2 hk⟩
  have hrep := fun q => (⟨rep_mem_criticalSet d q, isIrreducible_rep d q⟩ :
    d.rep q ∈ criticalSet P π ∧ IsIrreducible e (d.rep q))
  obtain ⟨hmid, hval⟩ := mem_Ioo_and_pathValue_eq_neg_one hF hT hσ hc hσout hFe hx hδ hM hπ.1
    hadd (hrep a) (hirr (hrep b) hg) hreg hrest hx₁ hker
  have hz := hirr (hrep z) hA.1
  have hL' := isFlowLine_gaugeTransform hg (hrep b).1.1 hz.1.1 hA.2.1
  have hidx : HasIndexOne P π fun t => gaugeTransform e g (A t) := by
    have h1 := (hasIndexOne_iff_value hδ hadd (hrep b).1 (hrep b).2 hz.1 hz.2 hA.2.1).1 hA.2.2
    exact (hasIndexOne_iff_value hδ hadd (hirr (hrep b) hg).1 (hirr (hrep b) hg).2
      (hirr hz hg).1 (hirr hz hg).2 hL').2
        ((pathValue_gaugeTransform hinv hg (hrep b).1.1 hz.1.1).trans h1)
  exact exists_twoSegmentCorrection_after (π := π) hF (R := T + 2) (by linarith)
    (fun t ht => hFe t (hR t ht).le) hΦ (fun r t ht => (hfar r t (hR t ht)).1) hΦ'
    (fun r t ht => (hfar r t (hR t ht)).2) hG
    (fun r t ht => contractionGradient_of_lt (by linarith) r (hR t ht) (funext fun i => by
      rw [hc, hσout r t (hR t ht).le]; rfl))
    hδ hM (hrep a) (hirr (hrep b) hg) (hirr hz hg) (fun c hc _ => hπ.2.1 c hc) hx
    (isRegularPair_contraction hF hσ hc hσout hFe hx (hrep a) (hirr (hrep b) hg) hreg hmid) hker
    hL' (hπ.2.2 _ (hirr (hrep b) hg).1 _ (hirr hz hg).1 _ hL') hidx

end FarTopology.InstantonClosed

end
