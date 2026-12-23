/-
First lemmas: coefficients in static chart families on the punctured strip.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.GLUB.ChartBounds
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedStructures
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# Coefficients in static chart families on the punctured strip: first lemmas

## Main results

* `FloerAnalysis.Punctured.exists_fibre_bound_of_compact`: bounds from a compact set of points.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open ContinuousLinearMap (inr)
open Complex (equivRealProdCLM)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

attribute [local instance 10000] FloerAnalysis.Punctured.sectionGroup
  FloerAnalysis.Punctured.sectionSpace FloerAnalysis.Punctured.sectionSeminorm
  FloerAnalysis.Punctured.sectionAddGroup FloerAnalysis.Punctured.sectionMonoid
  FloerAnalysis.Punctured.sectionTopology FloerAnalysis.Punctured.sectionModule
  FloerAnalysis.Punctured.valueGroup FloerAnalysis.Punctured.valueSpace
  FloerAnalysis.Punctured.valueModule FloerAnalysis.Punctured.valueAddGroup
  FloerAnalysis.Punctured.valueMonoid

noncomputable section

namespace FloerAnalysis

/-- Over a part of the points where the values factor through a compact space the fibre
derivatives are bounded. -/
theorem Punctured.exists_fibre_bound_of_compact {P E G Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace Y] {A : Set (ℝ × ℝ)} {Z : Set Y}
    (hZ : IsCompact Z) {U : Set P} (hU : IsOpen U) {ρ : ℝ} {g : Y → P × E → G}
    {f : ℝ × ℝ → P × E → G} {θ : ℝ × ℝ → Y} (hθ : MapsTo θ A Z)
    (hg : ∀ n : ℕ, ContinuousOn (fun q : Y × (P × E) => iteratedFDeriv ℝ n (g q.1) q.2)
      (Z ×ˢ (U ×ˢ ball 0 ρ)))
    (hfg : ∀ x ∈ A, EqOn (f x) (g (θ x)) (U ×ˢ ball 0 ρ)) {K : Set P} (hKU : K ⊆ U)
    (hK : IsCompact K) {r : ℝ} (hr : r < ρ) (n : ℕ) :
    ∃ B, ∀ x ∈ A, ∀ z ∈ K ×ˢ closedBall (0 : E) r, ‖iteratedFDeriv ℝ n (f x) z‖ ≤ B := by
  obtain ⟨B, hB⟩ :=
    (hZ.prod (hK.prod (isCompact_closedBall (0 : E) r))).exists_bound_of_continuousOn
    ((hg n).mono (prod_mono subset_rfl (prod_mono hKU (closedBall_subset_ball hr))))
  refine ⟨B, fun x hx z hz => ?_⟩
  have hmem : z ∈ U ×ˢ ball (0 : E) ρ := ⟨hKU hz.1, closedBall_subset_ball hr hz.2⟩
  have he : f x =ᶠ[𝓝 z] g (θ x) :=
    eventually_of_mem ((hU.prod isOpen_ball).mem_nhds hmem) (hfg x hx)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
  exact hB (θ x, z) ⟨hθ hx, hz⟩

/-- The size at a puncture is the exponential of the height there. -/
theorem Punctured.cornerSize_eq_exp {C : Finset ℝ} {c : ℝ} (hc : c ∈ C) {p : ℝ × ℝ}
    (hp : p ∈ Punctured.puncturedStrip C) :
    cornerSize c (equivRealProdCLM.symm p) =
      Real.exp (2 * Real.pi * (holoMap (cornerMap c) p).2) := by
  have hpos : 0 < ‖cornerExp c (equivRealProdCLM.symm p) - 1‖ :=
    norm_pos_iff.2 fun h => hp.2 c hc (by simp [cornerSize, h])
  have h : (holoMap (cornerMap c) p).2 =
      Real.log ‖cornerExp c (equivRealProdCLM.symm p) - 1‖ / Real.pi := im_cornerMap _
  rw [cornerSize, Complex.normSq_eq_norm_sq, h,
    show 2 * Real.pi * (Real.log ‖cornerExp c (equivRealProdCLM.symm p) - 1‖ / Real.pi) =
      2 * Real.log ‖cornerExp c (equivRealProdCLM.symm p) - 1‖ by field_simp,
    two_mul, Real.exp_add, Real.exp_log hpos, sq]

/-- The inverse of the derivative of the coordinate at a puncture is smooth on the plane. -/
theorem contDiff_cornerDeriv_inv (c : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (cornerDeriv c (equivRealProdCLM.symm p))⁻¹ := by
  have he : ContDiff ℂ ∞ (cornerExp c) := by unfold cornerExp; fun_prop
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => cornerExp c (equivRealProdCLM.symm p) :=
    (he.restrict_scalars ℝ).comp equivRealProdCLM.symm.contDiff
  have heq : (fun p : ℝ × ℝ => (cornerDeriv c (equivRealProdCLM.symm p))⁻¹) = fun p =>
      (1 - cornerExp c (equivRealProdCLM.symm p)) * (cornerExp c (equivRealProdCLM.symm p))⁻¹ :=
    funext fun p => by rw [cornerDeriv, inv_div, div_eq_mul_inv]
  rw [heq]
  exact (contDiff_const.sub h).mul (h.inv fun p => Complex.exp_ne_zero _)

/-- Smooth coefficients have smooth transforms at every puncture. -/
theorem Punctured.contDiffOn_cornerZero {d : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}
    {A : Set ((ℝ × ℝ) × P × (Fin d → ℂ))}
    (ha : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => a q.1 q.2) A)
    (hb : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => b q.1 q.2) A) (c : ℝ) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => Punctured.cornerZero a b c q.1 q.2) A := by
  have hk : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × P × (Fin d → ℂ) =>
      (cornerDeriv c (equivRealProdCLM.symm q.1))⁻¹ :=
    (contDiff_cornerDeriv_inv c).comp contDiff_fst
  simp only [Punctured.cornerZero, Punctured.cornerFactor_apply]
  exact ((Complex.reCLM.contDiff.comp hk).contDiffOn.smul hb).sub
    ((Complex.imCLM.contDiff.comp hk).contDiffOn.smul (ha.clm_apply hb))

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}

/-- Chart families that agree along two fibres near a value have equal fibre derivatives there. -/
theorem fibreDeriv_eq_of_eventuallyEq {p p' : ℝ × ℝ} {v : Fin d → ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (p, v))
    (hΦ' : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (p', v))
    (h : (fun w => Φ (p, w)) =ᶠ[𝓝 v] fun w => Φ (p', w)) :
    GLUB.fibreDeriv Φ (p, v) = GLUB.fibreDeriv Φ (p', v) := by
  have hd : ∀ q, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, v) →
      GLUB.fibreDeriv Φ (q, v) = GLUB.flatDeriv (fun w => Φ (q, w)) v := fun q hq => by
    have hg : HasFDerivAt (fun w : Fin d → ℂ => (q, w)) (inr ℝ (ℝ × ℝ) (Fin d → ℂ)) v :=
      hasFDerivAt_prodMk_right q v
    have hc := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
      (I'' := 𝓘(ℝ, Fin d → ℂ)) v (f := fun w => (q, w)) hq hg.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hg.fderiv] at hc
    exact hc.symm
  rw [hd p hΦ, hd p' hΦ']
  exact h.mfderiv_eq

end FloerAnalysis
