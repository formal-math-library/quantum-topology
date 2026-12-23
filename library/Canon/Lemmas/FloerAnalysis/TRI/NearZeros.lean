/-
Zeros of a glued equation near the spliced section.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GluePieces
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckRegular

/-!
# Zeros near the spliced section

Two nondegenerate joined pieces without normalisation are given.  For a long neck only one zero of
the glued equation has values near those of the spliced section.  So it is near it in norm, too.

## Main results

* `FloerAnalysis.Punctured.exists_norm_sub_gluedSection_le`: zeros with near values are near in
  norm.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Coefficients)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {L : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}

/-- **Zeros with near values are near in norm.**  At long necks a zero of the glued equation whose
values are near those of the spliced section tends to it in norm. -/
theorem exists_norm_sub_gluedSection_le [∀ k, CompleteSpace (G k)] [∀ k, Subsingleton (G k)]
    (hrad : ∀ k, (P k).coeff.radius = r) (hp : 2 < p) (hp' : p ≠ ⊤) {R₀ B : ℝ}
    (hPj : IsJoinedPieces P R₀) (hreg : ∀ k, (P k).IsNondegenerate)
    (hcoef : ∀ ε > 0, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B ε ∧
        (∀ q w, c.a q w =
          triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => L T) q (0, w)) ∧
        ∀ q w, c.b q w = scaledZero (gluePunctures C T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => L T) q (0, w)) :
    ∃ m > 0, ∀ δ > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hN.isSpaced hC) p), (∀ q, ‖rep ξ q‖ ≤ r) →
      gluedEquation Φ₁ Φ₂ (L T) T ξ = 0 → (∀ q, ‖rep (ξ - gluedSection P hN) q‖ ≤ m) →
        ‖ξ - gluedSection P hN‖ ≤ δ := by
  obtain ⟨m, hm, hzero⟩ := exists_glued_zero P hp'
    (isClosed_stripBoundarySpace hp hp' (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional) hPj hreg B
  refine ⟨m, hm, fun δ hδ => ?_⟩
  obtain ⟨δ', hδ', hev⟩ := hzero δ hδ
  filter_upwards [hev, hcoef δ' hδ'] with T hT hcT hN ξ hξr hξ0 hξm
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun η => by
    filter_upwards [hJt η, rep_ae_eq η] with x hx he
    exact ⟨hx.1.trans he.symm, hx.2⟩
  obtain ⟨c, hc, ha, hb⟩ := hcT hN
  obtain ⟨η, hη, -, huniq⟩ := hT hN Jt hst c hc
  have hball : c.InBall Jt ξ := by
    filter_upwards [hJt ξ] with x hx
    rw [mem_closedBall_zero_iff, hx.1, (hc.radius_eq false).trans (hrad false)]
    exact hξr x
  have hadd : gluedSection P hN + (ξ - gluedSection P hN) = ξ := add_sub_cancel _ _
  obtain rfl : ξ - gluedSection P hN = η := by
    refine huniq _ (hadd.symm ▸ (op_eq_puncturedMap hJt ha hb hball).trans hξ0)
      (fun k => Subsingleton.elim _ _) ?_
    filter_upwards [hJt (ξ - gluedSection P hN)] with x hx
    rw [hx.1]
    exact hξm x
  exact hη

end FloerAnalysis.Punctured

end
