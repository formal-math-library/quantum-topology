/-
The rectangles glued from two regular triangles are regular.
-/
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TRI.GlueRegular
import Canon.Lemmas.FloerAnalysis.TRI.RectangleGluedZeros
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluedCoeff

/-!
# Regularity of the rectangles with a long neck

Two nondegenerate pieces without normalisation in joined charts are glued along a long neck.  For
a family whose coefficients tend to those of the pieces, a small zero of its equation near the
spliced section is the glued one, so the linearisation there at the fixed height is bijective.

## Main results

* `FloerAnalysis.Punctured.fderiv_puncturedMap_comp_inr`: the slice of a map without parameters.
* `FloerAnalysis.HasNeckCoefficients.exists_bijective_linearisation`: regularity of the glued zeros.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

open Punctured
open GLUB (Jets Coefficients)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Without parameters the derivative of the equation in the section is that of its slice. -/
theorem Punctured.fderiv_puncturedMap_comp_inr {C : Finset ℝ} {hC : IsSpaced C}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Subsingleton P] {a : TR.LeadCoeff d P}
    {b : TR.ZeroCoeff d P} {ξ : PuncturedSections d hC p}
    {L : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hL : HasFDerivAt (fun η => puncturedMap a b ((0 : P), η)) L ξ) :
    (fderiv ℝ (puncturedMap a b) (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ P (PuncturedSections d hC p)) = L := by
  have he : puncturedMap (hC := hC) (p := p) a b =
      (fun η => puncturedMap a b ((0 : P), η)) ∘ Prod.snd :=
    funext fun z => congrArg (puncturedMap a b) (Prod.ext (Subsingleton.elim _ _) rfl)
  rw [he, (hL.comp ((0 : P), ξ) hasFDerivAt_snd).fderiv]
  exact ContinuousLinearMap.ext fun _ => rfl

namespace HasNeckCoefficients

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {r R₀ B : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) isSpaced_zero p (G k)}

/-- **Glued zeros are regular.**  For long necks the linearisation at every small zero near the
spliced section is bijective. -/
theorem exists_bijective_linearisation (hK : HasNeckCoefficients P Φ₁ Φ₂ K R₀ B)
    (hrad : ∀ k, (P k).coeff.radius = r) (hp : 2 < p) (hp' : p ≠ ⊤) [∀ k, Subsingleton (G k)]
    [∀ k, CompleteSpace (G k)] (hreg : ∀ k, (P k).IsNondegenerate) (hP : IsJoinedPieces P R₀) :
    ∃ m > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T,
      ∀ ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
      (∀ q, ‖rep ξ q‖ ≤ r) → gluedEquation Φ₁ Φ₂ (K T) T ξ = 0 →
      (∀ q, ‖rep (ξ - gluedSection P hN) q‖ ≤ m) →
      Function.Bijective ((fderiv ℝ (puncturedMap
          (triangleLead (glueTop T Φ₁ Φ₂)
            fun _ : EuclideanSpace ℝ (Fin 0) => K T)
          (triangleZero (glueTop T Φ₁ Φ₂)
            fun _ : EuclideanSpace ℝ (Fin 0) => K T)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p))) := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hR' := isClosed_stripBoundarySpace (p := p) hp hp'
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
  obtain ⟨m₀, hm₀, hzero⟩ := Punctured.exists_glued_zero P hp' hR' hP hreg B
  obtain ⟨ε, hε, δ₁, hδ₁, hbij⟩ := exists_bijective_deriv_glued P hp' hR' hP hreg B
  obtain ⟨S, hS, hSb⟩ := exists_sup_bound_glued (fun k => (P k).jets) fun k => (P k).isStoredJets
  set ε' := min ε (r / 4 / (S + 1))
  have hε' : 0 < ε' := lt_min hε (div_pos (by positivity) (by linarith))
  obtain ⟨δ₂, hδ₂, hzero⟩ := hzero ε' hε'
  refine ⟨m₀, hm₀, ?_⟩
  filter_upwards [hbij, hzero, hK _ (lt_min hδ₁ hδ₂), eventually_ge_atTop (1 : ℝ)]
    with T hbij hzero hKT hT₁ hN ξ hξr hξ0 hξm
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced fun _ => isSpaced_zero) hp hp'
  have hst : IsStoredJets Jt := fun ξ => by
    filter_upwards [hJt ξ, rep_ae_eq ξ] with x hx he
    exact ⟨hx.1.trans he.symm, hx.2⟩
  obtain ⟨c, hc, ha, hb⟩ := hKT hN
  obtain ⟨η, hη, -, huniq⟩ := hzero hN Jt hst c (hc.mono (min_le_right _ _))
  have hrad' : c.radius = r := (hc.radius_eq false).trans (hrad false)
  have hball : c.InBall Jt ξ := by
    filter_upwards [hJt ξ] with x hx
    rw [mem_closedBall_zero_iff, hx.1, hrad']
    exact hξr x
  have hadd : gluedSection P hN + (ξ - gluedSection P hN) = ξ := add_sub_cancel _ _
  obtain rfl : ξ - gluedSection P hN = η := by
    refine huniq _ (hadd.symm ▸ (op_eq_puncturedMap hJt ha hb hball).trans hξ0)
      (fun k => Subsingleton.elim _ _) ?_
    filter_upwards [hJt (ξ - gluedSection P hN)] with x hx
    rw [hx.1]
    exact hξm x
  -- the zero is well inside the ball
  have hmargin : ∀ᵐ x ∂puncturedMeasure (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
      ‖Jt.val ξ x‖ + r / 4 ≤ c.radius := by
    have hsum : Jt.val ξ = Jt.val (gluedSection P hN) + Jt.val (ξ - gluedSection P hN) := by
      rw [← map_add, hadd]
    filter_upwards [ae_norm_val_gluedSection_le P hN hrad hst,
      hSb T hT₁ hN Jt hst (ξ - gluedSection P hN),
      Lp.coeFn_add (Jt.val (gluedSection P hN)) (Jt.val (ξ - gluedSection P hN))] with x h₁ h₂ h₃
    rw [hrad', hsum, h₃, Pi.add_apply]
    have h₄ : S * ‖ξ - gluedSection P hN‖ ≤ r / 4 := by
      refine (mul_le_mul_of_nonneg_left (hη.trans (min_le_right _ _)) hS).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    linarith [norm_add_le (Jt.val (gluedSection P hN) x) (Jt.val (ξ - gluedSection P hN) x)]
  rw [fderiv_puncturedMap_comp_inr
    (hasFDerivAt_puncturedMap_slice hJt ha hb hball (by positivity) hmargin)]
  have := hbij hN Jt hst c (hc.mono (min_le_left _ _)) (ξ - gluedSection P hN)
    (hη.trans (min_le_left _ _))
  simp only [hadd] at this
  exact this hball

end HasNeckCoefficients

end FloerAnalysis
