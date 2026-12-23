/-
The linearised equation of a disc in a complex linear frame.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.FloerAnalysis.Transverse.ChartRep

/-!
# The linearised equation in a frame

In a chart `Φ` of the strip a disc in a complex manifold is a section `ξ`, and the linearised
equation at `ξ` has variable coefficients. In a complex linear frame of the tangent spaces along the
disc it is the standard equation with a potential.

## Main results

* `FloerAnalysis.GenericCurves.linearExpr_frame`: the linearised equation in a frame.
-/

open FloerAnalysis.Orientation HeegaardFloer Topology
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ξ : ℝ × ℝ → Fin d → ℂ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **The linearised equation in a complex linear frame.** -/
theorem linearExpr_frame (hG : ContDiffOn ℝ ∞ G strip) (hGu : ∀ p ∈ strip, Function.Bijective (G p))
    (hGI : ∀ p ∈ strip, ∀ v, GLUB.fibreDeriv Φ (p, ξ p) (G p (Complex.I • v)) =
      Complex.I • GLUB.fibreDeriv Φ (p, ξ p) (G p v))
    (hΦ : ∀ p ∈ strip, (GLUB.fibreDeriv Φ (p, ξ p)).IsInvertible)
    {b : ℝ × ℝ → Fin d → ℂ} (hb : ContDiff ℝ ∞ b) {q : ℝ × ℝ} (hq : strip ∈ 𝓝 q) :
    linearExpr Φ (complexStructurePath X) ξ (fun q => G q (b q)) q =
      G q (fderiv ℝ b q (1, 0) + Complex.I • fderiv ℝ b q (0, 1) +
        gaugePotential (Transverse.chartRep Φ (complexStructurePath X) ξ) G q (b q)) := by
  have hqs : q ∈ strip := mem_of_mem_nhds hq
  have hA (p : ℝ × ℝ) (v : Fin d → ℂ) : GLUB.chartA Φ (complexStructurePath X) (p, ξ p) v =
      (GLUB.fibreDeriv Φ (p, ξ p)).inverse (Complex.I • GLUB.fibreDeriv Φ (p, ξ p) v) := rfl
  have h1 := congrFun (fieldOperator_fieldMul (A := fun p => GLUB.chartA Φ (complexStructurePath X)
    (p, ξ p)) (B := Transverse.chartPotential Φ (complexStructurePath X) ξ)
    (A' := fun _ => Gauge.mulI d)
    (B' := gaugePotential (Transverse.chartRep Φ (complexStructurePath X) ξ) G) hG hb.contDiffOn
    (fun p hp v => ?_) fun p hp v => ?_) q
  · have h2 : fieldOperator (fun p => GLUB.chartA Φ (complexStructurePath X) (p, ξ p))
        (Transverse.chartPotential Φ (complexStructurePath X) ξ) (fieldMul G b) q =
          linearExpr Φ (complexStructurePath X) ξ (fun q => G q (b q)) q := by
      simp only [fieldOperator, if_pos hqs, linearExpr, Transverse.chartPotential,
        fderivWithin_of_mem_nhds hq, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, add_assoc]
      rfl
    rw [← h2, h1, fieldMul_apply]
    simp only [fieldOperator, if_pos hqs, fderivWithin_of_mem_nhds hq]
    rfl
  · rw [hA, ← hGI p hp, (hΦ p hp).inverse_apply_self]
    rfl
  · exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _
      (ContinuousLinearMap.isUnit_iff_bijective.2 (hGu p hp))) _).symm

end FloerAnalysis.GenericCurves
