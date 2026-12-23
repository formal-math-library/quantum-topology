/-
The change of potential at the middle vertex is bounded by the equation of the disc.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerDefect
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerEquationBound
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.DiscModulus

/-!
# The size of the change of potential at the middle vertex

The derivative of the leading coefficient of a disc family is bounded on a ball, the family
standing still at late times, and the derivative of the coordinates of the turned strip is bounded
in the scale of the puncture.  So, times the scale, the change of potential on the window is at
most a fixed multiple of the equation of the section of the disc.

## Main results

* `FarFloer.Signs.exists_norm_scale_smul_cornerDefect_le`: the bound.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (cornerCoordinate cornerDerivative)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tβ Tγ : Set X} {y' y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The change of potential is small with the equation of the disc**: one constant bounds it,
times the scale, by a bound of the equation, for all levels, necks and points. -/
theorem exists_norm_scale_smul_cornerDefect_le (h : TR.IsDiscChart Tβ Tγ y' y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r < ρ) :
    ∃ C ≥ (0 : ℝ), ∀ (f : ℝ × ℝ → Fin d → ℂ) (S : ℝ), (∀ q ∈ strip, ‖f q‖ ≤ r) → 0 ≤ S →
      (∀ q ∈ strip, ‖discEquation Φ J f q‖ ≤ S) → ∀ N T : ℝ, N + 4 ≤ 2 * T →
      ∀ p ∈ FloerAnalysis.triangleStrip,
        ‖Punctured.scale ({0} : Finset ℝ) p • cornerDefect Φ J f N T p‖ ≤ C * S := by
  obtain ⟨B, hB, hbd⟩ := exists_bound_disc h hJ hr
  refine ⟨2 * B, by positivity, fun f S hf hS hF N T hT p hp => ?_⟩
  by_cases hN : |(stripPointAtCorner T p).2| < N
  swap
  · rw [cornerDefect_of_le (not_lt.1 hN), norm_smul, norm_zero, mul_zero]
    positivity
  obtain ⟨hq, hlev, -⟩ := deep_of_abs_stripPointAtCorner_lt hp hT hN
  set q := stripPointAtCorner T p
  have hD : ‖fderiv ℝ (fun a => GLUB.chartA Φ J (q, a)) (f q)‖ ≤ B :=
    ((hbd id q (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q.1 (hasFDerivAt_id q) hq hq.1
      (ContinuousLinearMap.norm_id_le.trans one_le_two))
        (f q) (mem_closedBall_zero_iff.2 (hf q hq))).2.1
  rw [cornerDefect, if_pos hN, smul_smul, norm_smul, norm_mul,
    Real.norm_of_nonneg (Punctured.scale_spec _ p).1.le, Real.norm_eq_abs]
  calc Punctured.scale ({0} : Finset ℝ) p * |(cornerDerivative (cornerCoordinate p))⁻¹.im| *
        ‖(fderiv ℝ (fun a => GLUB.chartA Φ J (q, a)) (f q)).flip (discEquation Φ J f q)‖
      ≤ 2 * (B * S) := by
        refine mul_le_mul ((mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _)
          (Punctured.scale_spec _ p).1.le).trans
            (scale_mul_norm_inv_cornerDerivative_le hp (by linarith))) ?_ (norm_nonneg _)
              zero_le_two
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [ContinuousLinearMap.opNorm_flip]
        exact mul_le_mul hD (hF q hq) (norm_nonneg _) hB
    _ = 2 * B * S := by ring

end FarFloer.Signs

end
