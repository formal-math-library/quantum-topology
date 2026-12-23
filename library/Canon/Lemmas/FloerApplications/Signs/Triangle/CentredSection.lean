/-
The values of the section spliced at the top.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedSlice
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# The spliced section at the top

The section spliced from the pieces of a triangle and of a disc at the top stays within half the
radius of their coefficients.

## Main results

* `FarFloer.Signs.norm_rep_gluedSection_le`: the values of the spliced section.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open FloerAnalysis FloerAnalysis.Punctured
open HeegaardFloer (strip)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)} {r : ℝ}

/-- The values of the spliced section are at most half the radius. -/
theorem norm_rep_gluedSection_le (hC₁ : C false = {0}) (hC₂ : C true = ∅)
    (hrad : ∀ k, (P k).coeff.radius = r) {T : ℝ} (hN : IsLongNeck C T) (q : ℝ × ℝ) :
    ‖rep (gluedSection P hN) q‖ ≤ r / 2 := by
  by_cases hq : q ∈ triangleStrip
  · rw [rep_gluedSection P hC₁ hC₂ hN hq]
    rcases le_total (q + (0, -T)).2 0 with h | h
    · exact ((GLUA.norm_preSection_sub_le T _).1 h).1.trans (norm_rep_sol_le hrad false _)
    · exact ((GLUA.norm_preSection_sub_le T _).2 h).1.trans (norm_rep_sol_le hrad true _)
  · rw [rep_of_notMem _ (by rwa [puncturedStrip_glue hC₁ hC₂]), norm_zero]
    exact (hrad false ▸ half_pos (P false).coeff.radius_pos).le

end FarFloer.Signs
