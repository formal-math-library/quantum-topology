/-
Nothing is counted on the diagrams of genus one of the lens spaces.
-/
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.Reading
import Canon.HeegaardFloer.RelativeGrading.Sanity
import Canon.HeegaardFloer.RelativeGrading.Witnesses.LineDiagrams

/-!
# The diagrams of genus one of the lens spaces

On a Heegaard torus the circles `y = 0` and `y = m x + π / 2`, `m ≠ 0`, have different slopes, and
the index of a class of disks is twice its multiplicity at the basepoint.  So nothing is counted,
and every function is a relative grading.

## Main results

* `FloerAnalysis.LensDomains.IsLineDiagram.countsNothing`: nothing is counted on the diagram.
-/

open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace FloerAnalysis.LensDomains

/-- Nothing is counted on the diagram. -/
theorem IsLineDiagram.countsNothing {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {m : ℤ} {D : AnalyticDiagram o} (h : IsLineDiagram m D)
    (hm : m ≠ 0) : CorrectionTermSanity.CountsNothing D := by
  refine ⟨fun G => (RelativeGradingSanity.isRelativeGradingModel_iff_exact (M := fun _ => 0).1
    fun x _ y _ φ μ n hμ hn => by rw [h.index_eq hm φ hμ hn, sub_self]).1, fun x y φ hφ => ?_⟩
  obtain ⟨n, hn, -⟩ := RelativeGradingSanity.existsUnique_multiplicity_basepoint D φ
  have := h.index_eq hm φ hφ hn
  omega

end FloerAnalysis.LensDomains

end
