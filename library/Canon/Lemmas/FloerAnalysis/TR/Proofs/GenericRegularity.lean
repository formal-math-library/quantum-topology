/-
For a generic path every disc of a pointed diagram is regular.
-/
import Canon.FloerAnalysis.DiskRegularity.Proofs
import Canon.Lemmas.FloerAnalysis.GLUA.Proofs.DiscChartExists
import Canon.Lemmas.FloerAnalysis.TR.DiagramDensity
import Canon.Lemmas.FloerAnalysis.TR.RegularityOpenDiagram
import Canon.Lemmas.FloerAnalysis.TR.Transversality

/-!
# Generic regularity of the discs

Every disc of a pointed diagram is smooth with exponential ends and is a section of a chart
family, so regularity persists on the pieces and finitely many directions make the singular
parameters null near every disc.  Hence for a generic path every non-constant disc, in every
class, is regular.

## Main results

* `FloerAnalysis.TR.hasSmoothDiscs`: all discs are smooth with exponential ends.
* `FloerAnalysis.TR.holdsForGenericPath_regularDiscs`: generic regularity.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer

namespace FloerAnalysis.TR

variable {D : PointedDiagram} (A : AnalyticData D)

/-- All discs of all paths are smooth up to the boundary with exponential ends. -/
theorem hasSmoothDiscs : HasSmoothDiscs A := fun x y J v hv =>
  holomorphicDisk_isSmooth_and_decays_proved D A J.1 J.2 x y (Quot.mk _ ⟨v, hv.1⟩) v
    ⟨J.2.1, hv.1, rfl, hv.2⟩

/-- **Generic regularity.**  A property that follows from the regularity of every non-constant
disc, in whatever class, holds for a generic path. -/
theorem holdsForGenericPath_regularDiscs {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : HasDiscIndex A p)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : ∀ J : A.PathsOf,
      (∀ x y u, IsDisc A J x y u → (∃ z z', u z ≠ u z') →
        IsRegularDisc p J.1 (lowerTorus D) (upperTorus D) x.1 y.1 u) → P J.1) :
    A.HoldsForGenericPath P :=
  holdsForGenericPath_isRegularDisc (hasSmoothDiscs A)
    (hasOpenRegularity hp hp' hindex (hasSmoothDiscs A))
    (hasNullSingularDirections hp hp' (GLUA.hasDiscCharts A p) hindex (hasSmoothDiscs A)) hP

end FloerAnalysis.TR
