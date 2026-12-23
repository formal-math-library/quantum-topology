/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.Proofs.DiscChartExists
import Canon.Lemmas.FloerApplications.Based.TR.DiagramDensity
import Canon.Lemmas.FloerApplications.Based.TR.RegularityOpenDiagram
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity

/-!
# Generic regularity of the discs, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer

namespace FarFloer.Based.TR

open FloerAnalysis
open FloerAnalysis.TR

variable {D : BasedDiagram} (A : AnalyticData D)

/-- All discs of all paths are smooth up to the boundary with exponential ends. -/
theorem hasSmoothDiscs : HasSmoothDiscs A := fun x y J v hv =>
  holomorphicDisk_isSmooth_and_decays D A J.1 J.2 x y (Quot.mk _ ⟨v, hv.1⟩) v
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

end FarFloer.Based.TR
