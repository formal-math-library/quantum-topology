/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.DiskRegularity.Proofs
import Canon.Lemmas.FloerApplications.Based.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.GLUA.Proofs.DiscChartExists

/-!
# Discs have chart families, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.GLUA.Proofs.DiscChartExists`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer

noncomputable section

namespace FarFloer.Based.GLUA

open FloerAnalysis
open FloerAnalysis.GLUA

/-- Every holomorphic disc between two generators is a section of some chart family. -/
theorem hasDiscCharts {D : BasedDiagram} (A : AnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TR.HasDiscCharts A p := fun J x y u hu => by
  obtain ⟨hsm, hends⟩ := holomorphicDisk_isSmooth_and_decays D A J.1 J.2 x y
    (Quot.mk _ ⟨u, hu.1⟩) u ⟨J.2.1, hu.1, rfl, hu.2⟩
  exact exists_sectionChart_diagram A p J x y hu.1 hsm hends

end FarFloer.Based.GLUA
