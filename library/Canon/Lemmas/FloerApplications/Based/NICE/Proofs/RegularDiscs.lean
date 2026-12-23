/-
Lemmas on polygons for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.DiskRegularity.Proofs
import Canon.Lemmas.FloerApplications.Based.TR.DiagramFacts
import Canon.Lemmas.FloerApplications.Based.GLUA.Proofs.DiscChartExists
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.RegularDiscs

/-!
# RegularDiscs on based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.NICE.Proofs.RegularDiscs`
that concern the diagram, for a `FarFloer.Based.BasedDiagram`, whose circles need not be
`genus + k - 1` in number.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Based.NICE

open FloerAnalysis FloerAnalysis.NICE

variable {D : BasedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Regularity at the complex structure.** A holomorphic Whitney disc between two generators
for the complex structure of the symmetric product that has a family of variations is regular. -/
theorem isRegularDisc_complexStructure (hp : 2 < p) (hp' : p ≠ ⊤) (hindex : TR.HasDiscIndex A p)
    {x y : D.Generator} {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : TR.IsDisc A ⟨_, A.isPath_complexStructurePath⟩ x y u)
    {W : ℂ → (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    (hW : IsVariationFamily (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u W) :
    TR.IsRegularDisc p (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  set J₀ : A.PathsOf := ⟨_, A.isPath_complexStructurePath⟩
  obtain ⟨Φ, Ψ, V, O, ρ, R, h, ξ, hξ⟩ := GLUA.hasDiscCharts A p J₀ x y u hu
  obtain ⟨hfred, -⟩ := hindex J₀ x y u hu Φ Ψ V O ρ R h ξ hξ
  obtain ⟨hsm, hends⟩ := holomorphicDisk_isSmooth_and_decays D A J₀.1 J₀.2 x y
    (Quot.mk _ ⟨u, hu.1⟩) u ⟨J₀.2.1, hu.1, rfl, hu.2⟩
  exact isRegularDisc_of_isVariationFamily hp hp' h
    (TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J₀) J₀.2.1 hu.1 hu.2 hsm hends hξ
    hfred.isClosed_range hW

end FarFloer.Based.NICE

