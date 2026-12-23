/-
Regularity of a disc of a diagram at the complex structure from a family of variations.
-/
import Canon.FloerAnalysis.DiskRegularity.Proofs
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.GLUA.Proofs.DiscChartExists
import Canon.Lemmas.FloerAnalysis.NICE.RegularFrame
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting

/-!
# Regular discs at the complex structure

A disc of a pointed diagram at the complex structure of the symmetric product lies in some chart
family, and there its linearised equation is Fredholm, so of closed range.  Hence it is regular as
soon as it has a family of variations.

## Main result

* `FloerAnalysis.NICE.isRegularDisc_complexStructure`.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.NICE

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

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
  obtain ⟨hsm, hends⟩ := holomorphicDisk_isSmooth_and_decays_proved D A J₀.1 J₀.2 x y
    (Quot.mk _ ⟨u, hu.1⟩) u ⟨J₀.2.1, hu.1, rfl, hu.2⟩
  exact isRegularDisc_of_isVariationFamily hp hp' h
    (TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J₀) J₀.2.1 hu.1 hu.2 hsm hends hξ
    hfred.isClosed_range hW

end FloerAnalysis.NICE
