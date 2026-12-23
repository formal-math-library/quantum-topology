/-
The triangular region at the tops of one circle of a slide.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideModelBuild
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandTriangle

/-!
# The triangular region at the tops of one circle

For each circle of the cores there is a triangular region in its band whose sides are on the core,
the slid circle and the translate of the same place.  A strand of the core may cross it away from
its short side.  These are the properties that the product of all these regions needs.

## Main results

* `FloerAnalysis.HS.SlideBase.IsTopRegion`: the properties.
-/

noncomputable section

open Set Function Complex HeegaardFloer HeegaardFloer.ClassMaslov Manifold3
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The region `X` with the short side `E` is a triangle at the tops in the place `l`, in the
chart `φ`: it lies in the skeleton and in the band of `l`, and its sides turn as those of a
triangle with straight sides. -/
structure IsTopRegion (η : ℝ) (l : Fin D.d) (X E : Set D.Surface) (Φ : D.Surface → ℂ)
    (Ψ : ℂ → D.Surface) (φ : OpenPartialHomeomorph D.Surface ℂ) : Prop where
  /-- It lies in the band. -/
  subset_band : X ⊆ B.shell l '' {p | |p.2| < 1}
  /-- It lies in the skeleton. -/
  subset_skeleton : X ⊆ B.skeleton
  /-- The conformal map. -/
  region : IsTriangleRegion X E
    (circleSet B.slidFamily ∪ circleSet (B.translateCurve η)) Φ Ψ
  /-- The short side is closed. -/
  isCompact_side : IsCompact E
  /-- It lies on the core, inside the region. -/
  side_subset : E ⊆ range (B.coreCurve l) ∩ X
  /-- The first vertex is on it. -/
  vertex_mem : Ψ (-I) ∈ E
  /-- The other strands of the cores in the region form a closed set. -/
  isClosed_rest : IsClosed ((circleSet B.coreCurve ∩ X) \ E)
  /-- The chart is holomorphic. -/
  mem_maximalAtlas : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface
  /-- The region lies in the chart. -/
  subset_source : X ⊆ φ.source
  /-- The vertex of the core and the translate is the top crossing. -/
  top : Ψ I = topPoint B.band 0 (0, η) l
  /-- The sides and their directions. -/
  edges : ∃ (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ), IsEdgeTurns φ Ψ (B.coreCurve l)
    (B.slidFamily l) (B.translateCurve η l) σa σb σc La Lb Lc

end FloerAnalysis.HS.SlideBase

end
