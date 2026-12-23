/-
The stereographic cube of the 3-sphere over the half-space.
-/
import Canon.Lemmas.CGP.Modification.SphereClass
import Canon.Lemmas.CGP.PresentationDiffeomorphic
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph

/-!
# The stereographic cube of the 3-sphere over the half-space

The inverse stereographic projection is an oriented coordinate cube of the 3-sphere charted over
the half-space.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB RibbonSkein AlgebraicTopology
  QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The inverse stereographic projection, into the 3-sphere charted over the half-space. -/
def halfSpaceStereo (p : ℝ × ℝ × ℝ) :
    Manifold.OverHalfSpace 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
    (stereoCoords p)

/-- The inverse stereographic projection parametrises an oriented coordinate cube of the 3-sphere
charted over the half-space. -/
theorem isOrientedCube_halfSpaceStereo :
    IsOrientedCube (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3))
      halfSpaceStereo :=
  isOrientedCube_stereoCoords.comp_diffeomorph _ preserves_diffeomorph_overHalfSpace_sphere

/-- The inverse stereographic projection into the 3-sphere charted over the half-space is
injective. -/
theorem injective_halfSpaceStereo : Function.Injective halfSpaceStereo :=
  (Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).injective.comp
    injective_stereoCoords

end CGP
