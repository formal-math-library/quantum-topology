/-
The inverse stereographic projection as a coordinate cube of the 3-sphere.
-/
import Canon.Lemmas.Skein.RibbonSkein.Sphere

/-!
# The inverse stereographic projection as a coordinate cube

## Main definitions and results

* `CGP.stereoCoords`: the inverse stereographic projection in coordinates, an oriented
  coordinate cube of the 3-sphere and an open embedding of space.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB RibbonSkein AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

/-- The inverse stereographic projection, in the coordinates of space. -/
def stereoCoords (p : ℝ × ℝ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.stereoInv (Skein.ofCoords3 p)

/-- The inverse stereographic projection, in the coordinates of space, is injective. -/
theorem injective_stereoCoords : Function.Injective stereoCoords :=
  injective_stereoInv_ofCoords3

/-- The inverse stereographic projection parametrises an oriented coordinate cube of the
3-sphere. -/
theorem isOrientedCube_stereoCoords :
    IsOrientedCube (Manifold.sphereOrientation 3) stereoCoords :=
  isOrientedCube_stereoInv

/-- The inverse stereographic projection, in the coordinates of space, is an open embedding. -/
theorem isOpenEmbedding_stereoCoords : Topology.IsOpenEmbedding stereoCoords := by
  have he : Topology.IsOpenEmbedding (Skein.ofCoords3 : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :=
    (Homeomorph.mk ⟨Skein.ofCoords3, Knot.coords3, Skein.coords3_ofCoords3,
      Skein.ofCoords3_coords3⟩ Skein.ofCoords3.continuous Knot.coords3.continuous).isOpenEmbedding
  exact Knot.isOpenEmbedding_stereoInv.comp he

end CGP
