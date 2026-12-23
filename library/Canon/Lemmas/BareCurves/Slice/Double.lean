/-
Lemmas only: complex structures on the double of a surface with boundary.
-/
import Canon.Lemmas.BareCurves.Double
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.Manifold.ComplexModel

/-!
# Complex structures on the double

A surface with boundary is a part of its double.  So isomorphisms of complex structures of the
surface are holomorphic maps to the double, with the boundary on the seam.

## Main definitions

* `BareCurves.Double.seam`: the image of the boundary.
* `BareCurves.Double.upperStructure`: a complex structure of the surface, on the first copy.

This file contains definitions for lemmas only.
-/

open Manifold Set
open StatementNotions.OpenModuli (toComplex)
open scoped ContDiff

noncomputable section

namespace BareCurves.Double

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

variable (S) in
/-- The image of the boundary in the double. -/
def seam : Set (Double S) :=
  upper '' (𝓡∂ 2).boundary S

variable [BorderedRiemannSurface S]

open Classical in
/-- The complex structure `j` on the first copy, and multiplication by `i` off it. -/
def upperStructure (j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EndoField ℂ (Double S) := fun x =>
  if x ∈ range upper then
    ((toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp ((j (fold x)).comp
      (toComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) : ℂ →L[ℝ] ℂ)
  else (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)

end BareCurves.Double
