/-
The round circle of the cube as a knot of the 3-sphere, with its vertical tube.
-/
import Canon.Lemmas.Knot.VerticalTube
import Canon.Lemmas.RibbonGraph.RoundAnnulus

/-!
# The round knot of the 3-sphere and its vertical tube

The round circle of the cube, read in the 3-sphere through the inverse stereographic projection,
is a knot `CGP.roundLink` of the 3-sphere, and the vertical tube of the circle is a tube
`CGP.roundLinkTube` of it which preserves orientation; its parallels are the vertical push-offs
of the circle.

This file contains lemmas and the auxiliary objects they are about.
-/

open Set Metric RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

/-- The round circle of the cube, read in the 3-sphere: a knot of the 3-sphere. -/
def roundLink : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Knot.VerticalTube.circle.toSphere

/-- The vertical tube of the round circle of the cube, read in the 3-sphere: a tube of the round
circle whose parallels are the vertical push-offs of the circle. -/
def roundLinkTube : Knot.Tube roundLink :=
  Knot.VerticalTube.tube.toSphere

/-- The tube `roundLinkTube` sends `p` to the point `Knot.stereoInv (Knot.VerticalTube.tubeFun p)`
of the 3-sphere. -/
theorem roundLinkTube_apply (i : Fin 1) (p : ℝ × ℂ) :
    roundLinkTube i p = Knot.stereoInv (Knot.VerticalTube.tubeFun p) := rfl

/-- At a real disc coordinate `c`, the point of the tube at the angle `θ` is the point of the
round circle of parameter `θ / 2π`, pushed upwards by `c`, read in the 3-sphere through the
inverse stereographic projection. -/
theorem roundLinkTube_ofReal_stereoInv (i : Fin 1) (θ c : ℝ) :
    roundLinkTube i (θ, (c : ℂ)) =
      Knot.stereoInv
        !₂[(roundStrand (θ / (2 * Real.pi)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ))).1,
          (roundStrand (θ / (2 * Real.pi)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ))).2.1,
          (roundStrand (θ / (2 * Real.pi)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ))).2.2] := by
  rw [roundLinkTube_apply]
  congr 1
  have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := mul_div_cancel₀ _ (by positivity)
  simp [Knot.VerticalTube.tubeFun, roundStrand, e]

/-- The tube of the round circle preserves orientation. -/
theorem preservesOrientation_roundLinkTube :
    roundLinkTube.PreservesOrientation (Manifold.sphereOrientation 3) :=
  Knot.VerticalTube.preservesOrientation_toSphere

end CGP
