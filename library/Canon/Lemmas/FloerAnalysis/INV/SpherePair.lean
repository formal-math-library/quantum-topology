/-
Two crossing circles on the sphere.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCircles

/-!
# Sphere pairs

A sphere pair is a pointed diagram on the sphere with two basepoints, whose lower and whose upper
circle are the round circles about `-1 / 2` and `1 / 2` of a disc, one basepoint at the centre of
the disc and the other one outside its part of radius two.  The two circles cross twice.

## Main definitions

* `FloerAnalysis.INV.IsSpherePair`: the diagrams.

## Main results

* `FloerAnalysis.INV.IsSpherePair.d_eq_one`: there is one circle of each family.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

/-- A sphere pair: genus zero, two basepoints, the circles the round circles about `-1 / 2` and
`1 / 2` of a disc and the basepoints its centre and a point outside its part of radius two. -/
structure IsSpherePair (D : PointedDiagram) : Prop where
  /-- The surface is a sphere. -/
  genus_eq : D.genus = 0
  /-- There are two basepoints. -/
  k_eq : D.k = 2
  /-- The disc with the circles and the basepoints. -/
  exists_disc : ∃ (ψ : ℂ → D.Surface) (O : Set ℂ) (q : D.Surface),
    BP.IsDisc ψ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧
      (∀ i, range (D.lower i) = range (BP.discCircle ψ (-(1 / 2)))) ∧
      (∀ i, range (D.upper i) = range (BP.discCircle ψ (1 / 2))) ∧
      range D.w = {ψ 0, q} ∧ q ∉ ψ '' closedBall (0 : ℂ) 2

namespace IsSpherePair

variable {D : PointedDiagram}

/-- A sphere pair has one circle of each family. -/
theorem d_eq_one (h : IsSpherePair D) : D.d = 1 := by
  have := D.d_add_one
  rw [h.genus_eq, h.k_eq] at this
  omega

end IsSpherePair

end FloerAnalysis.INV
