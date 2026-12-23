/-
The preferred closure of a knot exterior.
-/
import Canon.InstantonFloer.Admissible.KnotData

/-!
# The preferred closure of a knot exterior

The canonical grading modulo two of the instanton homology of a knot is read on the preferred
closure, the one that attaches `F × S¹` to the exterior for a surface `F` of genus one with one
boundary circle, along the meridian and the longitude of a Seifert surface.

## Main definitions

* `GaugeAnalysis.IsPreferredClosure G`: the closure is the preferred one.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace GaugeAnalysis

/-- The loops `a` and `b` are freely homotopic inside the set `S`. -/
def LoopsHomotopicIn {Y : Type*} [TopologicalSpace Y] (S : Set Y) (a b : Circle → Y) : Prop :=
  ∃ H : C(unitInterval × Circle, Y),
    range H ⊆ S ∧ (∀ z, H (0, z) = a z) ∧ ∀ z, H (1, z) = b z

/-- The closure of the exterior of a knot in the closed oriented 3-manifold `(Z, oZ)` is the
preferred one: the sutured manifold is the exterior of the knot with two meridional sutures, the
auxiliary surface is an annulus, the identification of the two tori keeps the meridian, that is, the
two edges of each meridional annulus are freely homotopic in the surface of the closure, and the
Seifert surface is capped off inside the closure, so that the identification keeps its longitude
too.  For a knot that bounds a surface `Σ` the closure is preferred if and only if its closed
manifold is the exterior with `F × S¹` attached for a punctured torus `F`, meridian to the circle
factor and longitude of `Σ` to `∂F`, and the capped surface has the class of `Σ ∪ F`:
`ComplementaryLemmas.PreferredClosure.isPreferredClosure_iff_union`, and up to diffeomorphism
`ComplementaryLemmas.PreferredClosure.isPreferredClosure_tfae`.  The closed manifolds of the preferred
closures are exactly the exteriors with `F × S¹` attached in this way
(`ComplementaryLemmas.PreferredClosure.exists_isPreferredClosure_iff`).

See more: kronheimer-mrowka-instanton-floer-homology p.6 ; kronheimer-mrowka-instanton-floer-homology p.7
Convention: for knots, the case `r = 1`; the attached piece is recognised in the sutured presentation, up to isotopy of the gluing of the two tori; as the fibre over one of the capped dual is a closed surface, the two ends of the longitude of the Seifert surface close up to one circle. -/
def IsPreferredClosure {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1}
    {oZ : Manifold.Orientation (𝓡 3) Z} (G : Sutured.KnotClosure K oZ) : Prop :=
  G.closure.genusT = 0 ∧ (∀ i,
    LoopsHomotopicIn G.closure.surface (fun z => G.closure.inclM (G.sutures.collar i (z, 1)))
      fun z => G.closure.inclM (G.sutures.collar i (z, -1))) ∧
    G.closure.IsSeifertCapping K G.inclusion G.seifertSurface G.cappedDual oZ ∧
    G.sutures.IsKnotExterior K G.inclusion oZ

end GaugeAnalysis

end
