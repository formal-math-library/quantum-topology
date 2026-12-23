/-
Shaded planar tangles whose distinguished intervals may lie in regions of either shading.
-/
import Canon.PlanarAlgebra.Shaded.Tangle
import Canon.Skein.Planar.Tangle

/-!
# Shaded planar tangles up to diffeomorphism

A shaded planar tangle is a picture in the unit disc: internal discs, strings between marked points
of the discs, a shading of the regions and a distinguished interval on the boundary of every disc.
In Jones's planar operad the distinguished intervals lie in white regions. For subfactors which need
not be extremal they may lie in shaded regions as well, and the colour of a disc says in which kind
of region its interval lies. Tangles are compared by diffeomorphisms of the unit disc.

The pictures `ShadedPlanar.Picture` are tangles in standard form, and their planar isotopy
`ShadedPlanar.Isotopic` is given by moves.

## Main definitions

* `FurtherNotions.ShadedTangle`: shaded planar tangles.
* `FurtherNotions.ShadedTangle.colour`: the colour of a disc.
* `FurtherNotions.ShadedTangle.Diffeomorphic`: a diffeomorphism carries one tangle onto another one.
-/

open Set Metric PlanarAlgebra

noncomputable section

namespace FurtherNotions

/-- A **shaded planar tangle**: discs, marked points and strings, a shading of the regions for which
two distinct regions with meeting closures have different shadings, and a distinguished interval on
the boundary circle of every disc, between two neighbouring marked points. The interval may lie in a
region of either shading. For a disc without marked points it is the whole circle.

See more: jones-penneys-embedding-theorem-finite p.8
See more: jones-planar-algebras-i p.2 -/
structure ShadedTangle where
  /-- The discs, marked points and strings. -/
  diagram : PlanarDiagram
  /-- The union of the shaded regions. -/
  shaded : Set ℂ
  /-- The shaded set lies in the complement of the strings and the internal discs. -/
  shaded_sub : shaded ⊆ diagram.complement
  /-- The shaded set is a union of regions. -/
  shaded_union : ∀ x ∈ shaded, connectedComponentIn diagram.complement x ⊆ shaded
  /-- Two distinct regions with meeting closures have different shadings. -/
  alternate : ∀ x ∈ diagram.complement, ∀ y ∈ diagram.complement,
    connectedComponentIn diagram.complement x ≠ connectedComponentIn diagram.complement y →
    (closure (connectedComponentIn diagram.complement x) ∩
      closure (connectedComponentIn diagram.complement y)).Nonempty → (x ∈ shaded ↔ y ∉ shaded)
  /-- The distinguished interval of each disc. -/
  interval : Fin (diagram.n + 1) → Set ℂ
  /-- The distinguished interval is a part of the boundary circle between marked points. -/
  interval_spec : ∀ i, ∃ z ∈ diagram.chart i '' sphere 0 1 \ ↑(diagram.marks i),
    interval i = connectedComponentIn (diagram.chart i '' sphere 0 1 \ ↑(diagram.marks i)) z

namespace ShadedTangle

open Classical in
/-- The colour of a disc of a shaded planar tangle: whether its distinguished interval lies in a
shaded region, and half the number of its marked points.

See more: jones-morrison-snyder-index-5 p.12 -/
def colour (T : ShadedTangle) (i : Fin (T.diagram.n + 1)) : ShadedPlanar.Colour :=
  (decide (T.interval i ⊆ closure T.shaded), T.diagram.colour i)

/-- Two shaded planar tangles are **diffeomorphic** when an orientation-preserving diffeomorphism of
the plane carries one onto the other: the discs in their order, with their marked points and
distinguished intervals, the union of the strings and the shaded set. The outer discs are both the
closed unit disc, so the diffeomorphism preserves its boundary; it may move the internal discs.

See more: jones-planar-algebras-i p.3 -/
def Diffeomorphic (T S : ShadedTangle) : Prop :=
  ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ T.diagram.n = S.diagram.n ∧
    (∀ (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)), (i : ℕ) = (j : ℕ) →
      φ '' T.diagram.disc i = S.diagram.disc j ∧ φ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j) ∧
        φ '' T.interval i = S.interval j) ∧
    φ '' T.diagram.curves.support = S.diagram.curves.support ∧ φ '' T.shaded = S.shaded

end ShadedTangle

end FurtherNotions

end
