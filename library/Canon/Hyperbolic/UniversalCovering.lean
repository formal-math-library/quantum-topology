/-
Universal coverings of a pointed space, given with their groups of covering transformations.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.StructureTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Quotient

/-!
# Universal coverings

A universal covering of a space `X` with a base point is a covering map onto `X` from a simply
connected space `E`, together with a base point of `E` over that of `X`. Its covering
transformations form a group `Γ` that acts on `E`, and `X` is the orbit space `E/Γ`. This file
records a universal covering in this form, so that maps on the universal cover of `X` and
homomorphisms from its group of covering transformations, such as developing maps and
holonomies, can be spoken of for any space `X`.

## Main definitions

* `Hyperbolic.UniversalCovering X`: a universal covering of `X` with base points and with its
  group of covering transformations: a simply connected space `E`, a group `Γ` acting on `E` by
  covering transformations, a homeomorphism from `X` onto the orbit space `E/Γ`, and base points
  of `X` and of `E`, the second over the first.
* `Hyperbolic.UniversalCovering.proj C`: the covering projection `E → X`.
* `Hyperbolic.CompleteStructure.universalCovering S`: hyperbolic 3-space `H³` as the universal
  covering of a space with the complete hyperbolic structure `S`, with the group of `S` as group
  of covering transformations and the point `(0, 1)` as base point.
-/

namespace Hyperbolic

universe u v

/-- A universal covering of the topological space `X` with base points, given together with its
group of covering transformations: a space `E`, a group `Γ` acting on `E`, a homeomorphism from
`X` onto the orbit space `E/Γ`, a base point `base` of `X` and a base point `basePoint` of `E`,
such that

* the orbit map `E → E/Γ` is a quotient covering map for the action of `Γ`: each element of `Γ`
  acts continuously, and every point of `E` has a neighbourhood that no element of `Γ` other
  than `1` maps to a set meeting it;
* `E` is simply connected;
* the point `basePoint` lies over `base`.

The covering projection `p ↦ homeomorph.symm ⟦p⟧` from `E` to `X` is then a covering map whose
fibres are the orbits of `Γ`, the group `Γ` is the group of all covering transformations, and it
is isomorphic to the opposite of the fundamental group of `X` at `base`. When `X` is locally
path-connected, every covering space of `X` with a point over `base` receives exactly one map of
covering spaces from `E` that maps `basePoint` to that point.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.25.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Definitions 2.2 and 7.4;
Sutherland, 18.786 Number Theory II, Lecture 2, Definition 2.7; Malkiewich, Spectra and stable
homotopy theory
Convention: the covering is given as an orbit space: the covering space, the action of its group of covering transformations and a homeomorphism from `X` onto the orbit space; the covering map is the orbit map followed by the inverse homeomorphism; `X` need not be locally path-connected. -/
structure UniversalCovering (X : Type u) [TopologicalSpace X] where
  /-- The covering space. -/
  E : Type v
  /-- The topology of the covering space. -/
  [topologicalSpace : TopologicalSpace E]
  /-- The group of covering transformations. -/
  Γ : Type v
  /-- The group structure of the covering transformations. -/
  [group : Group Γ]
  /-- The action of the covering transformations on the covering space. -/
  [mulAction : MulAction Γ E]
  /-- The identification of `X` with the orbit space. -/
  homeomorph : X ≃ₜ MulAction.orbitRel.Quotient Γ E
  /-- The orbit map is a covering map whose covering transformations are those of `Γ`. -/
  isQuotientCoveringMap : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ E)) Γ
  /-- The covering space is simply connected. -/
  simplyConnectedSpace : SimplyConnectedSpace E
  /-- The base point of `X`. -/
  base : X
  /-- The base point of the covering space. -/
  basePoint : E
  /-- The base point of the covering space lies over the base point of `X`. -/
  homeomorph_base : homeomorph base = Quotient.mk _ basePoint

namespace UniversalCovering

variable {X : Type u} [TopologicalSpace X]

/-- The topology of the covering space of a universal covering. -/
instance instTopologicalSpaceE (C : UniversalCovering X) : TopologicalSpace C.E :=
  C.topologicalSpace

/-- The group structure of the covering transformations of a universal covering. -/
instance instGroupΓ (C : UniversalCovering X) : Group C.Γ :=
  C.group

/-- The action of the covering transformations of a universal covering on its covering space. -/
instance instMulActionΓE (C : UniversalCovering X) : MulAction C.Γ C.E :=
  C.mulAction

/-- The covering projection `E → X` of a universal covering: a point of the covering space is
sent to the point of `X` that corresponds to its orbit under `Γ`. -/
def proj (C : UniversalCovering X) : C.E → X :=
  fun p => C.homeomorph.symm (Quotient.mk _ p)

end UniversalCovering

variable {X : Type u} [TopologicalSpace X]

/-- The orbit map of `H³` under the group of a complete hyperbolic structure is a quotient
covering map: the group acts on `H³` by covering transformations. -/
theorem CompleteStructure.isQuotientCoveringMap_quotientMk (S : CompleteStructure X) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel S.Γ UpperHalfSpace)) S.Γ :=
  (IsQuotientCoveringMap.homeomorph_comp_iff S.homeomorph.symm).1 S.proj_isQuotientCoveringMap

/-- Hyperbolic 3-space `H³` as the universal covering of the hyperbolic 3-manifold `X` that the
structure `S` presents as the orbit space `H³/Γ`. Since `Γ` acts freely and properly
discontinuously by isometries, the projection `S.proj` of `H³` onto `X` is a covering projection;
its covering space `H³` is simply connected, and `Γ`, acting by its isometries, is the group of
covering transformations, hence the opposite of the fundamental group of `X`. The homeomorphism
from `X` onto the orbit space is that of `S`, the base point of `H³` is the point `(0, 1)`, and
the base point of `X` is its image under the projection.

See more: purcell-hyperbolic-knot-theory p.99 ; thurston-gt3m-notes p.113
Convention: the hyperbolic manifold is of dimension three, given as an orbit space `H³/Γ` with free and properly discontinuous action as in Proposition 5.10, and `Γ` may reverse orientation; the base point of `H³`, which the sources do not name, is `(0, 1)`, any other giving an isomorphic covering. -/
@[reducible] noncomputable def CompleteStructure.universalCovering (S : CompleteStructure X) :
    UniversalCovering X where
  E := UpperHalfSpace
  Γ := S.Γ
  homeomorph := S.homeomorph
  isQuotientCoveringMap := S.isQuotientCoveringMap_quotientMk
  simplyConnectedSpace := inferInstance
  base := S.homeomorph.symm (Quotient.mk _ (UpperHalfSpace.mk 0 1 one_pos))
  basePoint := UpperHalfSpace.mk 0 1 one_pos
  homeomorph_base := S.homeomorph.apply_symm_apply _

end Hyperbolic
