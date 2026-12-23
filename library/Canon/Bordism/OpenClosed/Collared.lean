/-
Open-closed cobordisms: compact oriented surfaces with corners, with two embedded ends.
-/
import Canon.Bordism.HalfLine
import Canon.Bordism.OpenClosed.Curve
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.HalfLine
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Open-closed cobordisms

An open-closed cobordism from a compact oriented one-manifold `X` to another one `Y` is a compact
oriented smooth surface with corners, whose boundary is made of a copy of `X`, read as incoming,
a copy of `Y`, read as outgoing, and a free boundary which meets these copies only in their end
points.

## Main definitions

* `OpenClosedBordism X Y`: an open-closed cobordism from `X` to `Y`; its fields
  `OpenClosedBordism.inEnd` and `OpenClosedBordism.outEnd` are the embeddings of `X` and `Y`.
* `OpenClosedBordism.inCollar`, `OpenClosedBordism.outCollar`: a choice of collars of the ends.
* `OpenClosedBordism.freeBoundary`: the free part of the boundary.
* `OpenClosedBordism.Equiv`: some orientation-preserving diffeomorphism commutes with the
  embeddings of `X` and `Y`.

## Implementation notes

A surface with corners is modelled on the product of two half lines. That `X` and `Y` are
embedded as unions of faces is expressed by the existence of collars of the two ends, which is
what gluing needs; no collar is part of a cobordism. The free boundary is not data: it is what is
left of the boundary.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

/-- The model with corners of a surface with corners: the product of two half lines. -/
abbrev Manifold.quarterPlane : ModelWithCorners ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) :=
  (𝓡∂ 1).prod (𝓡∂ 1)

/-- A point of a surface with corners is a corner point when both coordinates vanish in the chart
at the point. -/
def Manifold.IsCornerPoint {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W] (w : W) : Prop :=
  extChartAt Manifold.quarterPlane w w = 0

/-- An open-closed cobordism from the compact oriented one-manifold `X` to `Y`: a compact oriented
smooth surface with corners and two maps `inEnd : X → W` and `outEnd : Y → W` which embed `X` and
`Y` as disjoint unions of faces of its boundary. This is the condition `exists_collars`: the maps
extend to diffeomorphisms of `[0, ∞) × X` and `[0, ∞) × Y` onto disjoint open subsets; for the
product orientations the first preserves orientation and the second reverses it. Every corner of
the surface is an end point of one of the two ends. The rest of the boundary is the free boundary.

See more: lauda-pfeiffer-open-closed-strings p.15, moore-segal-dbranes-ktheory-2d-tft p.6
Convention: that the ends are embedded faces is said by the existence of collars, which every such face has, and no collar is data; the half line comes first in product orientations, so the boundary oriented outward normal first is `X` reversed and `Y` along its orientation; a single boundary label. -/
structure OpenClosedBordism (X Y : CompactOrientedCurve) where
  /-- The set of points of the surface. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace :
    ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) carrier]
  [isManifold : IsManifold Manifold.quarterPlane ∞ carrier]
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation Manifold.quarterPlane carrier
  /-- The embedding of the source as the incoming part of the boundary. -/
  inEnd : X.carrier → carrier
  /-- The embedding of the target as the outgoing part of the boundary. -/
  outEnd : Y.carrier → carrier
  /-- The two ends have collars with disjoint images; their first coordinate points into the
  surface. -/
  exists_collars : ∃ (a : EuclideanHalfSpace 1 × X.carrier → carrier)
      (b : EuclideanHalfSpace 1 × Y.carrier → carrier),
    (IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ a ∧ Function.Injective a ∧
        (BordismB.halfLine.prod X.orientation).Preserves orientation a ∧
        ∀ x, a (Manifold.halfLineMk 0, x) = inEnd x) ∧
      (IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ b ∧ Function.Injective b ∧
        (BordismB.halfLine.prod Y.orientation).Reverses orientation b ∧
        ∀ y, b (Manifold.halfLineMk 0, y) = outEnd y) ∧
      Disjoint (Set.range a) (Set.range b)
  corner_mem : ∀ w : carrier, Manifold.IsCornerPoint w →
    (∃ x ∈ (𝓡∂ 1).boundary X.carrier, inEnd x = w) ∨
      ∃ y ∈ (𝓡∂ 1).boundary Y.carrier, outEnd y = w

namespace OpenClosedBordism

variable {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)

instance : TopologicalSpace W.carrier := W.topologicalSpace

instance : T2Space W.carrier := W.t2Space

instance : CompactSpace W.carrier := W.compactSpace

instance : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W.carrier :=
  W.chartedSpace

instance : IsManifold Manifold.quarterPlane ∞ W.carrier := W.isManifold

/-- A collar of the incoming end, with image disjoint from that of `outCollar`. -/
def inCollar : EuclideanHalfSpace 1 × X.carrier → W.carrier :=
  W.exists_collars.choose

/-- A collar of the outgoing end, with image disjoint from that of `inCollar`. -/
def outCollar : EuclideanHalfSpace 1 × Y.carrier → W.carrier :=
  W.exists_collars.choose_spec.choose

/-- The chosen incoming collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inCollar :
    IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ W.inCollar :=
  W.exists_collars.choose_spec.choose_spec.1.1

/-- The chosen incoming collar is injective. -/
theorem injective_inCollar : Function.Injective W.inCollar :=
  W.exists_collars.choose_spec.choose_spec.1.2.1

/-- The chosen incoming collar preserves orientation. -/
theorem preserves_inCollar :
    (BordismB.halfLine.prod X.orientation).Preserves W.orientation W.inCollar :=
  W.exists_collars.choose_spec.choose_spec.1.2.2.1

/-- The chosen incoming collar starts on the incoming end. -/
theorem inCollar_zero (x : X.carrier) : W.inCollar (Manifold.halfLineMk 0, x) = W.inEnd x :=
  W.exists_collars.choose_spec.choose_spec.1.2.2.2 x

/-- The chosen outgoing collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_outCollar :
    IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ W.outCollar :=
  W.exists_collars.choose_spec.choose_spec.2.1.1

/-- The chosen outgoing collar is injective. -/
theorem injective_outCollar : Function.Injective W.outCollar :=
  W.exists_collars.choose_spec.choose_spec.2.1.2.1

/-- The chosen outgoing collar reverses orientation. -/
theorem reverses_outCollar :
    (BordismB.halfLine.prod Y.orientation).Reverses W.orientation W.outCollar :=
  W.exists_collars.choose_spec.choose_spec.2.1.2.2.1

/-- The chosen outgoing collar starts on the outgoing end. -/
theorem outCollar_zero (y : Y.carrier) : W.outCollar (Manifold.halfLineMk 0, y) = W.outEnd y :=
  W.exists_collars.choose_spec.choose_spec.2.1.2.2.2 y

/-- The chosen collars have disjoint images. -/
theorem disjoint_range : Disjoint (Set.range W.inCollar) (Set.range W.outCollar) :=
  W.exists_collars.choose_spec.choose_spec.2.2

/-- The free boundary of an open-closed cobordism: the boundary points which lie on neither end,
together with the end points of the intervals of the two ends.

See more: lauda-pfeiffer-open-closed-strings p.14, moore-segal-dbranes-ktheory-2d-tft p.6 -/
def freeBoundary : Set W.carrier :=
  Manifold.quarterPlane.boundary W.carrier \
      (W.inEnd '' (𝓡∂ 1).interior X.carrier ∪ W.outEnd '' (𝓡∂ 1).interior Y.carrier)

/-- Two open-closed cobordisms from `X` to `Y` are equivalent when some orientation-preserving
diffeomorphism between them commutes with the embeddings of `X` and of `Y`.

See more: lauda-pfeiffer-open-closed-strings p.14, moore-segal-dbranes-ktheory-2d-tft p.6 -/
def Equiv (W W' : OpenClosedBordism X Y) : Prop :=
  ∃ ψ : W.carrier ≃ₘ^∞⟮Manifold.quarterPlane, Manifold.quarterPlane⟯ W'.carrier,
    W.orientation.Preserves W'.orientation ψ ∧ (∀ x, ψ (W.inEnd x) = W'.inEnd x) ∧
      ∀ y, ψ (W.outEnd y) = W'.outEnd y

end OpenClosedBordism
