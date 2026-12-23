/-
Open-closed Riemann surfaces: compact oriented surfaces whose boundary is cut into string
boundaries and labelled boundary-sector curves.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.UnitInterval

/-!
# Open-closed Riemann surfaces

An open-closed topological field theory in two dimensions lives on compact oriented surfaces
with boundary whose boundary is cut into finitely many oriented pieces of two kinds.  A *string
boundary* is a whole circle of the boundary (a closed string) or a segment of it (an open
string).  A *boundary-sector curve* is a circle or a segment of the boundary that bears a label
`a` taken from a set `L` of boundary sectors: the part of the edge on which the boundary
condition `a` holds.  String boundaries and boundary-sector curves alternate along a boundary
circle that is cut into segments, and an open string boundary inherits a label at each of its
two ends from the curve it meets there.

## Main definitions

* `OpenClosedBorderedSurface L`: a compact oriented surface with such a cut of its boundary.
* `OpenClosedBorderedSurface.IsOpenStringBoundary S i a b`: the piece `i` is an open string
  boundary that runs from a curve labelled `a` to a curve labelled `b`.
* `OpenClosedBorderedSurface.IsDiffeomorphic S S'`: the two surfaces are the same up to an
  orientation-preserving diffeomorphism that matches pieces, orientations and labels.

## Implementation notes

No piece is parametrised.  A piece is a subset of the surface with its orientation
(`OpenClosedBorderedSurface.Piece`): a circle bears a mark which tells whether its orientation
is the one the oriented surface gives to its boundary or the opposite one, and a segment is
oriented by the order of its two ends.  An orientation-preserving diffeomorphism respects both
kinds of mark, so `OpenClosedBorderedSurface.Piece.map` moves a piece with its orientation.
-/

open Set
open scoped Manifold ContDiff

universe u v w

/-- An oriented piece of the boundary of an oriented surface `W`: the set of its points, with
either the mark of a circle (`Sum.inl true` when its orientation is the one which the surface
gives to its boundary, `Sum.inl false` when it is the opposite one) or the two ends
`Sum.inr (x, y)` of a segment, which is oriented from `x` to `y`. -/
abbrev OpenClosedBorderedSurface.Piece (W : Type u) : Type u := Set W × (Bool ⊕ W × W)

namespace OpenClosedBorderedSurface.Piece

variable {W : Type u} {W' : Type v}

/-- The set of points of a piece. -/
def carrier : Piece W → Set W
  | (P, _) => P

/-- The ends of a piece: a circle has none, a segment has two. -/
def ends : Piece W → Set W
  | (_, .inl _) => ∅
  | (_, .inr (x, y)) => {x, y}

/-- The piece is a piece of a cut of the set `F`: a circle is a whole connected component of
`F`, and a segment lies in `F` and is the image of a topological embedding of the unit interval
which starts at its first end and stops at its second end. -/
def IsPieceOf [TopologicalSpace W] (F : Set W) : Piece W → Prop
  | (C, .inl _) => ∃ x ∈ F, connectedComponentIn F x = C
  | (I, .inr (x, y)) => I ⊆ F ∧
      ∃ γ : unitInterval → W, Topology.IsEmbedding γ ∧ range γ = I ∧ γ 0 = x ∧ γ 1 = y

/-- The image of a piece under a map: the image of its set of points, with the same mark for a
circle and the images of the two ends, in the same order, for a segment. -/
def map (f : W → W') : Piece W → Piece W'
  | (C, .inl ε) => (f '' C, .inl ε)
  | (I, .inr (x, y)) => (f '' I, .inr (f x, f y))

end OpenClosedBorderedSurface.Piece

/-- An **open-closed Riemann surface** with boundary sectors labelled by `L`: a compact oriented
surface `W` with boundary, together with a cut of its boundary into `n` oriented pieces.

* Each piece is a whole circle of the boundary or a segment in the boundary
  (`OpenClosedBorderedSurface.Piece.IsPieceOf`), and the pieces cover the boundary.
* The piece `i` is a *string boundary* when `label i = none`: a closed string boundary if it is
  a circle, an open one if it is a segment.  It is a *boundary-sector curve* bearing the label
  `a` when `label i = some a`.
* Two different pieces meet at most in ends of segments, and only a string boundary with a
  boundary-sector curve.  Each end of a segment lies on another piece.  Hence each end of an
  open string boundary lies on one boundary-sector curve, a segment, whose label it takes
  (`OpenClosedBorderedSurface.IsOpenStringBoundary`), and each end of such a curve is an end of
  an open string boundary.

Two such surfaces are the same when `OpenClosedBorderedSurface.IsDiffeomorphic` holds.

See more: lazaroiu-open-closed-tft-2d p.5
See more: lazaroiu-open-closed-tft-2d p.4
See more: lazaroiu-open-closed-tft-2d p.5
Convention: the surface is a smooth compact oriented surface with boundary, without a chosen complex structure, as surfaces are compared by orientation-preserving diffeomorphisms; a circle is oriented by a mark relative to the boundary orientation, a segment by the order of its two ends. -/
structure OpenClosedBorderedSurface (L : Type w) where
  /-- The surface. -/
  W : Type u
  [topologicalSpace : TopologicalSpace W]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) W]
  [isManifold : IsManifold (𝓡∂ 2) ∞ W]
  [compactSpace : CompactSpace W]
  [t2Space : T2Space W]
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡∂ 2) W
  /-- The number of pieces into which the boundary is cut. -/
  n : ℕ
  /-- The pieces of the boundary, with their orientations. -/
  piece : Fin n → OpenClosedBorderedSurface.Piece W
  /-- The label of a boundary-sector curve; the value is `none` on a string boundary. -/
  label : Fin n → Option L
  /-- Each piece is a whole circle of the boundary or a segment in the boundary. -/
  isPieceOf : ∀ i, (piece i).IsPieceOf ((𝓡∂ 2).boundary W)
  /-- The pieces cover the boundary. -/
  boundary_subset : (𝓡∂ 2).boundary W ⊆ ⋃ i, (piece i).carrier
  /-- Two different pieces meet at most in ends, and then one of them is a string boundary and
  the other one a boundary-sector curve. -/
  meet : ∀ i j, i ≠ j → ∀ z ∈ (piece i).carrier ∩ (piece j).carrier,
    z ∈ (piece i).ends ∧ (label i = none ↔ label j ≠ none)
  /-- Each end of a segment lies on another piece. -/
  ends_subset : ∀ i, ∀ z ∈ (piece i).ends, ∃ j, j ≠ i ∧ z ∈ (piece j).carrier

namespace OpenClosedBorderedSurface

variable {L : Type w}

section Instances

variable (S : OpenClosedBorderedSurface.{u} L)

instance : TopologicalSpace S.W := S.topologicalSpace

instance : ChartedSpace (EuclideanHalfSpace 2) S.W := S.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ S.W := S.isManifold

instance : CompactSpace S.W := S.compactSpace

instance : T2Space S.W := S.t2Space

end Instances

/-- The piece `i` of the surface `S` is an **open string boundary** which runs from a
boundary-sector curve with the label `a` to one with the label `b`: it is a string boundary, it
is a segment, its first end lies on a piece labelled `a` and its second end on a piece labelled
`b`.  The two labels are determined by the piece.

See more: lazaroiu-open-closed-tft-2d p.5
Convention: the labels are listed in the direction of the segment, first the label at the end where it starts, then the label at the end where it stops. -/
def IsOpenStringBoundary (S : OpenClosedBorderedSurface.{u} L) (i : Fin S.n) (a b : L) : Prop :=
  S.label i = none ∧ ∃ I x y, S.piece i = (I, Sum.inr (x, y)) ∧
    (∃ j, x ∈ (S.piece j).carrier ∧ S.label j = some a) ∧
      ∃ j, y ∈ (S.piece j).carrier ∧ S.label j = some b

/-- Two open-closed Riemann surfaces are **equivalent**, that is, they are regarded as the same
surface: there is a diffeomorphism `f` from the first surface onto the second which preserves
the orientation and carries the cut of the boundary of the first to that of the second.  The
pieces correspond one to one under `f`, each with its orientation (the mark of a circle, the
order of the ends of a segment), a string boundary to a string boundary and a boundary-sector
curve to one with the same label.

See more: lazaroiu-open-closed-tft-2d p.5
Convention: the pieces are matched by some bijection of their indices, so the order in which the pieces are listed does not matter. -/
def IsDiffeomorphic (S S' : OpenClosedBorderedSurface.{u} L) : Prop :=
  ∃ f : S.W ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.W, S.orientation.Preserves S'.orientation f ∧
    ∃ σ : Fin S.n ≃ Fin S'.n, ∀ i, (S.piece i).map f = S'.piece (σ i) ∧
      S.label i = S'.label (σ i)

end OpenClosedBorderedSurface
