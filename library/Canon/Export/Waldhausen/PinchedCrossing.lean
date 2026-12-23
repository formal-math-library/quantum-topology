/-
Transversely crossing surfaces and pinched product regions between them.
-/
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Data.Sign.Defs
import Mathlib.Topology.UnitInterval

/-!
# Crossing surfaces and pinched product regions

Two surfaces cross transversely in a set `O` when they have bicollars there and their common part
is compact with a product neighbourhood in which the two bicollars are the coordinate lines.
They are transverse relative to an edge `h = 0` when their common part lies in the side `0 ≤ h`
and, along the common curves on the edge, the edge is a diagonal of the product neighbourhood.
A product region between them is an embedded product of a compact part of the first surface with
the unit interval, pinched over the boundary of that part: the first surface is its bottom and the
second its top.

## Main definitions

* `Export.SurfaceCrossing S T O`: the surfaces `S` and `T` cross transversely in `O`.
* `Export.SurfaceCrossing.IsTransverseRelEdge C h`: the crossing `C` is transverse relative to
  the edge `h = 0` of the side `0 ≤ h`.
* `Export.SurfaceCrossing.ProductRegion C`: a pinched product region between the surfaces.
-/

open Set Topology TopManifold

namespace Export

variable {X : Type*} [TopologicalSpace X]

/-- A **transverse crossing** of two surfaces `S` and `T` in the set `O`, with compatible
bicollars.  The traces `S ∩ O` and `T ∩ O` are surfaces without boundary, each with a bicollar in
`O`; their common part `S ∩ T ∩ O` is compact and has a product neighbourhood, an open embedding
of `(S ∩ T ∩ O) × ℝ × ℝ` extending the inclusion, in which the bicollar of `S` moves the first
coordinate alone and that of `T` the second.  So near the common part the surfaces are two
coordinate planes, and in a 3-manifold they meet transversely along closed curves.

The literature has no notion of exactly this shape.  These are chosen bicollars and a chosen product
neighbourhood of two transverse surfaces, and more is asked than transversality: the common part is
compact.  Where the common part is a curve, local transversality follows, which is a notion of the
literature (`Published2.IsLocallyTransverse`).

See more: standard textbooks
Convention: transversality is topological and witnessed by data, the bicollars and product neighbourhood, parametrised by the whole line; compactness of the common part is included; `O` is any set. -/
structure SurfaceCrossing (S T O : Set X) where
  /-- The trace of the first set is a surface. -/
  isSurface_left : IsTopologicalManifold 2 (S ∩ O : Set X)
  /-- The first surface has no boundary. -/
  boundary_left : boundary 2 (S ∩ O : Set X) = ∅
  /-- The trace of the second set is a surface. -/
  isSurface_right : IsTopologicalManifold 2 (T ∩ O : Set X)
  /-- The second surface has no boundary. -/
  boundary_right : boundary 2 (T ∩ O : Set X) = ∅
  /-- The bicollar of the first surface. -/
  left : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C((S ∩ O : Set X), X))
  /-- The bicollar of the second surface. -/
  right : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C((T ∩ O : Set X), X))
  /-- The product neighbourhood of the common part. -/
  tube : (S ∩ T ∩ O : Set X) × ℝ × ℝ → X
  /-- The common part is compact. -/
  isCompact_inter : IsCompact (S ∩ T ∩ O)
  /-- The product neighbourhood is openly embedded. -/
  isOpenEmbedding_tube : IsOpenEmbedding tube
  /-- The product neighbourhood extends the inclusion of the common part. -/
  tube_zero : ∀ p, tube (p, 0, 0) = p
  /-- The first bicollar stays in the set. -/
  range_left : range left.toFun ⊆ O
  /-- The second bicollar stays in the set. -/
  range_right : range right.toFun ⊆ O
  /-- In the product neighbourhood the first bicollar moves the first coordinate alone. -/
  left_tube : ∀ p a b, ∃ h : tube (p, 0, b) ∈ S ∩ O,
    left.toFun (⟨tube (p, 0, b), h⟩, a) = tube (p, a, b)
  /-- In the product neighbourhood the second bicollar moves the second coordinate alone. -/
  right_tube : ∀ p a b, ∃ h : tube (p, a, 0) ∈ T ∩ O,
    right.toFun (⟨tube (p, a, 0), h⟩, b) = tube (p, a, b)

namespace SurfaceCrossing

variable {S T O : Set X}

/-- The point of the first surface at the coordinate `b` over the point `p` of the common part. -/
def crossLeft (C : SurfaceCrossing S T O) (p : (S ∩ T ∩ O : Set X)) (b : ℝ) : (S ∩ O : Set X) :=
  ⟨C.tube (p, 0, b), (C.left_tube p 0 b).elim fun h _ => h⟩

/-- The point of the second surface at the coordinate `a` over the point `p` of the common
part. -/
def crossRight (C : SurfaceCrossing S T O) (p : (S ∩ T ∩ O : Set X)) (a : ℝ) :
    (T ∩ O : Set X) :=
  ⟨C.tube (p, a, 0), (C.right_tube p a 0).elim fun h _ => h⟩

/-- The crossing `C` is **transverse relative to the edge** `h = 0` of the side `0 ≤ h`: the
common part lies in the side; it is split into two clopen parts, on the edge and off it; and over
a point on the edge the edge is a diagonal `l a + r b = 0` of the product neighbourhood, with
`l, r = ±1`, and `h` has the sign of `l a + r b`.  So in the side the two surfaces have common
boundary curves on the edge, where surfaces and edge are pairwise transverse, and cross
transversely in curves off the edge.

The literature has no notion of this name.  The edge is not given as a surface: it is the zero set
of `h`, about which nothing is asked away from the common part.

See more: standard textbooks
Convention: this is transversality relative to the boundary, allowing common boundary curves; the side need not be a manifold elsewhere; `h` is any function and the signs are chosen point by point, being locally constant when `h` is continuous. -/
structure IsTransverseRelEdge (C : SurfaceCrossing S T O) (h : X → ℝ) : Prop where
  /-- The common part is in the side. -/
  nonneg : ∀ p : (S ∩ T ∩ O : Set X), 0 ≤ h p
  /-- The points of the common part on the edge are clopen in it. -/
  isClopen_edge : IsClopen {p : (S ∩ T ∩ O : Set X) | h p = 0}
  /-- Over a point on the edge the edge is a diagonal and the side one of its halves. -/
  exists_signs : ∀ p : (S ∩ T ∩ O : Set X), h p = 0 →
    ∃ l r : ℝ, (l = 1 ∨ l = -1) ∧ (r = 1 ∨ r = -1) ∧
      ∀ a b : ℝ, SignType.sign (h (C.tube (p, a, b))) = SignType.sign (l * a + r * b)

/-- A **pinched product region** between the two surfaces of the crossing `C`: an embedding in
`O` of the product of a compact part of `S ∩ O`, its base, with the unit interval, pinched to a
point over each point of the rim, the frontier of the base, which consists of common points of
the surfaces.  The bottom is the base by inclusion and the top lies in `T`.  Near the rim base and
top are the half bands with non-negative coordinate, identified by that coordinate, and off the
rim both bicollars point into the region.  These are parallel pieces of the two surfaces with
common boundary.

The literature has no notion of exactly this shape.  It has parallel pieces of two surfaces; that
the product follows the coordinates of the crossing in bands of one positive width, and lies on the
positive sides of the bicollars, is asked here in addition.

See more: standard textbooks
Convention: the product structure is data agreeing with the crossing coordinates near the rim; the region is on the positive sides of the bicollars, whose signs are free; the base may be empty, disconnected, no disc or without boundary; the open region may meet the surfaces. -/
structure ProductRegion (C : SurfaceCrossing S T O) where
  /-- The rim, over which the product is pinched. -/
  rim : Set (S ∩ T ∩ O : Set X)
  /-- The width of the bands in which the product structure agrees with the coordinates. -/
  width : ℝ
  /-- The width is positive. -/
  width_pos : 0 < width
  /-- The part of the first surface. -/
  base : Set (S ∩ O : Set X)
  /-- The base is compact. -/
  isCompact_base : IsCompact base
  /-- Near the rim the base is the half band of non-negative coordinate. -/
  mem_base_iff : ∀ p ∈ rim, ∀ b : ℝ, |b| < width → (C.crossLeft p b ∈ base ↔ 0 ≤ b)
  /-- The frontier of the base lies in the rim. -/
  frontier_base : frontier base ⊆ (C.crossLeft · 0) '' rim
  /-- The map of the product. -/
  map : base × unitInterval → X
  /-- The region has the quotient topology of the product. -/
  isQuotientMap : IsQuotientMap (rangeFactorization map)
  /-- The product is pinched over the rim and embedded otherwise. -/
  map_eq_map_iff : ∀ y y' t t',
    map (y, t) = map (y', t') ↔ y = y' ∧ (t = t' ∨ ∃ p ∈ rim, C.crossLeft p 0 = y)
  /-- The region lies in the set. -/
  range_map : range map ⊆ O
  /-- The bottom is the base by inclusion. -/
  map_zero : ∀ y, map (y, 0) = y
  /-- The top lies in the second surface. -/
  map_one : ∀ y, map (y, 1) ∈ T ∩ O
  /-- Near the rim the top is the half band of the second surface with the same coordinate. -/
  map_crossLeft : ∀ p ∈ rim, ∀ b : ℝ, |b| < width → ∀ hb : C.crossLeft p b ∈ base,
    map (⟨C.crossLeft p b, hb⟩, 1) = C.crossRight p b
  /-- Off the rim the bicollar of `S` enters the region on its positive side. -/
  left_mem : ∀ y : base, (∀ p ∈ rim, C.crossLeft p 0 ≠ y) →
    ∀ᶠ a in 𝓝[>] (0 : ℝ), C.left.toFun (y.1, a) ∈ range map
  /-- Off the rim the bicollar of `T` enters the region on its positive side. -/
  right_mem : ∀ y : base, (∀ p ∈ rim, C.crossLeft p 0 ≠ y) →
    ∀ᶠ a in 𝓝[>] (0 : ℝ), C.right.toFun (⟨map (y, 1), map_one y⟩, a) ∈ range map

end SurfaceCrossing

end Export
