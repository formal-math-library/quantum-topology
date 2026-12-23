/-
Knotted trivalent graphs in the 3-sphere.
-/
import Canon.Knot.LocallyPlanar
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Knotted trivalent graphs

A knotted trivalent graph is a trivalent graph with a ribbon structure, embedded in the
3-sphere.  The ribbon is a surface built of a disc for every vertex and of a band for every
edge, and the graph is its core.  The embedded ribbon is the framing: a band may turn about its
core any number of half turns, so that the ribbon need not be orientable.  The pieces of the
ribbon are piecewise smoothly immersed, as smooth and piecewise linear ones are, and the ribbon
is locally flat.

## Main definitions

* `Knot.KnottedTrivalentGraph`: a knotted trivalent graph in the 3-sphere, given by its vertex
  discs, its edge bands and its closed bands.

The 3-sphere is the unit sphere of `ℝ⁴`.
-/

open Set Metric Filter
open scoped Topology ContDiff

namespace Knot

/-- The map `f`, on points with the coordinates `φ` in the plane, is piecewise smoothly immersed:
near every point of the plane finitely many closed convex sets cover the plane, and on each of
them `f` is a map of the plane that is smooth with injective differential there.  A smooth
immersion needs one set, a piecewise linear one finitely many polygons. -/
def IsPiecewiseImmersed {Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Y → ℝ × ℝ) (f : Y → E) : Prop :=
  ∀ p : ℝ × ℝ, ∃ 𝒦 : Finset (Set (ℝ × ℝ)), (⋃ K ∈ 𝒦, K) ∈ 𝓝 p ∧
    ∀ K ∈ 𝒦, IsClosed K ∧ Convex ℝ K ∧ ∃ F : ℝ × ℝ → E, ∀ y, φ y ∈ K →
      F (φ y) = f y ∧ ContDiffAt ℝ ∞ F (φ y) ∧ Function.Injective (fderiv ℝ F (φ y))

/-- A **knotted trivalent graph**: a ribbon trivalent graph embedded in the 3-sphere, the unit
sphere of `ℝ⁴`.

It has `nV` vertices, `nE` edges and `nC` closed components without vertices; the edge `i` has
the ends `ends (i, false)`, `ends (i, true)`, and each vertex is an end exactly three times.
The ribbon consists of

* a disc `disc v` per vertex: an embedded square `[-1, 1]²`;
* a band `band i` per edge: an embedded `[0, 1] × [-1, 1]` with ends `{0} × [-1, 1]`,
  `{1} × [-1, 1]` on the boundaries of the discs of its two ends;
* a closed band `ring j` per closed component: `ℝ × [-1, 1]` wound once around by
  `(t + 1, s) ∼ (t, twist j * s)`, an annulus or, for `twist j = -1`, a Möbius band.

All pieces are pairwise disjoint, except that bands meet discs in their ends only.
The core is the graph, the ribbon its framing; no orientation of it is asked.
It is tame: each piece is smoothly immersed on locally finitely many closed convex parts, and
each point of the ribbon has a chart in which it is planar.

See more: ohtsuki-problems-invariants p.161
See more: ohtsuki-problems-invariants p.161
Convention: the ribbon is given by parametrised pieces (vertex discs, edge bands, closed bands) and is itself the framing, a half-integer framing being a band closed with a half turn; tame means each piece is piecewise smoothly immersed (as smooth and PL ones are) and the ribbon is locally flat. -/
structure KnottedTrivalentGraph where
  /-- The number of vertices. -/
  nV : ℕ
  /-- The number of edges between vertices. -/
  nE : ℕ
  /-- The number of closed components without vertices. -/
  nC : ℕ
  /-- The vertices at the two ends of an edge. -/
  ends : Fin nE × Bool → Fin nV
  /-- Every vertex is trivalent. -/
  card_ends : ∀ v, Nat.card {p // ends p = v} = 3
  /-- The disc of a vertex. -/
  disc : Fin nV → C(closedBall (0 : ℝ × ℝ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  /-- The band of an edge. -/
  band : Fin nE → C(unitInterval × Icc (-1 : ℝ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  /-- The band of a closed component. -/
  ring : Fin nC → C(ℝ × Icc (-1 : ℝ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  /-- The sign with which a closed band closes up: `1` for an annulus, `-1` for a Möbius band. -/
  twist : Fin nC → ℤˣ
  /-- A closed band closes up after one turn, with its sign. -/
  ring_periodic : ∀ j t (s s' : Icc (-1 : ℝ) 1), (s' : ℝ) = ((twist j : ℤ) : ℝ) * s →
    ring j (t + 1, s) = ring j (t, s')
  /-- The two ends of a band lie on the boundaries of the discs of the two ends of its edge. -/
  band_end : ∀ i b s, ∃ p : closedBall (0 : ℝ × ℝ) 1, ‖(p : ℝ × ℝ)‖ = 1 ∧
    disc (ends (i, b)) p = band i (if b then 1 else 0, s)
  /-- The discs are embedded and pairwise disjoint. -/
  injective_disc : Function.Injective fun q : Fin nV × closedBall (0 : ℝ × ℝ) 1 => disc q.1 q.2
  /-- The bands are embedded and pairwise disjoint. -/
  injective_band :
    Function.Injective fun q : Fin nE × (unitInterval × Icc (-1 : ℝ) 1) => band q.1 q.2
  /-- The closed bands are embedded, once around, and pairwise disjoint. -/
  injOn_ring : InjOn (fun q : Fin nC × (ℝ × Icc (-1 : ℝ) 1) => ring q.1 q.2)
    {q | q.2.1 ∈ Ico (0 : ℝ) 1}
  /-- A band meets the discs in its two ends only. -/
  disc_eq_band : ∀ v p i q, disc v p = band i q → q.1 = 0 ∨ q.1 = 1
  /-- The closed bands are disjoint from the discs. -/
  disc_ne_ring : ∀ v p j q, disc v p ≠ ring j q
  /-- The closed bands are disjoint from the bands. -/
  band_ne_ring : ∀ i p j q, band i p ≠ ring j q
  /-- A disc is piecewise smoothly immersed. -/
  isPiecewiseImmersed_disc : ∀ v, IsPiecewiseImmersed Subtype.val
    fun p => (disc v p : EuclideanSpace ℝ (Fin 4))
  /-- A band is piecewise smoothly immersed. -/
  isPiecewiseImmersed_band : ∀ i, IsPiecewiseImmersed
    (fun q : unitInterval × Icc (-1 : ℝ) 1 => ((q.1 : ℝ), (q.2 : ℝ)))
    fun q => (band i q : EuclideanSpace ℝ (Fin 4))
  /-- A closed band is piecewise smoothly immersed. -/
  isPiecewiseImmersed_ring : ∀ j, IsPiecewiseImmersed
    (fun q : ℝ × Icc (-1 : ℝ) 1 => (q.1, (q.2 : ℝ)))
    fun q => (ring j q : EuclideanSpace ℝ (Fin 4))
  /-- The embedding is tame: near each of its points the ribbon lies in a plane of a chart of the
  sphere. -/
  isLocallyPlanar :
    IsLocallyPlanar ((⋃ v, range (disc v)) ∪ (⋃ i, range (band i)) ∪ ⋃ j, range (ring j))

end Knot
