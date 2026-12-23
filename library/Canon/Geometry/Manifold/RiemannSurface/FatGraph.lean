import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homotopy.Contractible
import Canon.Geometry.Manifold.RiemannSurface

/-!
# Oriented fat graphs on a Riemann surface

A finite oriented graph drawn on a compact connected Riemann surface with marked points: the
vertices are distinct points, the links are arcs that meet only at shared end-points, the cyclic
order of the link ends at every vertex is the one in which a small positively oriented circle
around the vertex meets them, and the graph cuts the surface into contractible regions, each with
at most one marked point. No marked point is on the graph.

## Main definitions

* `RiemannSurface.OrientedFatGraph S P V L`: the oriented fat graphs on `S`, with marked points
  `P`, vertices `V` and links `L`.
-/

open Set

namespace RiemannSurface

variable {S V L : Type*}

/-- The vertex at which the end `h` of a link lies: the start `source l` of the link for
`h = (l, false)`, its finish `target l` for `h = (l, true)`. -/
def endVertex (source target : L → V) (h : L × Bool) : V :=
  if h.2 then target h.1 else source h.1

/-- The end `h` of a link, run from its vertex: `arc l` itself for `h = (l, false)`, and `arc l`
backwards for `h = (l, true)`. -/
def endCurve (arc : L → ℝ → S) (h : L × Bool) (s : ℝ) : S :=
  if h.2 then arc h.1 (1 - s) else arc h.1 s

/-- The drawing of a graph: its vertices together with its arcs. -/
def drawing (point : V → S) (arc : L → ℝ → S) : Set S :=
  range point ∪ ⋃ l, arc l '' Icc 0 1

/-- The angle, taken in `(0, 2π]`, by which the nonzero number `u` is turned in the positive
sense to point along `w`. -/
noncomputable def positiveAngle (u w : ℂ) : ℝ :=
  toIocMod Real.two_pi_pos 0 (w / u).arg

/-- An oriented fat graph on the compact connected Riemann surface `S` with the finite set `P` of
marked points, with vertices `V` and links `L`: an oriented finite graph drawn on `S`, with the
cyclic order `next` of the link ends at its vertices. The vertices are drawn at distinct points
and the links along arcs that meet only at shared end-points; `next` is the order in which the
ends at a vertex are met going once around it in the positive sense; every region into which the
drawing cuts `S` (a plaquette) is contractible, the marked points lie in plaquettes, and no
plaquette contains two of them.
The ends of the link `l` are `(l, false)` at `source l` and `(l, true)` at `target l`, so a loop
has two ends at its vertex.
Convention: the order is read in every chart of the atlas around the vertex, on all small circles: `t h < 1 / 2` is where the end `h` first meets the circle of radius `r`, and `next h` is the end met first when turning on from there counterclockwise; no marked point is on the graph, since each of them is to lie inside a plaquette.
See more: standard textbooks
See more: alekseev-grosse-schomerus-i p.8 -/
structure OrientedFatGraph (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] [ConnectedSpace S] (P : Finset S) (V L : Type*) [Finite V] [Finite L] where
  /-- The vertex at which a link starts. -/
  source : L → V
  /-- The vertex at which a link ends. -/
  target : L → V
  /-- The point of the surface at which a vertex is drawn. -/
  point : V → S
  point_injective : Function.Injective point
  /-- The arc along which a link is drawn, run over `[0, 1]` from its start to its end. -/
  arc : L → ℝ → S
  continuousOn_arc : ∀ l, ContinuousOn (arc l) (Icc 0 1)
  arc_zero : ∀ l, arc l 0 = point (source l)
  arc_one : ∀ l, arc l 1 = point (target l)
  injOn_arc : ∀ l, InjOn (arc l) (Ioo 0 1)
  arc_ne_point : ∀ l, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v, arc l s ≠ point v
  arc_ne_arc : ∀ l l', l ≠ l' → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo (0 : ℝ) 1, arc l s ≠ arc l' s'
  /-- The cyclic order at the vertices: the end that follows a given end at its vertex. -/
  next : Equiv.Perm (L × Bool)
  next_spec : ∀ (v : V) (e : OpenPartialHomeomorph S ℂ), e ∈ atlas ℂ S → point v ∈ e.source →
    ∃ ε > 0, ∀ r ∈ Ioo 0 ε, ∃ t : L × Bool → ℝ, ∀ h, endVertex source target h = v →
      (0 < t h ∧ t h < 1 / 2 ∧ (∀ s ∈ Icc 0 (t h), endCurve arc h s ∈ e.source) ∧
        (∀ s ∈ Ico 0 (t h), ‖e (endCurve arc h s) - e (point v)‖ < r) ∧
        ‖e (endCurve arc h (t h)) - e (point v)‖ = r) ∧
      endVertex source target (next h) = v ∧
      ∀ h', endVertex source target h' = v → h' ≠ h →
        positiveAngle (e (endCurve arc h (t h)) - e (point v))
            (e (endCurve arc (next h) (t (next h))) - e (point v)) ≤
          positiveAngle (e (endCurve arc h (t h)) - e (point v))
            (e (endCurve arc h' (t h')) - e (point v))
  contractible_plaquette : ∀ x ∉ drawing point arc,
    ContractibleSpace (connectedComponentIn (drawing point arc)ᶜ x)
  /-- The marked points are not on the graph, so that each of them lies in a plaquette. -/
  marked_notMem : ∀ p ∈ P, p ∉ drawing point arc
  marked_eq : ∀ p ∈ P, ∀ q ∈ P, q ∈ connectedComponentIn (drawing point arc)ᶜ p → p = q

end RiemannSurface
