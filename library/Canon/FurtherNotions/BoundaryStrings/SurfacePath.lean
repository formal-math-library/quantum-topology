/-
Paths just above the surface of a lattice with smooth boundary.
-/
import Canon.FurtherNotions.BoundaryStrings.Region
import Canon.FurtherNotions.BoundaryStrings.StringPath
import Canon.FurtherNotions.BoundaryStrings.Subsystem

/-!
# Paths just above the boundary surface

A path just above the boundary surface of a lattice with smooth boundary threads no two-cell. On the
boundary of the thickened one-skeleton it is disjoint from the curves of the two-cells, and it lies
in a piece of the cut surface that faces the outside.

## Main definitions

* `FurtherNotions.BoundaryStrings.SurfacePath`: the paths just above the boundary surface.
* `FurtherNotions.BoundaryStrings.edgeChain`: the edges along which a curve runs, as a chain.
* `FurtherNotions.BoundaryStrings.SurfacePath.WindsOnce`: the closed paths that wind once.
-/

open CombinatorialMapB LatticeConjectures

namespace FurtherNotions.BoundaryStrings

universe u

/-- A path just above the boundary surface of a three-dimensional region `X`, which the lattice `S`
with the curves `L` fills. It is drawn in a family `K` of disjoint curves, in which `i p` is the
curve of the two-cell `p`, and runs along another curve `q` of `K` from its start. The two-cells
around the piece on which it lies are in the boundary of `X`, by
`FurtherNotions.BoundaryStrings.SurfacePath.exists_gap_boundary`. A string along such a path commutes
with the Hamiltonian except at its two ends
(`FurtherNotions.BoundaryStrings.SurfacePath.commutesExceptAt_op`).

By `isAbove` each point of the path lies in a gap between the curves of the two-cells that belongs
to a piece facing the outside of `X`. The sets of two-cells at its two ends are determined by the
path.

See more: kbs-three-dimensional-topological p.35
Convention: a path on the boundary of the thickened one-skeleton that meets no loop of a two-cell and lies on a piece facing the outside, so it is parallel to the boundary surface; it starts and ends on the middle of an edge and runs along no edge twice. -/
structure SurfacePath {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
    {Γ : CombinatorialMapB D V E F} {P Q : Type*} {L : PlaquetteCurves Γ P} {X : Type*}
    [TopologicalSpace X] (S : LatticeIn L X) (K : PlaquetteCurves Γ Q) (i : P → Q) (q : Q)
    extends StringPath K where
  /-- The two-cells that pass the source. -/
  sourceCells : Set P
  /-- The two-cells that pass the target. -/
  targetCells : Set P
  ne_curve : ∀ p, i p ≠ q
  start_eq : start = K.start q
  follows : start :: (inner ++ [stop]) = List.iterate K.next start (inner.length + 2)
  isAbove : ∃ f, IsSubsystem i L K f ∧ ∀ x ∈ start :: (inner ++ [stop]),
    ∃ g, (∀ j, f _ _ _ j < x.2.2.2 ↔ j.castSucc < g) ∧
      Quot.mk L.AreAdjacent ⟨x.1, x.2.1, x.2.2.1, g⟩ ∈ S.outside
  mem_sourceCells : ∀ p, p ∈ sourceCells ↔ source ∈ L.plaquetteVertices p
  mem_targetCells : ∀ p, p ∈ targetCells ↔ target ∈ L.plaquetteVertices p

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}

/-- The edges along which a curve runs, as an integral chain. The curve enters the hexagons at the
points `l`. At the dart `d` the chain counts how often the curve comes along the edge of `d` to the
vertex of `d`, less how often it runs along this edge the other way. -/
def edgeChain {mid : E → Bool → ℕ} {corner : D → ℕ} (l : List (Γ.SidePoint mid corner)) (d : D) :
    ℤ :=
  l.countP (fun x => x.2.1 = false ∧ x.1 = d) - l.countP fun x => x.2.1 = false ∧ x.1 = Γ.flip d

/-- The path is closed and winds once: some integral cocycle of the lattice, which vanishes on the
boundary of each two-cell, has the value one on it. In a lattice that fills a solid torus these are
the closed paths whose loop along the edges is homotopic to the core circle, run in one of the two
directions (`FurtherNotions.BoundaryStrings.SurfacePath.windsOnce_iff_homotopic`), or, equivalently,
generates the first homology
(`FurtherNotions.BoundaryStrings.SurfacePath.windsOnce_iff_span_clsMap_eq_top`).

See more: kbs-three-dimensional-topological p.34 ; kbs-three-dimensional-topological p.35
Convention: on a solid torus, whose first cohomology is infinite cyclic, these are the closed paths that go round the non-contractible cycle exactly once, in either direction; a meridian bounds a disc and does not count. -/
def SurfacePath.WindsOnce [DecidableEq V] {P Q : Type*} {L : PlaquetteCurves Γ P} {X : Type*}
    [TopologicalSpace X] {S : LatticeIn L X} {K : PlaquetteCurves Γ Q} {i : P → Q} {q : Q}
    (C : SurfacePath S K i q) : Prop :=
  C.stop = C.start ∧ ∃ w : D → ℤ, (∀ p, ∑ d, w d * edgeChain (L.loop p) d = 0) ∧
    ∑ d, w d * edgeChain (C.start :: C.inner) d = 1

end FurtherNotions.BoundaryStrings
