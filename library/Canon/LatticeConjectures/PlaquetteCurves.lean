/-
The two-cells of an arbitrary cellulation, drawn on the boundary of the thickened ribbon graph.
-/
import Canon.CombinatorialMap.PlaquetteSystem

/-!
# Plaquette curves

The resolved and framed one-skeleton of a cellulation of an oriented three-manifold is a
trivalent ribbon graph `Γ`, and every two-cell gives a closed curve on the boundary surface of
the thickened graph. The surface is cut into hexagons, two at each vertex, as for
`CombinatorialMapB.PlaquetteSystem`, and the curves are recorded by their points on the sides of
the hexagons and by the chords that join them.

The boundary of a two-cell may run along one edge several times, in either direction, as it does
in the cellulation of a lens space or of a torus by few cells: a curve may meet the middle of an
edge any number of times. A plaquette system is the same thing with every curve meeting every
edge at most once, as it does when the cellulation is regular.

## Main definitions

* `LatticeConjectures.PlaquetteCurves`: families of plaquette curves.
* `LatticeConjectures.PlaquetteCurves.IsCellulation`: they cellulate a closed manifold.
-/

open CombinatorialMapB

namespace LatticeConjectures

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D]

/-- The curves of the plaquettes `P`, the two-cells of a cellulation, on the boundary surface of
the thickened trivalent ribbon graph `Γ`, which is the resolved and framed one-skeleton.

* `mid e top` and `corner d` count the points of all the curves on the middle of the edge `e` in
  the sheet `top` and on the corner after the dart `d`;
* `chord` joins the points in the boundary of each hexagon in pairs, without crossings, so the
  curves are simple and disjoint;
* the curve of the plaquette `p` is the one through `start p`, a point on the middle of an edge,
  and every point lies on the curve of exactly one plaquette.

A curve may pass an edge several times.

See more: walker-wang-3-1-tqfts p.14 ; kbs-three-dimensional-topological p.31 ; walker-wang-3-1-tqfts p.13
Convention: two-cells are given by their boundary loops on the boundary of the thickened resolved framed one-skeleton, upper sheet over, lower under; a loop may repeat edges, so cells need not be embedded closed discs; every loop runs along some edge; no manifold is assumed. -/
structure PlaquetteCurves (Γ : CombinatorialMapB D V E F) (P : Type*) where
  /-- Three edges end at each vertex, as after the vertices of the lattice are resolved. -/
  trivalent : Γ.IsTrivalent
  /-- The number of points on the middle of an edge in each sheet. -/
  mid : E → Bool → ℕ
  /-- The number of points on a corner. -/
  corner : D → ℕ
  /-- The other end of the chord at a point. -/
  chord : Equiv.Perm (Γ.SidePoint mid corner)
  /-- The point at which the curve of a plaquette starts. -/
  start : P → Γ.SidePoint mid corner
  chord_chord : ∀ x, chord (chord x) = x
  chord_ne : ∀ x, chord x ≠ x
  chord_vert : ∀ x, Γ.vert (chord x).1 = Γ.vert x.1
  chord_sheet : ∀ x, (chord x).2.2.1 = x.2.2.1
  noncrossing : ∀ x z, Γ.vert z.1 = Γ.vert x.1 → z.2.2.1 = x.2.2.1 → z ≠ x →
    arcPosition x z < arcPosition x (chord x) → arcPosition x (chord z) < arcPosition x (chord x)
  start_mid : ∀ p, (start p).2.1 = false
  cover : ∀ x, ∃! p, ∃ n, (fun y => joinPoint (chord y))^[n] (start p) = x ∨
    (fun y => joinPoint (chord y))^[n] (start p) = chord x

namespace PlaquetteCurves

variable {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)

/-- The next point of a curve after `x`: along the chord at `x`, then into the next hexagon. -/
def next (x : Γ.SidePoint L.mid L.corner) : Γ.SidePoint L.mid L.corner :=
  joinPoint (L.chord x)

/-- The points at which the curve of the plaquette `p` enters a hexagon, in order from its
start. -/
noncomputable def loop (p : P) : List (Γ.SidePoint L.mid L.corner) :=
  List.iterate L.next (L.start p) (Function.minimalPeriod L.next (L.start p))

/-- The intervals into which the points cut the sides of the hexagons: `⟨d, c, top, i⟩` lies
before the point `i` of its side. -/
abbrev Gap : Type u :=
  Σ d : D, Σ c : Bool, Σ top : Bool, Fin (Γ.sidePoints L.mid L.corner d c top + 1)

/-- The gap on the other side of a gap, in the neighbouring hexagon. -/
def joinGap : L.Gap → L.Gap
  | ⟨d, true, top, i⟩ => ⟨d, true, !top, i⟩
  | ⟨d, false, top, i⟩ =>
    ⟨Γ.flip d, false, top, Fin.cast
      (congrArg (fun e => L.mid e top + 1) ((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl))) i.rev⟩

/-- Two gaps that bound the same piece of the surface cut along the curves for an evident reason:
they are the two sides of one gap, they follow each other round an end of a side, or they lie
just after a point and just before the other end of its chord. -/
def AreAdjacent (a b : L.Gap) : Prop :=
  b = L.joinGap a ∨
    (∃ d top, a = ⟨d, false, top, Fin.last _⟩ ∧ b = ⟨d, true, top, 0⟩) ∨
    (∃ d top, a = ⟨d, true, top, Fin.last _⟩ ∧ b = ⟨Γ.rot d, false, top, 0⟩) ∨
    ∃ x, a = ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩ ∧
      b = ⟨(L.chord x).1, (L.chord x).2.1, (L.chord x).2.2.1, (L.chord x).2.2.2.castSucc⟩

/-- Some curve has a passage from the leg of the dart `d` to another leg of the same vertex: it
comes in at the middle of `d` and, after changing sheets at any number of corners, goes out at
the middle of another dart. -/
def HasPassage (d : D) : Prop :=
  ∃ x n, x.2.1 = false ∧ x.1 = d ∧ (∀ k < n, (L.chord (L.next^[k] x)).2.1 = true) ∧
    (L.chord (L.next^[n] x)).2.1 = false ∧ (L.chord (L.next^[n] x)).1 ≠ d

/-- The plaquette curves come from a cellulation of a closed oriented three-manifold: the link of
every vertex is connected and the complex made of the thickened graph, a disc on each curve and a
cone on each piece of the surface cut along the curves has Euler characteristic zero.

The link of a vertex has the three legs as points and the passages of the curves from leg to leg
as arcs, so it is connected when every leg has a passage to another one; then every edge is on a
two-cell and the corners of the three-cells at the vertex are discs. As the pieces have Euler
characteristic `2 (V - E + P)` in all and at most `2` each, `V - E + P - C = 0`, with `C` the
number of pieces, says that each piece is a planar surface, whose cone after filling in the discs
is a ball.

See more: thurston-gt3m-notes p.11 ; kbs-three-dimensional-topological p.55
Convention: the link graph of each vertex is connected (so every edge is on a two-cell) and V − E + P − C = 0, C the number of pieces of the cut surface: the Euler criterion for a manifold, equivalently every three-cell is a ball; the sets counted are finite, as D is; connectedness of the manifold is not asked. -/
def IsCellulation : Prop :=
  (∀ d, L.HasPassage d) ∧
    Nat.card V + Nat.card P = Nat.card E + Nat.card (Quot L.AreAdjacent)

end PlaquetteCurves

end LatticeConjectures
