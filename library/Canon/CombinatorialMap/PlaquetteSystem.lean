/-
Plaquettes of a three-dimensional lattice, drawn on the boundary of its thickened ribbon graph.
-/
import Canon.CombinatorialMap.Branching
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Sigma
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Plaquette systems on a ribbon graph

Let `Γ` be a trivalent ribbon graph, given as a combinatorial map, and `R` the oriented surface
with boundary that deformation retracts onto it. The thickening `R × [-1, 1]` is a union of
handlebodies with oriented boundary surface `S`, the double of `R`: a top sheet and a bottom
sheet glued along `∂R`. Cut `R` across the middle of each edge: a hexagon is left around each
vertex, whose sides are, counterclockwise, the middle of the edge of a dart `d`, the corner
between `d` and `rot d`, the middle of the edge of `rot d`, and so on.

A plaquette system is a family of disjoint simple closed curves on `S`, drawn in this
decomposition: the numbers of points in which they meet the middles of the edges on either sheet
and the corners, and in each of the two hexagons at a vertex a system of chords without crossings
that joins these points. Attaching a disc along each curve, and balls to the spheres left, gives
a three-manifold with a cellulation whose resolved one-skeleton is `Γ`, framed by `R`. Conversely
the resolved and framed one-skeleton of a cellulation of a closed oriented three-manifold whose
two-cells pass each edge at most once, with the loops parallel to the boundaries of the two-cells,
is of this form.

## Main definitions

* `CombinatorialMapB.PlaquetteSystem`: plaquette systems with plaquettes `P`.
* `CombinatorialMapB.PlaquetteSystem.IsCellulation`: every edge is on a two-cell and the Euler
  characteristic of the cell complex vanishes, so it is a closed oriented three-manifold.
-/

namespace CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Finite D]

/-- The number of points on a side of a hexagon: on the corner after the dart `d` (`c = true`),
or on the middle of the edge of `d` in the sheet `top`. -/
abbrev sidePoints (Γ : CombinatorialMapB D V E F) (mid : E → Bool → ℕ) (corner : D → ℕ) (d : D)
    (c top : Bool) : ℕ :=
  bif c then corner d else mid (Γ.edge d) top

/-- The points on the sides of the hexagons, as seen from each hexagon: `⟨d, c, top, i⟩` is the
point number `i`, counted counterclockwise, on the middle of the edge of `d` (`c = false`) or on
the corner after `d` (`c = true`), seen from the hexagon at the vertex of `d` in the sheet
`top`. -/
abbrev SidePoint (Γ : CombinatorialMapB D V E F) (mid : E → Bool → ℕ) (corner : D → ℕ) : Type u :=
  Σ d : D, Σ c : Bool, Σ top : Bool, Fin (Γ.sidePoints mid corner d c top)

variable {Γ : CombinatorialMapB D V E F} {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The point of the hexagon on the other side of a side point: across the middle of an edge the
hexagon at the other end in the same sheet, where the order is reversed, and across a corner the
hexagon at the same vertex in the other sheet, where the order, seen from above, is kept. -/
def joinPoint : Γ.SidePoint mid corner → Γ.SidePoint mid corner
  | ⟨d, true, top, i⟩ => ⟨d, true, !top, i⟩
  | ⟨d, false, top, i⟩ =>
    ⟨Γ.flip d, false, top, Fin.cast
      (congrArg (fun e => mid e top) ((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl))) i.rev⟩

variable [DecidableEq D]

/-- The number of legs of a trivalent vertex that are passed on the way counterclockwise round
its hexagon from the point `x` to the point `y`: `0`, `1`, `2` for points at successive darts,
and `3` when `y` comes before `x` at the same dart. -/
def legsPassed (x y : Γ.SidePoint mid corner) : ℕ :=
  if x.1 = y.1 then
    if toLex (y.2.1, (y.2.2.2 : ℕ)) < toLex (x.2.1, (x.2.2.2 : ℕ)) then 3 else 0
  else if Γ.rot x.1 = y.1 then 1 else 2

/-- The position of the point `y` on the boundary of a hexagon, counted counterclockwise from
the point `x`, in a linear order. -/
def arcPosition (x y : Γ.SidePoint mid corner) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  toLex (legsPassed x y, toLex (y.2.1, (y.2.2.2 : ℕ)))

/-- A plaquette system with plaquettes `P` on the ribbon graph `Γ`: the two-cells of a cellulation,
given on its resolved and framed trivalent one-skeleton by disjoint simple closed curves on the
boundary surface of the thickened graph, one for each two-cell.

* `trivalent`: three edges end at each vertex, as after resolving;
* `mid e top` and `corner d` count the points of the curves on the middle of the edge `e` in the
  sheet `top` and on the corner after the dart `d`;
* `chord` joins the points of each hexagon in pairs, without crossings;
* the curve of the plaquette `p` is the one through `start p`, which lies on the middle of an
  edge. A curve runs along each edge at most once, as the boundary of a closed two-cell does, and
  every point is on the curve of exactly one plaquette.

See more: walker-wang-3-1-tqfts p.14 ; kbs-three-dimensional-topological p.31 ; walker-wang-3-1-tqfts p.13
Convention: plaquettes (two-cells) are given on the resolved framed trivalent one-skeleton by their boundary loops, pushed to the boundary of the thickened graph in normal position: upper (over) and lower (under) hexagons, non-crossing chords. Regular cells: a loop passes an edge once. No manifold is assumed. -/
structure PlaquetteSystem (Γ : CombinatorialMapB D V E F) (P : Type*) where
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
  once : ∀ p m n, let x := (fun y => joinPoint (chord y))^[m] (start p)
    let y := (fun y => joinPoint (chord y))^[n] (start p)
    x.2.1 = false → y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y
  cover : ∀ x, ∃! p, ∃ n, (fun y => joinPoint (chord y))^[n] (start p) = x ∨
    (fun y => joinPoint (chord y))^[n] (start p) = chord x

namespace PlaquetteSystem

variable {P : Type*} (L : Γ.PlaquetteSystem P)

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

/-- Two gaps that bound the same piece of the complement of the curves for an evident reason:
they are the two sides of one gap, they follow each other round an end of a side, or they lie
just after a point and just before the other end of its chord. -/
def AreAdjacent (a b : L.Gap) : Prop :=
  b = L.joinGap a ∨
    (∃ d top, a = ⟨d, false, top, Fin.last _⟩ ∧ b = ⟨d, true, top, 0⟩) ∨
    (∃ d top, a = ⟨d, true, top, Fin.last _⟩ ∧ b = ⟨Γ.rot d, false, top, 0⟩) ∨
    ∃ x, a = ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩ ∧
      b = ⟨(L.chord x).1, (L.chord x).2.1, (L.chord x).2.2.1, (L.chord x).2.2.2.castSucc⟩

/-- A plaquette system is a cellulation of a closed oriented three-manifold when every edge is
on a two-cell and the complex `K` made of the graph, a disc on each curve and a cone on each piece
of the boundary surface cut along the curves has Euler characteristic zero. The surface has Euler
characteristic `2 (V - E)`, so with the discs the pieces have `2 (V - E + P)` in all, at most `2`
each; hence `V - E + P - C = 0`, `C` the number of pieces, says that each piece is planar and its
cone a ball, which is the classical criterion for such a complex to be a manifold.

See more: thurston-gt3m-notes p.11 ; kbs-three-dimensional-topological p.55
Convention: every edge is on a two-cell and V − E + P − C = 0, C the number of pieces of the cut boundary surface: the classical criterion for the glued complex to be a manifold, the same as each piece being planar (each three-cell a ball). The sets counted are finite, as D is; connectedness is not asked. -/
def IsCellulation : Prop :=
  (∀ e, ∃ top, L.mid e top ≠ 0) ∧
    Nat.card V + Nat.card P = Nat.card E + Nat.card (Quot L.AreAdjacent)

end PlaquetteSystem

end CombinatorialMapB
