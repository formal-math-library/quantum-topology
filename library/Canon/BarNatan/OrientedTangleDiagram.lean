/-
Oriented tangle diagrams in a disk.
-/
import Canon.BarNatan.TangleDiagram

/-!
# Oriented tangle diagrams in a disk

## Main definitions

* `BarNatan.OrientedTangleDiagram`: records of oriented tangle diagrams in a based disk whose
  ends are incoming or outgoing as prescribed by a string of in and out symbols.
* `BarNatan.OrientedTangleDiagram.sign`, `BarNatan.OrientedTangleDiagram.numNegative`,
  `BarNatan.OrientedTangleDiagram.numPositive`: the sign of a crossing and the numbers of negative
  and positive crossings.
* `BarNatan.OrientedTangleDiagram.Iso`: two records of one oriented tangle diagram.
-/

namespace BarNatan

/-- A record of an oriented tangle diagram in a based disk whose ends are incoming or outgoing as
prescribed by the string `s` of in and out symbols, read counterclockwise from the base point,
`true` standing for in.  It is a record of a tangle diagram together with the directions of all
its strands.  The strands through marked points are directed by `start`: `start x` tells whether
the strand is directed away from the marked point `x`, which is an end of the diagram or a dart
of a crossing; an arc between marked points is directed from one of its ends to the other, a
strand arrives at a crossing on one side and leaves it on the opposite side, and a strand is
directed away from an end exactly when it enters the disk there.  The closed curves without
crossings are directed by `left`: `left l` is the region that lies on the left of the closed
curve `l` when it is run through in its direction, which is one of the two regions that the
curve separates.

See more: bar-natan-tangles-cobordisms p.22
Convention: `true` stands for the symbol in, and `start x` holds iff the strand is directed away from the marked point `x`: into the disk at an end, out of the crossing at a dart; a closed curve without crossings is directed by the region on its left. -/
structure OrientedTangleDiagram (s : List Bool) extends TangleDiagram s.length where
  /-- Whether the strand is directed away from this marked point. -/
  start : ArcEnd (Fin numCrossings) (fun _ => 4) s.length → Bool
  /-- An arc starts at exactly one of its two ends. -/
  start_pair : ∀ x, start (arcs.pair x) = !start x
  /-- A strand leaves a crossing opposite to where it arrives. -/
  start_opp : ∀ (c : Fin numCrossings) (p : Fin 4),
    start (Sum.inr ⟨c, p + 2⟩) = !start (Sum.inr ⟨c, p⟩)
  /-- A strand enters the disk at the ends labelled in. -/
  start_outer : ∀ q, start (Sum.inl q) = s.get q
  /-- The region on the left of a closed curve without crossings, run through in its
  direction. -/
  left : Fin arcs.loops → Fin regions
  /-- The region on the left of a closed curve is one of the two regions that it separates. -/
  left_mem : ∀ l, left l ∈ sides l

namespace OrientedTangleDiagram

variable {s : List Bool}

/-- The sign of a crossing of an oriented tangle diagram: `+1` at a positive crossing, where the
direction of the under strand is obtained from that of the over strand by a counterclockwise
quarter turn, and `-1` at a negative crossing.

See more: bar-natan-tangles-cobordisms p.6
Convention: the darts `0`, `1`, `2`, `3` of a crossing run counterclockwise, the strand through the darts `1` and `3` passes over iff `oddOver`, and `start` holds at a dart iff the strand leaves the crossing there. -/
def sign (T : OrientedTangleDiagram s) (c : Fin T.numCrossings) : ℤ :=
  if (T.start (Sum.inr ⟨c, 0⟩) == T.start (Sum.inr ⟨c, 1⟩)) != T.oddOver c then 1 else -1

/-- The number of negative crossings of an oriented tangle diagram.

See more: bar-natan-tangles-cobordisms p.6 -/
def numNegative (T : OrientedTangleDiagram s) : ℕ :=
  (Finset.univ.filter fun c => T.sign c = -1).card

/-- The number of positive crossings of an oriented tangle diagram.

See more: bar-natan-tangles-cobordisms p.6 -/
def numPositive (T : OrientedTangleDiagram s) : ℕ :=
  (Finset.univ.filter fun c => T.sign c = 1).card

/-- Two records of one oriented tangle diagram: they differ by a renumbering `e` of the
crossings together with a rotation `r c` of the numbering of the four darts at each crossing
`c`, by a renumbering `eL` of the closed curves without crossings and by a renumbering `eR` of
the regions, which carry arcs to arcs, over strands to over strands, directions to directions,
the regions at the marked points and at the base point of the disk to the regions there, and
the closed curves to closed curves with the same sides and the same side on the left.

See more: bar-natan-tangles-cobordisms p.22 -/
def Iso (T T' : OrientedTangleDiagram s) : Prop :=
  ∃ (e : Fin T.numCrossings ≃ Fin T'.numCrossings) (r : Fin T.numCrossings → Fin 4)
    (eL : Fin T.arcs.loops ≃ Fin T'.arcs.loops) (eR : Fin T.regions ≃ Fin T'.regions),
    (∀ x, T'.arcs.pair (TangleDiagram.relabel e r x) =
      TangleDiagram.relabel e r (T.arcs.pair x)) ∧
    (∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3))) ∧
    (∀ x, T'.start (TangleDiagram.relabel e r x) = T.start x) ∧
    (∀ x, T'.region (TangleDiagram.relabel e r x) = eR (T.region x)) ∧
    T'.base none = eR (T.base none) ∧
    (∀ l, T'.sides (eL l) = (T.sides l).map eR) ∧
    ∀ l, T'.left (eL l) = eR (T.left l)

/-- The table of the directions of the strands of a diagram with `k` ends and `n` crossings as a
function on its marked points, which are numbered in one list: first the ends, then the four
darts of each crossing in turn. -/
def tableStart (k n : ℕ) (t : Fin (k + n * 4) → Bool) :
    ArcEnd (Fin n) (fun _ => 4) k → Bool :=
  fun x => t (TangleDiagram.pointEquiv k n x)

end OrientedTangleDiagram

end BarNatan
