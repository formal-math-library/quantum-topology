import Canon.Diagram.RecordCode

/-!
# Link diagrams as words

A computational problem about links takes a link diagram as its input, written as a word over a
finite alphabet.  This file fixes that word for the combinatorial diagrams `Diagram.PD`, which are
undirected labelled planar graphs, with or without directions of their components.  The word is over
Mathlib's machine alphabet `Computability.Γ'`, a list of binary numerals separated by commas
(`Complexity.natListCode`).

* `Diagram.PD.code D`: the word of a diagram without directions: the number of crossings, the gluing
  of the darts, the over bits, and one numeral for each component without crossings.
* `Diagram.PD.code D o`: the word of a diagram with directions `o` of its components, written by
  the records of its crossings, with their signs (`Diagram.PD.recordCode`).

A diagram with `n` crossings and no other component is written with `O(n log n)` symbols.  Without
directions the word determines the diagram; see `Canon/Diagram/Code/Sanity.lean`.
-/

namespace Diagram

namespace PD

open Computability

/-- The position of a dart in the list of all darts of a diagram: the dart `(c, i)` has the
position `4 * c + i`. -/
def dartIndex (D : PD) (d : D.Dart) : ℕ := 4 * d.1.val + d.2.val

/-- The darts of a diagram, listed by increasing position: crossing by crossing, and at each
crossing in the order `0`, `1`, `2`, `3`. -/
def dartList (D : PD) : List D.Dart :=
  (List.finRange D.numCrossings).flatMap fun c => [(c, 0), (c, 1), (c, 2), (c, 3)]

/-- The list of numbers that records a diagram: the number of crossings; then for each dart, in the
order of `dartList`, the position of the dart at the other end of its arc; then for each crossing
the bit `oddOver`, as `0` or `1`; then one `0` for each component without crossings. -/
def codeList (D : PD) : List ℕ :=
  D.numCrossings :: (D.dartList.map (fun d => D.dartIndex (D.edge d)) ++
    (List.finRange D.numCrossings).map (fun c => (D.oddOver c).toNat) ++
    List.replicate D.loops 0)

/-- The word that gives a link diagram to a machine.

The diagram may have directions `o` of its components.  With them the word is that of the
planar-diagram code of `(D, o)`, `Diagram.PD.recordCode`.  Without, it holds the labelled planar
graph alone, in binary numerals, each followed by a comma: the number `n` of vertices; for each of
the `4 n` edge ends, vertex by vertex in cyclic order, the position of the other end of its edge; for
each vertex, `1` if its second and fourth ends are over and `0` if they are under; one `0` for each
loop.  This word determines the graph; it has `O(n log n)` symbols if there is no loop.

See more: burton-homfly-pt-fpt p.2
See more: hass-lagarias-pippenger-complexity p.8
See more: lackenby-algorithms-3-manifold-theory p.3
See more: hass-lagarias-pippenger-complexity p.3
Convention: an oriented diagram has its PD code, `recordCode`. An undirected one (HLP p.8) has no PD code, but a lossless bit format, none fixed (Burton p.2, Lackenby p.3): vertex count, each ordered end's partner, an over bit per vertex, one numeral per loop; no directions, edge names or signs. -/
def code (D : PD) (o : Option D.Orientation := none) : List Γ' :=
  match o with
  | some o => D.recordCode o
  | none => Complexity.natListCode D.codeList

end PD

end Diagram
