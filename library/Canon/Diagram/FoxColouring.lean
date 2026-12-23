/-
Fox colourings of link diagrams and their number.
-/
import Canon.Diagram.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fox colourings of link diagrams

An arc of a link diagram is a piece of a strand that runs from one undercrossing to the next; it
may pass over any number of crossings on its way.  A Fox colouring modulo `p` gives every arc a
colour in `ℤ/p` in such a way that at each crossing the colours of the two arcs that end there
add up to twice the colour of the arc that passes over.  The colourings modulo `p` form a module
over `ℤ/p`, and their number is an invariant of the link.

## Main definitions

* `Diagram.PD.FoxColouring D p`: the Fox colourings modulo `p` of the diagram `D`.
* `Diagram.PD.numFoxColourings D p`: the number of Fox colourings modulo `p` of `D`, the constant
  colourings included.
-/

namespace Diagram

namespace PD

/-- A Fox colouring modulo `p` of the link diagram `D`: a colour in `ℤ/p` for every arc of `D`,
such that at each crossing the colours of the two arcs that end there add up to twice the colour
of the arc that passes over.  Colourings that use a single colour are allowed.

The colour of an arc is recorded at each of the darts it runs through, and each component without
crossings, being an arc by itself, has a colour of its own.  The two darts joined by an edge lie
on one arc, and so do the two darts of the overcrossing strand at a crossing; at the two darts of
the undercrossing strand two arcs end, and the dart next to them belongs to the overcrossing
strand.

See more: ohtsuki-problems-invariants p.81
Convention: colours sit on darts and on components without crossings instead of arcs; constant colourings count as colourings; `p` is any natural number, and for `p = 0` the colours are integers. -/
@[ext]
structure FoxColouring (D : PD) (p : ℕ) where
  /-- The colour of the arc through a dart. -/
  dart (d : D.Dart) : ZMod p
  /-- The colour of a component without crossings. -/
  loop (i : Fin D.loops) : ZMod p
  /-- The two darts of an edge have the same colour. -/
  dart_edge : ∀ d, dart (D.edge d) = dart d
  /-- The overcrossing strand keeps its colour across a crossing. -/
  dart_opp : ∀ d, D.isOver d = true → dart (D.opp d) = dart d
  /-- At a crossing the colours of the two arcs that end there add up to twice the colour of the
  overcrossing strand. -/
  dart_add : ∀ d, D.isOver d = false → dart d + dart (D.opp d) = 2 * dart (D.rot d)

/-- The number of Fox colourings modulo `p` of the link diagram `D`, the colourings with a single
colour included.

See more: ohtsuki-problems-invariants p.81
Convention: every colouring is counted, also the constant ones; for `p = 0` a diagram with at least one crossing or loop has infinitely many colourings and the value is `0`. -/
noncomputable def numFoxColourings (D : PD) (p : ℕ) : ℕ := Nat.card (D.FoxColouring p)

end PD

end Diagram
