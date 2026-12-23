/-
Quandle colourings of oriented link diagrams and the state sum of a function of two colours.
-/
import Canon.Diagram.Basic
import Canon.Algebra.Quandle.Cocycle
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Quandle colourings of oriented diagrams and their state sums

An oriented diagram is coloured by giving an element of a quandle to each of its arcs.  At a
crossing the normal of the over strand is its direction turned counterclockwise by a quarter turn,
so it points to the left of that strand; the colour of the under arc on the left is the colour of
the under arc on the right acted on by the colour of the over strand.  A function of two colours
with values in an abelian group gives a weight to every crossing, and the state sum adds up, in
the integral group ring, the products of these weights over all colourings.

## Main definitions

* `Diagram.PD.rightUnderDart`: the end of the under arc to the right of the over strand.
* `Diagram.PD.QuandleColouring`: colourings of an oriented diagram by a quandle.
* `Diagram.PD.quandleStateSum`: the state sum.
-/

open Quandles

namespace Diagram

namespace PD

/-- At the crossing `c`, the end of the under strand that lies to the right of the over strand:
the under dart after which, counterclockwise, comes the dart at which the over strand leaves. -/
def rightUnderDart (D : PD) (o : D.Orientation) (c : D.Crossing) : D.Dart :=
  if D.oddOver c then (if o.out (c, 1) then (c, 0) else (c, 2))
  else (if o.out (c, 0) then (c, 3) else (c, 1))

/-- A colouring of the oriented diagram `(D, o)` by the quandle `X`: an element of `X` for every
arc, such that at each crossing the colour of the under arc on the left of the over strand is
`x * y`, that is `y ◃ x`, where `x` is the colour of the under arc on the right and `y` that of
the over strand.

The colour of an arc is recorded at every dart that the arc runs through, so the two darts of an
edge agree and so do the two darts of an over strand at a crossing; each component without
crossings is one arc and has a colour of its own.

See more: cjkls-quandle-cohomology-state p.7
Convention: colours sit on darts and on components without crossings instead of arcs; the quandle need not be finite. -/
@[ext]
structure QuandleColouring (D : PD) (o : D.Orientation) (X : Type*) [Quandle X] where
  /-- The colour of the arc through a dart. -/
  dart (d : D.Dart) : X
  /-- The colour of a component without crossings. -/
  loop (i : Fin D.loops) : X
  /-- The two darts of an edge have the same colour. -/
  dart_edge : ∀ d, dart (D.edge d) = dart d
  /-- The over strand keeps its colour across a crossing. -/
  dart_opp : ∀ d, D.isOver d = true → dart (D.opp d) = dart d
  /-- The rule at a crossing. -/
  dart_act : ∀ c, dart (D.opp (D.rightUnderDart o c)) =
    dart (D.rot (D.rightUnderDart o c)) ◃ dart (D.rightUnderDart o c)

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G] {D : PD} {o : D.Orientation}

instance [Finite X] : Finite (D.QuandleColouring o X) :=
  Finite.of_injective (fun C : D.QuandleColouring o X => (C.dart, C.loop)) fun _ _ h =>
    QuandleColouring.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The weight of the crossing `c` in a colouring: `φ` at the colours of the under arc on the
right of the over strand and of the over strand, raised to the sign of the crossing.

See more: cjkls-quandle-cohomology-state p.7 -/
def QuandleColouring.weight (φ : X → X → G) (C : D.QuandleColouring o X) (c : D.Crossing) : G :=
  φ (C.dart (D.rightUnderDart o c)) (C.dart (D.rot (D.rightUnderDart o c))) ^ D.sign o c

/-- The state sum of `φ` on the oriented diagram `(D, o)`: the sum in `ℤ[G]`, over all colourings
by the finite quandle `X`, of the product of the weights of the crossings.

See more: cjkls-quandle-cohomology-state p.7
Convention: `φ` may be any function of two colours; the sum is an invariant of links when it is a quandle 2-cocycle. -/
noncomputable def quandleStateSum [Finite X] (φ : X → X → G) (D : PD) (o : D.Orientation) :
    MonoidAlgebra ℤ G :=
  haveI := Fintype.ofFinite (D.QuandleColouring o X)
  ∑ C : D.QuandleColouring o X, MonoidAlgebra.single (∏ c, C.weight φ c) 1

end PD

end Diagram
