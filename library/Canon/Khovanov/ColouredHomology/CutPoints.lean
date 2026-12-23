/-
The places where the components of a link diagram are cut.
-/
import Canon.Diagram.Component

/-!
# Cut points

In the cut cable of a coloured link diagram the parallel strands that replace a component run
through a box at one place of it.  That place is on an arc, next to the crossing that the component
leaves there.

## Main definitions

* `Diagram.PD.CutPoints`: a choice of a place to cut every component with crossings.
-/

namespace Diagram

namespace PD

/-- A place on every component with crossings at which to cut it: the arc that leaves a crossing,
in the direction of the orientation, along the chosen dart.  A component without crossings is
one closed curve and needs no choice.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16 -/
structure CutPoints (P : PD) (o : P.Orientation) where
  /-- The dart along which the cut arc leaves its crossing. -/
  dart : Quotient P.componentSetoid → P.Dart
  /-- The dart lies on its component. -/
  mk_dart : ∀ q, Quotient.mk P.componentSetoid (dart q) = q
  /-- The strand leaves the crossing along the dart. -/
  out_dart : ∀ q, o.out (dart q) = true

end PD

end Diagram
