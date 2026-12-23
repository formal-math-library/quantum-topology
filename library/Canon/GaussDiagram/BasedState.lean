import Canon.GaussDiagram.Based
import Mathlib.Data.Finset.Defs

/-!
# States of based Gauss diagrams

The states that enter Gauss diagram formulae for the HOMFLY polynomial are sets of arrows.

## Main definitions

* `BasedGaussDiagram.State`: the sets of arrows of a based Gauss diagram.
-/

namespace BasedGaussDiagram

/-- A state of a based Gauss diagram: any set of its arrows, the empty set and the set of all
arrows among them.  An arrow is named by its head, so a state is a finite set of heads.

See more: cdm-vassiliev-book p.402
See more: cdm-vassiliev-book p.402
Convention: a long Gauss diagram is the based diagram obtained by closing its line at infinity, the basepoint, so its states are those of that based diagram. -/
abbrev State (D : BasedGaussDiagram) : Type :=
  Finset {i : Fin (2 * D.arrows) // D.isHead i = true}

end BasedGaussDiagram
