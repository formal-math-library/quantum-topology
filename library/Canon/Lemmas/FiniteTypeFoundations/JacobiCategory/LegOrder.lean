/-
The order of the legs of one colour does not enter the class of a Jacobi diagram.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.DisjointUnion

/-!
# The order of the legs of a coloured diagram

The legs of a coloured Jacobi diagram are kept as one list for every colour, in an order that is
chosen.  Every other order gives the same class.

## Main results

* `FiniteTypeFoundations.DiagramSpace.of_ofColoured_eq`
-/

open Jacobi

namespace FiniteTypeFoundations.DiagramSpace

/-- **The order of the legs does not matter**: a diagram with the same graph and the same colours,
whose legs of one colour are listed in any order, has the same class. -/
theorem of_ofColoured_eq (k : Type*) [CommRing k] {C : Type} (D : ListedDiagram (Empty ⊕ C))
    (col : D.L → C) (h : ∀ c, ∀ l ∈ D.legs (Sum.inr c), col l = c) :
    BasedSpace.of k Empty.elim C (ofColoured D.graph col) = BasedSpace.of k Empty.elim C D := by
  rw [show col = colour D from funext fun l => h _ l (mem_legs_colour D l), ← of_eq]
  exact (basedOf_eq D).symm

end FiniteTypeFoundations.DiagramSpace
