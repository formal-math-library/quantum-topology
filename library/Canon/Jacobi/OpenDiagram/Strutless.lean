import Canon.Jacobi.OpenDiagram

/-!
# Strutless open Jacobi diagrams

A strut is a connected component of an open Jacobi diagram made of a single edge that joins two
legs. A diagram is strutless when it has no such component.
-/

namespace Jacobi

namespace OpenDiagram

variable {V L : Type*}

/-- An open Jacobi diagram is strutless when none of its connected components is a strut, that
is, an interval: one edge whose two ends are legs. An edge that joins two legs is a whole
component, since a leg has no other edge; so the condition says that no edge joins two legs.

See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.8 -/
def IsStrutless (D : OpenDiagram V L) : Prop :=
  ∀ l l' : L, D.pair (Sum.inr l) ≠ Sum.inr l'

end OpenDiagram

end Jacobi
