/-
Two-legged series of open Jacobi diagrams.
-/
import Canon.Jacobi.Algebra
import Canon.RingTheory.GradedCompletion

/-!
# Two-legged series

The anomaly of configuration space integrals is the symmetrization of a series of connected open
diagrams with two legs.

## Main definition

* `Jacobi.IsTwoLegged`: the series of connected diagrams with two legs.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

/-- A series of open diagrams is two-legged: its term of each degree is a combination of
connected diagrams with exactly two univalent vertices.

See more: ohtsuki-problems-invariants p.60
Convention: such a series is read in the completed space `B` of open diagrams, whose two legs are not ordered. -/
def IsTwoLegged (k : Type*) [CommRing k] [Invertible (2 : k)]
    (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) : Prop :=
  ∀ d, GradedCompletion.component _ d β ∈ Submodule.span k
    {x | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ Fintype.card D.L = 2 ∧ D.degree = d ∧
      x = of k (fun _ : Unit => SiteKind.asterisk) D}

end Jacobi

end
