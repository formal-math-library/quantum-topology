import Canon.Jacobi.SetLegs
import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.Symmetrization
import Mathlib.Algebra.Field.Defs

/-!
# The encircling map

An open Jacobi diagram, a uni-trivalent graph with a cyclic order at each trivalent vertex and a
univalent vertex in each component, is turned into diagrams on an oriented circle by attaching
its univalent vertices to the circle. Adding up the results over all the orders in which the
univalent vertices can be met along the circle gives a linear map from the formal combinations
of open diagrams to the space of diagrams on the circle. It respects the antisymmetry and IHX
relations, hence induces a map on the space of open diagrams.

## Main definitions

* `Jacobi.encircling k`: the map `χ`, on the formal combinations of open diagrams.
* `Jacobi.encirclingBar k`: the induced map `χ̄` from the space `B` of open diagrams to the space
  of diagrams on the circle.
-/

noncomputable section

namespace Jacobi

/-- The sum, in the space of diagrams on an oriented circle, of the diagrams obtained from the
open diagram `C` by attaching its legs to the circle in every order: one term for each of the
`n!` orders of the `n` legs of `C`. -/
def TangleDiagram.encircling (k : Type*) [Field k] (C : TangleDiagram Unit) : ClosedSpace k :=
  ((C.legs ()).permutations.map fun l => TangleSpace.of k _ (C.setLegs () l)).sum

/-- The encircling map `χ`, from the formal combinations of open Jacobi diagrams (Chinese
characters: uni-trivalent graphs with a cyclic order at each trivalent vertex and a univalent
vertex in each connected component, the empty graph included) to the space of diagrams on an
oriented circle modulo the STU, antisymmetry and IHX relations. It is linear, and its value on
a diagram `C` with `n` univalent vertices is the sum of the `n!` diagrams in which these
vertices are attached to `n` points of the circle, one for each bijection onto the points. The
empty diagram goes to the circle with nothing attached.

See more: bar-natan-vassiliev-invariants p.29
See more: bar-natan-vassiliev-invariants p.30
See more: bar-natan-vassiliev-invariants p.29
See more: bar-natan-vassiliev-invariants p.30

Convention: a bijection from the n univalent vertices onto the n-th roots of unity is given as the order in which the vertices are met along the circle starting from the root 1; for n = 0 there is one such order, the empty one, and the value is the circle with nothing attached. -/
def encircling (k : Type*) [Field k] : (TangleDiagram Unit →₀ k) →ₗ[k] ClosedSpace k :=
  Finsupp.lift (ClosedSpace k) k (TangleDiagram Unit) (TangleDiagram.encircling k)

/-- The map `χ̄` induced by the encircling map `χ` on the space `B` of open Jacobi diagrams, the
quotient of the formal combinations of open diagrams by the antisymmetry and IHX relations. It
is the linear map from `B` to the space of diagrams on an oriented circle that sends the class
of a diagram `C` with `n` univalent vertices to the sum of the `n!` diagrams in which these
vertices are attached to `n` points of the circle, one for each bijection onto the points; the
class of the empty diagram goes to the circle with nothing attached.

See more: bar-natan-vassiliev-invariants p.29
See more: bar-natan-vassiliev-invariants p.30
See more: bar-natan-vassiliev-invariants p.30

Convention: a bijection from the n univalent vertices onto the n-th roots of unity is given as the order in which the vertices are met along the circle starting from the root 1; for n = 0 there is one such order, the empty one, and the value is the circle with nothing attached. -/
def encirclingBar (k : Type*) [Field k] : OpenSpace k →ₗ[k] ClosedSpace k :=
  TangleSpace.lift (TangleDiagram.encircling k)
    (fun C E h => by
      simpa only [TangleDiagram.encircling, TangleSpace.orderingSum, one_smul] using
        TangleSpace.orderingSum_iso_of_placed (κ' := fun _ : Unit => SiteKind.circle)
          (fun _ => (1 : k)) (Or.inr ⟨Or.inl rfl, rfl⟩)
          (fun t ht => absurd (Subsingleton.elim t ()) ht) C E h)
    (fun C v i j hij => by
      simpa only [TangleDiagram.encircling, TangleSpace.orderingSum, one_smul] using
        TangleSpace.orderingSum_swapSlots (κ' := fun _ : Unit => SiteKind.circle) (s := ())
          (fun _ => (1 : k)) C v i j hij)
    (fun C v w hC hvw => by
      simpa only [TangleDiagram.encircling, TangleSpace.orderingSum, one_smul] using
        TangleSpace.orderingSum_ihx (κ' := fun _ : Unit => SiteKind.circle) (s := ())
          (fun _ => (1 : k)) C v w hC hvw)
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp))
    (fun _ _ _ hs _ => absurd hs (by simp))

end Jacobi

end
