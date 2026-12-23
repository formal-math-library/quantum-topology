/-
Link diagrams: plane diagrams up to plane isotopy.
-/
import Canon.Diagram.PlaneIsotopy
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# Link diagrams

A plane diagram is a family of numbered, parametrized curves in the plane with a marked branch at
each crossing.  The picture that it draws does not change when the plane is moved by an ambient
isotopy, when the curves are numbered in another order or when they are parametrized anew with the
same directions.  A link diagram is this picture: a plane diagram up to plane isotopy.

## Main definitions

* `Diagram.LinkDiagram n`: the link diagrams with `n` components, the classes of the plane
  diagrams with `n` curves under `Diagram.PlaneDiagram.PlaneIsotopic`.
* `Diagram.LinkDiagram.mk D`: the link diagram of the plane diagram `D`.
-/

namespace Diagram

/-- Plane isotopy as an equivalence relation on the plane diagrams with `n` curves. -/
def PlaneDiagram.isotopySetoid (n : ℕ) : Setoid (PlaneDiagram n) where
  r := PlaneDiagram.PlaneIsotopic
  iseqv := ⟨PlaneDiagram.PlaneIsotopic.refl, PlaneDiagram.PlaneIsotopic.symm,
    PlaneDiagram.PlaneIsotopic.trans⟩

/-- A link diagram with `n` components: a plane diagram with `n` curves, taken up to plane
isotopy.

A plane diagram consists of `n` directed closed curves in the plane whose only multiple points are
finitely many transversal double points, the crossings, together with the branch that passes over
at each crossing.  Two plane diagrams are the same link diagram exactly when an ambient isotopy of
the plane carries the curves of the first onto the curves of the second, with their directions and
with their overcrossings.  The order in which the curves are numbered and the way in which they are
parametrized are not part of a link diagram.  The number of crossings is the same for all plane
diagrams of one class; the set of crossings belongs to each of them separately.

See more: bar-natan-khovanov-2002 p.2
See more: cdm-vassiliev-book p.21
Convention: the diagram is kept without the link that it is drawn from, and the number `n ≥ 0` of its components is fixed; nothing is lost, since every plane diagram is the vertical projection of a link in `ℝ³` whose higher branch is the marked one at each crossing (`PlaneDiagram.IsProjectionOf`). -/
def LinkDiagram (n : ℕ) : Type :=
  Quotient (PlaneDiagram.isotopySetoid n)

/-- The link diagram of a plane diagram: its class up to plane isotopy. -/
def LinkDiagram.mk {n : ℕ} (D : PlaneDiagram n) : LinkDiagram n :=
  Quotient.mk (PlaneDiagram.isotopySetoid n) D

end Diagram
