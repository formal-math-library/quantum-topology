/-
Functions constant on the faces of a diagram code.
-/
import Canon.Lemmas.Diagram.Pieces

/-!
# Functions constant on faces, and predicates on connected codes

A function constant on the faces of a code is the same at the other end of an arc as at the next
dart and is constant on the cycles of the face permutation.  A predicate on the crossings of a
code with one piece that is kept along arcs holds everywhere once it holds somewhere.

## Main results

* `Diagram.PD.apply_edge_eq_rot`, `Diagram.PD.apply_eq_of_sameCycle`.
* `Diagram.PD.forall_crossing_of_closed`.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- A function constant on the faces takes equal values at the other end of an arc and at the next
dart. -/
theorem apply_edge_eq_rot {α : Type*} {g : D.Dart → α} (hg : ∀ d, g (D.rot (D.edge d)) = g d)
    (d : D.Dart) : g (D.edge d) = g (D.rot d) := by
  have h := hg (D.edge d)
  rw [D.edge_edge] at h
  exact h.symm

/-- A function constant on the faces is constant on the cycles of the face permutation. -/
theorem apply_eq_of_sameCycle {α : Type*} {g : D.Dart → α}
    (hg : ∀ d, g (D.rot (D.edge d)) = g d) {d e : D.Dart}
    (h : (D.rotPerm * D.edgePerm).SameCycle d e) : g d = g e :=
  (CombinatorialMapB.eq_of_sameCycle (θ := D.rotPerm * D.edgePerm) (o := g) (fun x => hg x) h)

/-- A predicate on crossings that is kept along arcs and holds somewhere holds everywhere in a
diagram with one piece. -/
theorem forall_crossing_of_closed (hP : D.numPieces = 1) {p : D.Crossing → Prop}
    (hcl : ∀ d : D.Dart, p d.1 → p (D.edge d).1) {c : D.Crossing} (hc : p c) (c' : D.Crossing) :
    p c' := by
  have h := D.reachable_of_numPieces_eq_one hP c c'
  induction h with
  | refl => exact hc
  | @tail a b _ hab ih =>
    obtain ⟨i, rfl⟩ := hab
    exact hcl (a, i) ih

end PD

end Diagram
