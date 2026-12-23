import Canon.Jacobi.Insertion
import Canon.Jacobi.Vogel
import Canon.Lemmas.Jacobi.LinkRelation

/-!
# The vertex action on a diagram on a skeleton, and on the Mercedes-Benz diagram

Inserting a class with three numbered legs at a trivalent vertex of the graph of a Jacobi diagram
on a skeleton, and reading the result on the skeleton with the legs in their places, gives a
linear map on the space of diagrams with three legs; on Vogel's `Λ` it is the vertex action at
that vertex. The simplest closed diagram with a trivalent vertex is the Mercedes-Benz diagram
`t₁`, and `Λ` acts on it by a linear map to the space of closed diagrams.

## Main definitions

* `Jacobi.TangleDiagram.vertexAct`: the vertex action of `Λ` at a trivalent vertex of a diagram
  on a skeleton.
* `Jacobi.mercedesAct`: the vertex action of `Λ` on the Mercedes-Benz closed diagram `t₁`, the
  map `u ↦ u · t₁` to the space of closed diagrams.
-/

noncomputable section

namespace Jacobi

namespace Diagram

/-- In the tripod the trivalent vertex is joined to every leg. -/
theorem tripod_linked (v : Fin 1) (l : Fin 3) : tripod.Linked (Sum.inl v) (Sum.inr l) := by
  have h := tripod.linked_pair (Sum.inl (v, l))
  have hv : v = 0 := Subsingleton.elim _ _
  subst hv
  exact h

/-- In the tripod the trivalent vertex is joined to a leg. -/
theorem tripod_linked_leg (v : Fin 1) : ∃ l : Fin 3, tripod.Linked (Sum.inl v) (Sum.inr l) :=
  ⟨0, tripod_linked v 0⟩

end Diagram

namespace TangleDiagram

variable {S : Type}

/-- The linear map on the space of diagrams with three numbered legs that inserts a class at the
trivalent vertex `v` of a Jacobi diagram `D` on a skeleton: it is inserted at `v` in the graph of
`D` and the result is read on the skeleton, the legs of `D` staying where they are. A graph with a
trivalent vertex that no chain of edges joins to a leg is read as zero. -/
def insertAt (k : Type*) [CommRing k] {κ : S → SiteKind} (D : TangleDiagram S) (v : D.V) :
    Space k (Fin 3) →ₗ[k] TangleSpace k κ :=
  (TangleSpace.ofGraph κ D).comp (D.graph.insertAt k v)

/-- The **vertex action** of Vogel's `Λ` at a trivalent vertex `v` of a Jacobi diagram `D` on a
skeleton: `u ∈ Λ` goes to the element of the space of diagrams on the skeleton obtained by
removing `v` and inserting `u` in its place, in compliance with the cyclic order at `v`: in each
diagram of `u` the legs `0, 1, 2` are joined to what the half-edges `(v, 0), (v, 1), (v, 2)` were
joined to. The legs of `D` stay where they are on the skeleton.

See more: cdm-vassiliev-book p.223 ; cdm-vassiliev-book p.225
Convention: the source's operation at one vertex v of one fixed diagram D on a skeleton, each connected term of u inserted, over ℚ; that for connected D any v gives the same and the class alone matters is the source's property of it: there it equals `Jacobi.Lambda.act` on classes. -/
def vertexAct {κ : S → SiteKind} (D : TangleDiagram S) (v : D.V) :
    Lambda →ₗ[ℚ] TangleSpace ℚ κ :=
  (D.insertAt ℚ v).comp Lambda.val

end TangleDiagram

/-- The Mercedes-Benz diagram with its three legs at one site: one trivalent vertex, whose three
half-edges `0, 1, 2` are joined to the legs `0, 1, 2`, which are met in this order at the site. -/
def mercedesDiagram : TangleDiagram Unit where
  V := Fin 1
  L := Fin 3
  graph := Diagram.tripod
  legs := fun _ => [0, 1, 2]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by revert l; decide⟩
  linked_leg := Diagram.tripod_linked_leg

/-- The Mercedes-Benz closed diagram `t₁`, one internal trivalent vertex joined to three points of
the Wilson loop, with an element `u` of Vogel's `Λ` put in place of its vertex: the **vertex
action of `Λ` on `t₁`**, as the linear map `u ↦ u · t₁` from `Λ` to the space `C` of closed
Jacobi diagrams. The unit of `Λ` goes to `t₁` itself.

See more: cdm-vassiliev-book p.225 ; cdm-vassiliev-book p.216
Convention: u is inserted in compliance with the cyclic order at the vertex, without sign or average (the action of Λ, not the vertex product of 3-graphs); the three points of t₁ are met along the orientation of the Wilson loop in the cyclic order 0, 1, 2 of the half-edges at the vertex. -/
def mercedesAct : Lambda →ₗ[ℚ] ClosedSpace ℚ :=
  mercedesDiagram.vertexAct (κ := fun _ : Unit => SiteKind.circle) (0 : Fin 1)

end Jacobi
