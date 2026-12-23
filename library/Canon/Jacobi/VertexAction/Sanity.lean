import Canon.Jacobi.VertexAction
import Canon.Lemmas.Jacobi.VogelRing
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Jacobi.Diagram.Sanity

/-!
# Tests of the action of Vogel's `Λ` by insertion at a trivalent vertex

On the class of a connected graph an element of `Λ` acts by insertion at any one of the trivalent
vertices, in compliance with the cyclic order: inserted with two of its legs exchanged it gives
minus the action, and the insertions at all the vertices add up to the action taken as many times
as there are vertices. The class of a graph that is not connected or has no trivalent vertex goes
to zero. The
class of the tripod acts as the identity on the connected graphs with a trivalent vertex, acting
on the tripod gives the element back, the action of a product is the composite of the actions,
and the action on `Λ` itself is commutative. The class of the triangle sends the theta graph to
the tetrahedron, which is not zero.
-/

namespace Jacobi

namespace VertexActionSanity

open Diagram Lambda

section General

variable {L : Type*} [DecidableEq L]

/-- On the class of a connected graph an element of `Λ` acts by insertion at a trivalent vertex,
whichever vertex is taken. -/
theorem act_cls_eq_insertAt (u : Lambda) {V : Type*} [Fintype V] [DecidableEq V]
    (D : Diagram V L) (hD : D.Connected) (v : V) :
    act L u (D.cls ℚ) = D.insertAt ℚ v (val u) :=
  act_cls u D hD v

/-- The insertion of an element of `Λ` at a vertex of a connected graph does not depend on the
vertex. -/
theorem insertAt_val_eq (u : Lambda) {V : Type*} [Fintype V] [DecidableEq V]
    (D : Diagram V L) (hD : D.Connected) (v w : V) :
    D.insertAt ℚ v (val u) = D.insertAt ℚ w (val u) := by
  rw [← act_cls u D hD v, ← act_cls u D hD w]

/-- Inserted against the cyclic order at the vertex, that is with two of its legs exchanged, an
element of `Λ` gives minus its action on the class of a connected graph. -/
theorem insertAt_swap_eq_neg_act (u : Lambda) {V : Type*} [Fintype V] [DecidableEq V]
    (D : Diagram V L) (hD : D.Connected) (v : V) :
    D.insertAt ℚ v (Space.relabelLegs ℚ (Equiv.swap 0 1) (val u)) = -act L u (D.cls ℚ) := by
  rw [relabelLegs_val, Equiv.Perm.sign_swap (by decide), Units.neg_smul, one_smul, map_neg,
    act_cls u D hD v]

/-- The insertions at all the trivalent vertices of a connected graph add up to the action taken
as many times as the graph has vertices: the action is one insertion, not their sum. -/
theorem sum_insertAt_eq_card_nsmul_act (u : Lambda) {V : Type*} [Fintype V] [DecidableEq V]
    (D : Diagram V L) (hD : D.Connected) :
    ∑ v : V, D.insertAt ℚ v (val u) = Fintype.card V • act L u (D.cls ℚ) := by
  rw [Finset.sum_congr rfl fun v _ => (act_cls u D hD v).symm, Finset.sum_const,
    Finset.card_univ]

/-- The class of a graph that is not connected goes to zero. -/
theorem act_of_eq_zero_of_not_connected (u : Lambda) (n : ℕ) (D : Diagram (Fin n) L)
    (hD : ¬ D.Connected) : act L u (Space.of ℚ n D) = 0 :=
  act_of_not_connected u n D hD

/-- The class of a graph without trivalent vertices goes to zero. -/
theorem act_of_zero (u : Lambda) (D : Diagram (Fin 0) L) :
    act L u (Space.of ℚ 0 D) = 0 := by
  rw [act_of]
  rfl

/-- The action of a product is the composite of the actions. -/
theorem act_mul_apply (u u' : Lambda) (x : Space ℚ L) :
    act L (u * u') x = act L u (act L u' x) :=
  act_mul u u' x

/-- The class of the tripod, the unit of `Λ`, fixes the class of a connected graph that has a
trivalent vertex. -/
theorem act_one_cls_eq (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (D : Diagram V L)
    (hD : D.Connected) : act L 1 (D.cls ℚ) = D.cls ℚ :=
  act_one_cls D hD

/-- The action takes values in the connected part. -/
theorem act_mem_connSubmodule (u : Lambda) (x : Space ℚ L) :
    act L u x ∈ connSubmodule ℚ L :=
  act_mem_conn u x

end General

/-- Acting on the class of the tripod gives the element back. -/
theorem act_tripod_eq (u : Lambda) : act (Fin 3) u (Diagram.tripod.cls ℚ) = val u :=
  act_tripod u

/-- The unit of `Λ` fixes the class of the theta graph. -/
theorem act_one_theta : act Empty 1 (Diagram.theta.cls ℚ) = Diagram.theta.cls ℚ :=
  act_one_cls Diagram.theta theta_connected

/-- The action is not zero: the unit of `Λ` sends the class of the theta graph to a nonzero
element. -/
theorem act_one_theta_ne_zero : act Empty 1 (Diagram.theta.cls ℚ) ≠ 0 := by
  rw [act_one_theta]
  exact cls_theta_ne_zero ℚ

/-- The unit of `Λ` acts as the identity on the connected part of the space of closed
diagrams. -/
theorem act_one_of_mem (x : Space ℚ Empty) (hx : x ∈ connSubmodule ℚ Empty) :
    act Empty 1 x = x :=
  act_one_of_mem_conn_empty hx

/-- The class of the strut, which is connected and has no trivalent vertex, goes to zero. -/
theorem act_strut (u : Lambda) : act (Fin 2) u (Diagram.cls ℚ DiagramSanity.strut) = 0 := by
  rw [Diagram.cls, act_of]
  rfl

/-- The action of `Λ` on itself is commutative. -/
theorem act_val_comm (u u' : Lambda) :
    act (Fin 3) u (val u') = act (Fin 3) u' (val u) :=
  act_comm u u'

/-- The product of `Λ` is the action of `Λ` on itself. -/
theorem val_mul_eq (u u' : Lambda) : val (u * u') = act (Fin 3) u (val u') :=
  rfl

/-- The action is linear in the element of `Λ`: twice the unit doubles the class of the theta
graph. -/
theorem act_two_theta :
    act Empty ((2 : ℚ) • (1 : Lambda)) (Diagram.theta.cls ℚ) =
      (2 : ℚ) • Diagram.theta.cls ℚ := by
  rw [map_smul, LinearMap.smul_apply, act_one_theta]

/-- The class of the triangle as an element of `Λ`. -/
noncomputable def triangleElement : Lambda :=
  ⟨Diagram.triangle.cls ℚ, triangle_cls_mem_lambda⟩

/-- The element `triangleElement` of `Λ` is the class of the triangle. -/
theorem val_triangleElement : val triangleElement = Diagram.triangle.cls ℚ :=
  rfl

/-- The triangle sends the class of the theta graph to the class of the tetrahedron: the triangle
is inserted at a vertex of the theta graph. -/
theorem act_triangle_theta :
    act Empty triangleElement (Diagram.theta.cls ℚ) = Diagram.tetrahedron.cls ℚ := by
  rw [act_cls triangleElement Diagram.theta theta_connected 0, val_triangleElement,
    insertAt_cls, insertCls_of_legsOnVertices _ _ triangle_legsOnVertices,
    ← theta_replaceVertex_triangle, cls_relabel]

/-- The triangle does not act as zero: the class of the tetrahedron is not zero. -/
theorem act_triangle_theta_ne_zero :
    act Empty triangleElement (Diagram.theta.cls ℚ) ≠ 0 := by
  rw [act_triangle_theta]
  exact cls_tetrahedron_ne_zero ℚ

/-- The triangle times the unit of `Λ` is the triangle, on either side. -/
theorem triangleElement_mul_one :
    val (triangleElement * 1) = Diagram.triangle.cls ℚ ∧
      val (1 * triangleElement) = Diagram.triangle.cls ℚ := by
  refine ⟨?_, ?_⟩
  · rw [val_mul, val_one, act_tripod, val_triangleElement]
  · rw [val_mul, act_one_of_mem_conn_three (val_mem_conn triangleElement), val_triangleElement]

end VertexActionSanity

end Jacobi
