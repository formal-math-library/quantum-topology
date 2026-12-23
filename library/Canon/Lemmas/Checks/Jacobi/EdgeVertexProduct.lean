import Canon.Lemmas.Jacobi.VogelClosure
import Canon.Lemmas.Jacobi.VogelModule

/-!
# The two products of trivalent graphs

Two connected trivalent graphs are multiplied in two ways. For the edge product an edge of each is
cut and the ends are joined crosswise. For the vertex product a vertex of each is cut out and the
three loose ends of the one are joined to those of the other, in all six ways, with signs. The edge
product of `G` and `H` is the edge product of the theta graph and the vertex product of `G` and `H`.
This is proved with the action of Vogel's `Λ`, whose elements turn the theta graph into all
combinations of connected graphs.

## Main results

* `Checks.GraphProducts.exists_act_theta_eq`: every combination of connected graphs is one element
  of `Λ` inserted at a vertex of the theta graph.
* `Checks.GraphProducts.edgeProduct_eq_theta_mul_vertexProduct`: the relation between the two
  products.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.Lambda

namespace Checks.GraphProducts

/-- A new vertex at the three ends of the tripod gives the theta graph with the opposite orientation
at one vertex. -/
theorem closeMap_tripod : closeMap ℚ (tripod.cls ℚ) = -theta.cls ℚ := by
  have h : tripod.close = (theta.relabel (finSuccEquiv 1)).conj
      (Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2))) := by
    ext x
    revert x
    decide
  rw [closeMap_cls, h, cls_swap_slots _ _ (by decide), cls_relabel]

/-- An element of `Λ` inserted at a vertex of the theta graph is, up to sign, the element with a new
vertex at its three legs. -/
theorem act_theta (u : Lambda) : act Empty u (theta.cls ℚ) = -closeMap ℚ (val u) := by
  rw [← act_tripod u, closeMap_act_comm u (cls_mem_connSubmodule tripod_connected),
    closeMap_tripod, map_neg, neg_neg]

/-- Every combination of connected trivalent graphs is one element of `Λ` inserted at a vertex of
the theta graph. -/
theorem exists_act_theta_eq {z : Space ℚ Empty} (hz : z ∈ connSubmodule ℚ Empty) :
    ∃ u : Lambda, act Empty u (theta.cls ℚ) = z := by
  obtain ⟨u, hu⟩ := exists_closeMap_eq hz
  exact ⟨-u, by rw [map_neg, LinearMap.neg_apply, act_theta, hu, neg_neg]⟩

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The vertex product of two trivalent graphs, at a vertex `v` of the first and `w` of the second:
the two vertices are cut out and the loose ends are joined in all six ways. A way that keeps the
cyclic order counts with `-1`, another one with `1`, and the sum is divided by six. -/
def vertexProduct (D : Diagram V Empty) (v : V) (E : Diagram W Empty) (w : W) : Space ℚ Empty :=
  (6⁻¹ : ℚ) • ∑ σ : Equiv.Perm (Fin 3), (-Equiv.Perm.sign σ : ℤˣ) •
    D.insertAt ℚ v (Space.relabelLegs ℚ σ ((E.openAt w).cls ℚ))

/-- **The edge product is the theta graph times the vertex product.** For connected trivalent graphs
`D` and `E` the connected sum along any two half-edges is the connected sum of the theta graph with
the vertex product of `D` and `E` at any two vertices. -/
theorem edgeProduct_eq_theta_mul_vertexProduct {D : Diagram V Empty} {E : Diagram W Empty}
    (hD : D.Connected) (hE : E.Connected) (x : HalfEdge V Empty) (y : HalfEdge W Empty) (v : V)
    (w : W) :
    Space.relabelLegs ℚ (Equiv.sumEmpty Empty Empty) ((D.connSum E x y).cls ℚ) =
      connSumMap ℚ (theta.cls ℚ) (vertexProduct D v E w) := by
  obtain ⟨a, ha⟩ := exists_act_theta_eq (cls_mem_connSubmodule (R := ℚ) hD)
  obtain ⟨b, hb⟩ := exists_act_theta_eq (cls_mem_connSubmodule (R := ℚ) hE)
  have h : vertexProduct D v E w = act Empty a (act Empty b (theta.cls ℚ)) := by
    rw [vertexProduct, ← closeMap_act_eq_sum a b D E hD hE (by rw [← act_theta, ha])
      (by rw [← act_theta, hb]) v w, ← val_mul, ← act_theta, act_mul]
  rw [h, ← connSumMap_cls_cls ℚ hD hE, ← ha, ← hb, ← act_connSumMap, act_connSumMap_right]

end Checks.GraphProducts

end
