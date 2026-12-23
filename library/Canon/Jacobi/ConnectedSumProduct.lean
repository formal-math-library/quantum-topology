import Canon.Jacobi.ConnectedSum

/-!
# The connected-sum product on the connected part of the space of closed diagrams over ℚ

The product of the rational vector space `A(∅)conn`, spanned by the classes of the connected
trivalent graphs with oriented vertices modulo AS and IHX: the classes of two connected graphs go
to the class of their connected sum along an edge of each.

The product is built from chosen data: `connectedSumClass` is the class of the connected sum of
two graphs along the first half-edge of each, `connectedSumMap` is its bilinear extension to the
classes of all graphs without legs, and `connectedSumProduct` is the restriction of that map to
the connected part.
-/

noncomputable section

namespace Jacobi

open Diagram

open Classical in
/-- The class of the connected sum of two graphs without legs, on standard vertex sets, along the
first half-edge of each: the edges of these two half-edges are cut and their ends are joined
crosswise. It is zero when one of the two graphs is not connected. -/
def connectedSumClass : ∀ n : ℕ, Diagram (Fin n) Empty → ∀ m : ℕ, Diagram (Fin m) Empty →
    Space ℚ Empty
  | .succ n, D, .succ m, E =>
    if D.Connected ∧ E.Connected then
      Space.relabelLegs ℚ (Equiv.sumEmpty Empty Empty)
        ((D.connSum E (firstHalfEdge n Empty) (firstHalfEdge m Empty)).cls ℚ)
    else 0
  | _, _, _, _ => 0

/-- The class `connectedSumClass` is the class that the product `connMul` of `A(∅; R)conn` is
built from, for the ring of rational numbers. -/
theorem connectedSumClass_eq (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) : connectedSumClass n D m E = connSumOf ℚ n D m E := by
  cases n <;> cases m <;> rfl

/-- The class `connectedSumClass` does not change when the vertices of the second graph are
renamed. -/
theorem connectedSumClass_relabel_right (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) (f : Equiv.Perm (Fin m)) :
    connectedSumClass n D m (E.relabel f) = connectedSumClass n D m E := by
  rw [connectedSumClass_eq, connectedSumClass_eq, connSumOf_relabel_right]

/-- The class `connectedSumClass` changes sign when two half-edges at a vertex of the second
graph are exchanged. -/
theorem connectedSumClass_swap_slots_right (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) (v : Fin m) {i j : Fin 3} (hij : i ≠ j) :
    connectedSumClass n D m (E.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) =
      -connectedSumClass n D m E := by
  rw [connectedSumClass_eq, connectedSumClass_eq, connSumOf_swap_slots_right n D m E v hij]

/-- The class `connectedSumClass` respects the relation IHX in the second graph. -/
theorem connectedSumClass_ihx_right (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) {v w : Fin m} (hvw : v ≠ w)
    (hp : E.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    connectedSumClass n D m E =
      connectedSumClass n D m (E.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
        connectedSumClass n D m (E.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  rw [connectedSumClass_eq, connectedSumClass_eq, connectedSumClass_eq,
    connSumOf_ihx_right n D m E hvw hp]

/-- The class `connectedSumClass` does not change when the vertices of the first graph are
renamed. -/
theorem connectedSumClass_relabel_left (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) (f : Equiv.Perm (Fin n)) :
    connectedSumClass n (D.relabel f) m E = connectedSumClass n D m E := by
  rw [connectedSumClass_eq, connectedSumClass_eq, connSumOf_relabel_left]

/-- The class `connectedSumClass` changes sign when two half-edges at a vertex of the first graph
are exchanged. -/
theorem connectedSumClass_swap_slots_left (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) (v : Fin n) {i j : Fin 3} (hij : i ≠ j) :
    connectedSumClass n (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) m E =
      -connectedSumClass n D m E := by
  rw [connectedSumClass_eq, connectedSumClass_eq, connSumOf_swap_slots_left n D m E v hij]

/-- The class `connectedSumClass` respects the relation IHX in the first graph. -/
theorem connectedSumClass_ihx_left (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) {v w : Fin n} (hvw : v ≠ w)
    (hp : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    connectedSumClass n D m E =
      connectedSumClass n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) m E +
        connectedSumClass n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) m E := by
  rw [connectedSumClass_eq, connectedSumClass_eq, connectedSumClass_eq,
    connSumOf_ihx_left n D m E hvw hp]

/-- The bilinear extension of `connectedSumClass` to the classes modulo AS and IHX of all graphs
without legs: the classes of two connected graphs go to the class of their connected sum, and the
class of a graph that is not connected goes to zero in either argument. -/
def connectedSumMap : Space ℚ Empty →ₗ[ℚ] Space ℚ Empty →ₗ[ℚ] Space ℚ Empty :=
  Space.lift (fun n D => Space.lift (fun m E => connectedSumClass n D m E)
      (fun m E f => connectedSumClass_relabel_right n D m E f)
      (fun m E v _ _ hij => connectedSumClass_swap_slots_right n D m E v hij)
      (fun m E _ _ hvw hp => connectedSumClass_ihx_right n D m E hvw hp))
    (fun n D f => Space.hom_ext fun m E => by
      simp only [Space.lift_of, connectedSumClass_relabel_left])
    (fun n D v _ _ hij => Space.hom_ext fun m E => by
      simp only [LinearMap.neg_apply, Space.lift_of,
        connectedSumClass_swap_slots_left n D m E v hij])
    (fun n D _ _ hvw hp => Space.hom_ext fun m E => by
      simp only [LinearMap.add_apply, Space.lift_of]
      exact connectedSumClass_ihx_left n D m E hvw hp)

/-- The map `connectedSumMap` on the classes of two graphs on standard vertex sets. -/
theorem connectedSumMap_of (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) :
    connectedSumMap (Space.of ℚ n D) (Space.of ℚ m E) = connectedSumClass n D m E := by
  simp only [connectedSumMap, Space.lift_of]

/-- The map `connectedSumMap` is the bilinear map `connSumMap` of the ring of rational numbers. -/
theorem connectedSumMap_eq : connectedSumMap = connSumMap ℚ :=
  Space.hom_ext fun n D => Space.hom_ext fun m E => by
    rw [connectedSumMap_of, connectedSumClass_eq, connSumMap_of]

/-- The map `connectedSumMap` sends two classes of the connected part into the connected part. -/
theorem connectedSumMap_mem {x y : Space ℚ Empty} (hx : x ∈ connSubmodule ℚ Empty)
    (hy : y ∈ connSubmodule ℚ Empty) : connectedSumMap x y ∈ connSubmodule ℚ Empty := by
  rw [connectedSumMap_eq]
  exact connSumMap_mem ℚ hx hy

/-- The connected-sum product on `A(∅)conn`, the rational vector space spanned by the classes of
the connected trivalent graphs with oriented vertices modulo AS and IHX: the bilinear map that
sends the classes of two connected graphs to the class of their connected sum, the graph obtained
by cutting an edge of each and joining each free end of the first to a free end of the second.
That the class does not depend on the edges, on which of the two ways of joining is used or on
the graphs representing the classes, and that the product is associative, are theorems about
this map; it has no unit.

See more: ohtsuki-problems-invariants p.147
See more: ohtsuki-problems-invariants p.152
Convention: the coefficients are rational; the connected sum is formed at the first half-edge of each graph, and its class does not depend on this choice; in the bilinear map on all graphs that is restricted here, a graph that is not connected goes to zero, a default met by no generator of `A(∅)conn`. -/
def connectedSumProduct : ↥(connSubmodule ℚ Empty) →ₗ[ℚ] ↥(connSubmodule ℚ Empty) →ₗ[ℚ]
    ↥(connSubmodule ℚ Empty) :=
  LinearMap.mk₂ ℚ (fun x y => ⟨connectedSumMap x y, connectedSumMap_mem x.2 y.2⟩)
    (fun x x' y => Subtype.ext (by simp))
    (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp))
    (fun c x y => Subtype.ext (by simp))

end Jacobi
