import Canon.Jacobi.Insertion
import Canon.Jacobi.Operations.Sanity
import Canon.Jacobi.Space.Sanity
import Canon.Jacobi.Vogel
import Canon.Lemmas.Jacobi.InsertAssoc
import Canon.Lemmas.Jacobi.Triangle

/-!
# Tests of the insertion of an element at a trivalent vertex

Inserting the tripod gives the graph back, inserting at the vertex of the tripod gives the
inserted element back, the theta graph with the tripod inserted is not zero, exchanging two legs
of the inserted tripod changes the sign, and a graph in which an edge joins two legs is inserted
as zero. The insertion at the first vertex is the insertion for connected graphs and zero for the
others. The theta graph with the triangle inserted is the tetrahedron, which is not zero. The
insertion of an element on which the permutations of the legs act by their sign does not depend
on the vertex of a connected graph, nor on more than the cyclic order of the half-edges at the
vertex, and insertion is associative; on Vogel's `Λ` it is the sources' insertion, one map for
all vertices of a connected graph. On the class of a connected graph with three legs the
insertion is the class of the graph with the inserted graph in place of the vertex.
-/

namespace Jacobi

namespace InsertionSanity

open Diagram

section General

variable {R : Type*} [CommRing R] {V W L : Type*} [DecidableEq L] [Fintype V] [DecidableEq V]

/-- Inserting the tripod at a vertex of a graph gives the class of the graph. -/
theorem insertAt_tripod (D : Diagram V L) (v : V) :
    insertAt R D v (Diagram.tripod.cls R) = D.cls R := by
  rw [insertAt_cls, insertCls_of_legsOnVertices D v OperationsSanity.legsOnVertices_tripod]
  conv_rhs => rw [← OperationsSanity.replaceVertex_tripod D v]
  rw [cls_relabel]

/-- Inserting a graph whose legs are on trivalent vertices at the vertex of the tripod gives the
class of that graph. -/
theorem tripod_insertAt [Fintype W] (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices) :
    insertAt R Diagram.tripod 0 (E.cls R) = E.cls R := by
  rw [insertAt_cls, insertCls_of_legsOnVertices _ _ hE]
  conv_rhs => rw [← OperationsSanity.tripod_replaceVertex E hE]
  rw [cls_relabel]

/-- The class of a graph in which an edge joins two of the three legs is inserted as zero. -/
theorem insertAt_of_not_legsOnVertices [Fintype W] (D : Diagram V L) (v : V)
    (E : Diagram W (Fin 3)) (hE : ¬ E.LegsOnVertices) : insertAt R D v (E.cls R) = 0 := by
  rw [insertAt_cls, insertCls_of_not_legsOnVertices D v hE]

/-- The insertion at the first vertex of a connected graph is the insertion at that vertex. -/
theorem vertexInsert_of_connected (u : Space R (Fin 3)) {n : ℕ} (D : Diagram (Fin (n + 1)) L)
    (hD : D.Connected) : vertexInsert R u (n + 1) D = D.insertAt R 0 u := by
  rw [vertexInsert, if_pos hD]

/-- The insertion at the first vertex of a graph that is not connected is zero. -/
theorem vertexInsert_of_not_connected (u : Space R (Fin 3)) {n : ℕ} (D : Diagram (Fin (n + 1)) L)
    (hD : ¬ D.Connected) : vertexInsert R u (n + 1) D = 0 := by
  rw [vertexInsert, if_neg hD]

/-- The insertion at the first vertex of a graph without trivalent vertices is zero. -/
theorem vertexInsert_zero (u : Space R (Fin 3)) (D : Diagram (Fin 0) L) :
    vertexInsert R u 0 D = 0 :=
  rfl

end General

/-- A graph with three legs in which an edge joins two legs: one trivalent vertex with a loop,
carrying the leg `2`, and an edge joining the legs `0` and `1`. -/
def lollipopStrut : Diagram (Fin 1) (Fin 3) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inr 2) * Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))
    * Equiv.swap (Sum.inr 0) (Sum.inr 1)
  pair_pair := by decide
  pair_ne := by decide

/-- In the graph `lollipopStrut` the leg `0` is not on a trivalent vertex. -/
theorem not_legsOnVertices_lollipopStrut : ¬ lollipopStrut.LegsOnVertices := by
  intro h
  obtain ⟨p, hp⟩ := h 0
  have h1 : lollipopStrut.pair (Sum.inr 0) = Sum.inr 1 := by decide
  rw [h1] at hp
  exact Sum.inr_ne_inl hp

/-- The graph `lollipopStrut` is inserted as zero at any vertex of any graph. -/
theorem insertAt_lollipopStrut {V L : Type*} [DecidableEq L] [Fintype V] [DecidableEq V]
    (D : Diagram V L) (v : V) : insertAt ℚ D v (lollipopStrut.cls ℚ) = 0 :=
  insertAt_of_not_legsOnVertices D v lollipopStrut not_legsOnVertices_lollipopStrut

/-- The graph `lollipopStrut` is not connected: no chain of edges joins the leg `0` to the
trivalent vertex. -/
theorem not_connected_lollipopStrut : ¬ lollipopStrut.Connected := by
  rintro ⟨-, h⟩
  have key : ∀ a b : Fin 1 ⊕ Fin 3, lollipopStrut.Linked a b →
      (a = Sum.inr 0 ∨ a = Sum.inr 1) → (b = Sum.inr 0 ∨ b = Sum.inr 1) := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hbc ih =>
      intro ha
      obtain ⟨x, hx, hx'⟩ := hbc
      rcases ih ha with h | h
      · rw [h] at hx
        have hx0 : x = Sum.inr 0 :=
          (by decide : ∀ x : HalfEdge (Fin 1) (Fin 3), vertexOf x = Sum.inr 0 → x = Sum.inr 0)
            x hx
        rw [hx0] at hx'
        exact Or.inr hx'.symm
      · rw [h] at hx
        have hx1 : x = Sum.inr 1 :=
          (by decide : ∀ x : HalfEdge (Fin 1) (Fin 3), vertexOf x = Sum.inr 1 → x = Sum.inr 1)
            x hx
        rw [hx1] at hx'
        exact Or.inl hx'.symm
  rcases key _ _ (h (Sum.inr 0) (Sum.inl 0)) (Or.inl rfl) with h | h <;> simp at h

/-- The insertion at the first vertex of the graph `lollipopStrut`, which is not connected, is
zero. -/
theorem vertexInsert_lollipopStrut (u : Space ℚ (Fin 3)) :
    vertexInsert ℚ u 1 lollipopStrut = 0 :=
  vertexInsert_of_not_connected u lollipopStrut not_connected_lollipopStrut

/-- The theta graph with the tripod inserted at a vertex is the theta graph. -/
theorem insertAt_theta_tripod (v : Fin 2) :
    insertAt ℚ Diagram.theta v (Diagram.tripod.cls ℚ) = Diagram.theta.cls ℚ :=
  insertAt_tripod Diagram.theta v

/-- The insertion is not the zero map: the theta graph with the tripod inserted is not zero. -/
theorem insertAt_theta_tripod_ne_zero (v : Fin 2) :
    insertAt ℚ Diagram.theta v (Diagram.tripod.cls ℚ) ≠ 0 := by
  rw [insertAt_theta_tripod]
  exact SpaceSanity.theta_cls_ne_zero

/-- The legs of the inserted element take the places of the half-edges of the vertex in their
order: inserting the tripod with two legs exchanged gives the negative of the class of the
graph. -/
theorem insertAt_tripod_swapped {V L : Type*} [DecidableEq L] [Fintype V] [DecidableEq V]
    (D : Diagram V L) (v : V) :
    insertAt ℚ D v ((Diagram.tripod.relabelLegs (Equiv.swap 0 1)).cls ℚ) = - D.cls ℚ := by
  rw [SpaceSanity.tripod_relabelLegs_swap, map_neg, insertAt_tripod]

/-- Inserting the tripod with two legs exchanged in the theta graph does not give the theta
graph. -/
theorem insertAt_theta_tripod_swapped_ne (v : Fin 2) :
    insertAt ℚ Diagram.theta v ((Diagram.tripod.relabelLegs (Equiv.swap 0 1)).cls ℚ) ≠
      Diagram.theta.cls ℚ := by
  rw [insertAt_tripod_swapped]
  intro h
  have h2 : (2 : ℚ) • Diagram.theta.cls ℚ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact SpaceSanity.theta_cls_ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- The insertion of the tripod at the first vertex of the theta graph, which is connected, is
the theta graph, and so is not zero. -/
theorem vertexInsert_theta_tripod :
    vertexInsert ℚ (Diagram.tripod.cls ℚ) 2 Diagram.theta = Diagram.theta.cls ℚ := by
  rw [vertexInsert_of_connected _ Diagram.theta OperationsSanity.connected_theta,
    insertAt_tripod]

/-- The insertion at the first vertex is not the zero map. -/
theorem vertexInsert_theta_tripod_ne_zero :
    vertexInsert ℚ (Diagram.tripod.cls ℚ) 2 Diagram.theta ≠ 0 := by
  rw [vertexInsert_theta_tripod]
  exact SpaceSanity.theta_cls_ne_zero

/-- A real insertion: the theta graph with the triangle inserted at its first vertex is the
tetrahedron. -/
theorem insertAt_theta_triangle :
    insertAt ℚ Diagram.theta 0 (Diagram.triangle.cls ℚ) = Diagram.tetrahedron.cls ℚ := by
  rw [insertAt_cls, insertCls_of_legsOnVertices _ _ triangle_legsOnVertices,
    ← theta_replaceVertex_triangle, cls_relabel]

/-- The theta graph with the triangle inserted is not zero. -/
theorem insertAt_theta_triangle_ne_zero :
    insertAt ℚ Diagram.theta 0 (Diagram.triangle.cls ℚ) ≠ 0 := by
  rw [insertAt_theta_triangle]
  exact cls_tetrahedron_ne_zero ℚ

/-- The triangle with two legs exchanged, inserted at a vertex of the theta graph, gives the
negative of the tetrahedron: the insertion follows the order of the legs. -/
theorem insertAt_theta_triangle_swapped :
    insertAt ℚ Diagram.theta 0
        (Space.relabelLegs ℚ (Equiv.swap 0 1) (Diagram.triangle.cls ℚ)) =
      - Diagram.tetrahedron.cls ℚ := by
  rw [relabelLegs_swap_triangle_cls ℚ (by decide), map_neg, insertAt_theta_triangle]

section Properties

variable {R : Type*} [CommRing R] {V W L : Type*} [DecidableEq L] [Fintype V] [DecidableEq V]

/-- The insertion, at a vertex of a connected graph, of an element on which the permutations of
the three legs act by their sign does not depend on the vertex. -/
theorem insertAt_eq_of_connected [Invertible (2 : R)] {u : Space R (Fin 3)}
    (hu : ∀ σ : Equiv.Perm (Fin 3), Space.relabelLegs R σ u = Equiv.Perm.sign σ • u)
    (D : Diagram V L) (hD : D.Connected) (v w : V) :
    D.insertAt R v u = D.insertAt R w u :=
  Diagram.insertAt_eq_of_connected hu D hD v w

/-- Exchanging two half-edges of the vertex `v` amounts to exchanging the two corresponding legs
of the inserted element: the numbering of the half-edges of `v` enters the insertion through the
numbering of the legs alone. -/
theorem insertAt_conj_swap_slots_self_apply (D : Diagram V L) (v : V) (i j : Fin 3)
    (u : Space R (Fin 3)) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).insertAt R v u =
      D.insertAt R v (Space.relabelLegs R (Equiv.swap i j) u) :=
  LinearMap.congr_fun (insertAt_conj_swap_slots_self D v i j) u

/-- For an element on which the permutations of the three legs act by their sign, exchanging two
half-edges of `v` changes the sign of the insertion, as it changes the sign of the class of the
graph. -/
theorem insertAt_conj_swap_slots_neg {u : Space R (Fin 3)}
    (hu : ∀ σ : Equiv.Perm (Fin 3), Space.relabelLegs R σ u = Equiv.Perm.sign σ • u)
    (D : Diagram V L) (v : V) {i j : Fin 3} (hij : i ≠ j) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).insertAt R v u =
      - D.insertAt R v u :=
  insertAt_conj_swap_slots u
    (fun a b hab => by rw [hu, Equiv.Perm.sign_swap hab, Units.neg_smul, one_smul]) D v v hij

/-- For such an element the insertion depends only on the cyclic order at `v`: a rotation of the
three half-edges of `v`, two exchanges, does not change it. -/
theorem insertAt_conj_rotate_slots {u : Space R (Fin 3)}
    (hu : ∀ σ : Equiv.Perm (Fin 3), Space.relabelLegs R σ u = Equiv.Perm.sign σ • u)
    (D : Diagram V L) (v : V) :
    ((D.conj (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)))).conj
        (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))).insertAt R v u = D.insertAt R v u := by
  rw [insertAt_conj_swap_slots_neg hu _ v (by decide), insertAt_conj_swap_slots_neg hu D v
    (by decide), neg_neg]

/-- Insertion is associative: inserting at a vertex of an inserted graph is inserting the result
of the inner insertion. -/
theorem insertAt_replaceVertex_eq [Fintype W] [DecidableEq W] (D : Diagram V L) (v : V)
    (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices) (w : W) (u : Space R (Fin 3)) :
    (D.replaceVertex v E hE).insertAt R (Sum.inl w) u = D.insertAt R v (E.insertAt R w u) :=
  LinearMap.congr_fun (insertAt_replaceVertex D v hE w) u

/-- A connected graph with three legs has no edge joining two of its legs. So on the classes of
the connected graphs, the setting of the sources, the value zero of the definition is never
taken: the insertion of the class of `E` is the class of the graph with `E` in place of the
vertex. -/
theorem insertAt_cls_of_connected [Fintype W] (D : Diagram V L) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.Connected) :
    D.insertAt R v (E.cls R) = (D.replaceVertex v E hE.legsOnVertices).cls R := by
  rw [insertAt_cls, insertCls_of_legsOnVertices D v hE.legsOnVertices]

/-- Renaming the vertices of the ambient graph does not change the insertion. -/
theorem insertAt_relabel_eq {V' : Type*} [Fintype V'] [DecidableEq V'] (D : Diagram V L)
    (f : V ≃ V') (v : V) (u : Space R (Fin 3)) :
    (D.relabel f).insertAt R (f v) u = D.insertAt R v u :=
  LinearMap.congr_fun (insertAt_relabel D f v) u

end Properties

section Lambda

variable {V L : Type*} [DecidableEq L] [Fintype V] [DecidableEq V]

/-- The insertion of the sources: an element of Vogel's `Λ` is inserted at a trivalent vertex of a
connected graph, the same whichever vertex is taken, linearly in the element, and its unit, the
tripod, gives the graph back. -/
theorem insertAt_lambda (u u' : Lambda) (c : ℚ) (D : Diagram V L) (hD : D.Connected) (v w : V) :
    D.insertAt ℚ v (Lambda.val u) = D.insertAt ℚ w (Lambda.val u) ∧
      D.insertAt ℚ v (Lambda.val (c • u + u')) =
        c • D.insertAt ℚ v (Lambda.val u) + D.insertAt ℚ v (Lambda.val u') ∧
      ∀ one : Lambda, Lambda.val one = Diagram.tripod.cls ℚ →
        D.insertAt ℚ v (Lambda.val one) = D.cls ℚ :=
  ⟨Diagram.insertAt_eq_of_connected (fun σ => Lambda.relabelLegs_val u σ) D hD v w,
    by rw [map_add, map_smul, map_add, map_smul],
    fun one h => by rw [h, insertAt_tripod]⟩

end Lambda

end InsertionSanity

end Jacobi
