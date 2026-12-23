import Canon.Jacobi.ConnectedSum
import Canon.Lemmas.Jacobi.EpsilonWeight

/-!
# Tests for the connected sum product on the connected part of the space of closed diagrams

The product is commutative and associative, it sends the classes of two connected graphs to the
class of their connected sum along any two half-edges, joined in either way, and to zero when
that sum is not connected; the square of the theta graph is the class of the necklace graph,
which is neither zero nor the class of the theta graph; and in characteristic zero the product
has no unit.
-/

namespace Jacobi

namespace ConnectedSumSanity

open Diagram

section

variable (R : Type) [CommRing R] [Invertible (2 : R)]

/-- The product is commutative. -/
theorem connMul_comm_test (x y : ↥(connSubmodule R Empty)) : connMul R x y = connMul R y x :=
  connMul_comm R x y

/-- The product is associative. -/
theorem connMul_assoc_test (x y z : ↥(connSubmodule R Empty)) :
    connMul R (connMul R x y) z = connMul R x (connMul R y z) :=
  connMul_assoc R x y z

/-- The product of the classes of two connected graphs is the class of their connected sum along
any half-edge of the first and any half-edge of the second. -/
theorem connMul_cls_test {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Diagram V Empty} {E : Diagram W Empty} (hD : D.Connected) (hE : E.Connected)
    (x : HalfEdge V Empty) (y : HalfEdge W Empty) :
    (connMul R ⟨D.cls R, cls_mem_connSubmodule hD⟩ ⟨E.cls R, cls_mem_connSubmodule hE⟩ :
        Space R Empty) =
      Space.relabelLegs R (Equiv.sumEmpty Empty Empty) ((D.connSum E x y).cls R) :=
  connMul_cls R hD hE x y

/-- The two ways of joining the four ends of the cut edges give the same product: the sum along
`x` and the partner of `y` has the class of the product as well. -/
theorem connMul_cls_pair_test {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Diagram V Empty} {E : Diagram W Empty} (hD : D.Connected) (hE : E.Connected)
    (x : HalfEdge V Empty) (y : HalfEdge W Empty) :
    Space.relabelLegs R (Equiv.sumEmpty Empty Empty) ((D.connSum E x (E.pair y)).cls R) =
      (connMul R ⟨D.cls R, cls_mem_connSubmodule hD⟩ ⟨E.cls R, cls_mem_connSubmodule hE⟩ :
        Space R Empty) :=
  (connMul_cls R hD hE x (E.pair y)).symm

/-- When the connected sum of two connected graphs is not connected, which happens only if both
cut edges are bridges, the product of their classes is zero. -/
theorem connMul_eq_zero_of_connSum_not_connected {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {D : Diagram V Empty} {E : Diagram W Empty} (hD : D.Connected)
    (hE : E.Connected) (x : HalfEdge V Empty) (y : HalfEdge W Empty)
    (h : ¬ (D.connSum E x y).Connected) :
    connMul R ⟨D.cls R, cls_mem_connSubmodule hD⟩ ⟨E.cls R, cls_mem_connSubmodule hE⟩ = 0 := by
  have h0 : (⟨D.cls R, cls_mem_connSubmodule hD⟩ : ↥(connSubmodule R Empty)) = 0 :=
    Subtype.ext (cls_eq_zero_of_connSum_not_connected hD hE x y h)
  rw [h0, map_zero, LinearMap.zero_apply]

/-- The square of the theta graph is the necklace graph: two double edges joined in a ring. -/
theorem connMul_theta_theta :
    (connMul R ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩
        ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩ : Space R Empty) =
      necklace.cls R := by
  rw [connMul_cls R theta_connected theta_connected (Sum.inl (0, 0)) (Sum.inl (0, 0)),
    cls_connSum_theta_theta]

/-- The square of the theta graph in the ring structure of the connected part. -/
theorem theta_mul_theta :
    (((⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩ : ↥(connSubmodule R Empty)) *
        ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩ : ↥(connSubmodule R Empty)) :
        Space R Empty) =
      (connMul R ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩
        ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩ : Space R Empty) :=
  rfl

/-- The square of the theta graph, with both graphs written out. If `T` has two vertices joined
by three edges, the half-edge `i` of one to the half-edge `-i` of the other, and `N` has four
vertices with double edges between `0, 1` and between `2, 3` and single edges between `0, 3` and
between `1, 2`, then the square of the class of `T` is the class of `N`. -/
theorem connMul_theta_theta_explicit (T : Diagram (Fin 2) Empty) (N : Diagram (Fin 4) Empty)
    (hT : T.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 1)))
    (hN : N.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inl (3, 0)) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inl (2, 0)) * Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) *
      Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 1)) * Equiv.swap (Sum.inl (2, 1)) (Sum.inl (3, 2)) *
      Equiv.swap (Sum.inl (2, 2)) (Sum.inl (3, 1)))
    (a : ↥(connSubmodule R Empty)) (ha : (a : Space R Empty) = T.cls R) :
    (connMul R a a : Space R Empty) = N.cls R := by
  have hT' : T = theta := Diagram.ext fun x => by
    rw [hT]
    revert x
    decide
  have hN' : N = necklace := Diagram.ext fun x => by
    rw [hN]
    revert x
    decide
  have ha' : a = ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩ :=
    Subtype.ext (ha.trans (congrArg (Diagram.cls R) hT'))
  rw [ha', hN']
  exact connMul_theta_theta R

/-- The square of the class of the theta graph, written out as above, does not vanish in
characteristic zero: the product is not the zero map. -/
theorem connMul_theta_theta_ne_zero [CharZero R] (T : Diagram (Fin 2) Empty)
    (hT : T.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 1)))
    (a : ↥(connSubmodule R Empty)) (ha : (a : Space R Empty) = T.cls R) :
    connMul R a a ≠ 0 := by
  have hT' : T = theta := Diagram.ext fun x => by
    rw [hT]
    revert x
    decide
  have ha' : a = ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩ :=
    Subtype.ext (ha.trans (congrArg (Diagram.cls R) hT'))
  intro h
  have h1 := connMul_theta_theta R
  rw [← ha', h] at h1
  exact cls_necklace_ne_zero R h1.symm

/-- The square of the class of the theta graph is not that class in characteristic zero. -/
theorem connMul_theta_theta_ne_theta [CharZero R] (T : Diagram (Fin 2) Empty)
    (hT : T.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 1)))
    (a : ↥(connSubmodule R Empty)) (ha : (a : Space R Empty) = T.cls R) :
    connMul R a a ≠ a := by
  have hT' : T = theta := Diagram.ext fun x => by
    rw [hT]
    revert x
    decide
  have ha' : a = ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩ :=
    Subtype.ext (ha.trans (congrArg (Diagram.cls R) hT'))
  intro h
  have h1 := connMul_theta_theta R
  rw [← ha', h, ha'] at h1
  exact cls_necklace_ne_cls_theta R h1.symm

/-- The weight system of the cross product takes the value `12` on the square of the theta
graph. -/
theorem epsilonWeight_connMul_theta_theta (c : Empty → Fin 3) :
    Space.epsilonWeight R c
        (connMul R ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩
          ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩ : Space R Empty) = 12 := by
  rw [connMul_theta_theta, Space.epsilonWeight_cls, stateSum_epsilonInt_necklace]
  norm_num

/-- The part of the weight system of the cross product on the graphs with two vertices: the linear
functional on the space of closed diagrams that sends the class of a graph with two vertices to
its state sum, and the class of a graph with another number of vertices to zero. -/
noncomputable def weightTwo : Space R Empty →ₗ[R] R :=
  Space.lift
    (fun n D => if n = 2 then Space.epsilonWeight R (fun e : Empty => e.elim) (Space.of R n D)
      else 0)
    (fun n D e => by simp only [Space.of_relabel])
    (fun n D v i j hij => by
      simp only [Space.of_swap_slots _ _ _ hij, map_neg]
      split_ifs <;> simp)
    (fun n D v w hvw h => by
      split_ifs
      · rw [← map_add, ← Space.of_ihx _ _ hvw h]
      · simp)

/-- In characteristic zero the connected sum product has no unit: the product of an element of
`A(∅; R)conn` with the theta graph is a combination of graphs with at least four vertices, and
the theta graph, with two vertices, is not. -/
theorem not_exists_connMul_unit [CharZero R] :
    ¬ ∃ e : ↥(connSubmodule R Empty), ∀ x : ↥(connSubmodule R Empty), connMul R e x = x := by
  rintro ⟨e, he⟩
  have key : ∀ (x : Space R Empty) (hx : x ∈ connSubmodule R Empty),
      weightTwo R (connMul R ⟨x, hx⟩ ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩ :
        Space R Empty) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, D, hD, rfl⟩ := hx
      have hn : n ≠ 0 := by
        rintro rfl
        obtain ⟨a⟩ := hD.1
        rcases a with a | a
        · exact a.elim0
        · exact a.elim
      have h1 : (⟨Space.of R n D, Submodule.subset_span ⟨n, D, hD, rfl⟩⟩ :
          ↥(connSubmodule R Empty)) = ⟨D.cls R, cls_mem_connSubmodule hD⟩ :=
        Subtype.ext (cls_fin n D).symm
      rw [h1, connMul_cls R hD theta_connected (Sum.inl (⟨0, Nat.pos_of_ne_zero hn⟩, 0))
        (Sum.inl (0, 0)), cls, Space.relabelLegs_of, weightTwo, Space.lift_of, if_neg]
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    | zero =>
      have h0 : (⟨0, Submodule.zero_mem _⟩ : ↥(connSubmodule R Empty)) = 0 := rfl
      rw [h0, map_zero, LinearMap.zero_apply, Submodule.coe_zero, map_zero]
    | add x y hx hy ihx ihy =>
      have h2 : (⟨x + y, Submodule.add_mem _ hx hy⟩ : ↥(connSubmodule R Empty)) =
          ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [h2, map_add, LinearMap.add_apply, Submodule.coe_add, map_add, ihx, ihy, add_zero]
    | smul r x hx ih =>
      have h3 : (⟨r • x, Submodule.smul_mem _ r hx⟩ : ↥(connSubmodule R Empty)) =
          r • ⟨x, hx⟩ := rfl
      rw [h3, map_smul, LinearMap.smul_apply, Submodule.coe_smul, map_smul, ih, smul_zero]
  have h1 := congrArg (fun z : ↥(connSubmodule R Empty) => weightTwo R (z : Space R Empty))
    (he ⟨theta.cls R, cls_mem_connSubmodule theta_connected⟩)
  simp only at h1
  rw [key e.1 e.2, weightTwo, cls_fin, Space.lift_of, if_pos rfl, ← cls_fin,
    Space.epsilonWeight_cls, stateSum_epsilonInt_theta] at h1
  norm_num at h1

end

end ConnectedSumSanity

end Jacobi
