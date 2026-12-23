import Canon.Jacobi.ConnectedSumProduct
import Canon.Jacobi.ConnectedSum.Sanity
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Jacobi.Truncation

/-!
# Tests of the connected-sum product on the connected part of the space of closed diagrams over ℚ

The product is built from the class of the connected sum along the first half-edge of each
graph, extended bilinearly with the value zero on graphs that are not connected; it is the product
`connMul` of `A(∅; ℚ)conn`. It sends the classes of two connected graphs to the class of their
connected sum along any half-edge of each, joined in either of the two ways, and to zero when
that sum is not connected; it is the only bilinear map on the connected part with these values on
the classes of connected graphs. No vertices are created or removed: the product of classes of
graphs with `v` and `w` vertices lies in the part with `v + w` vertices. It is commutative and
associative, and it is the product of the ring without unit `A(∅; ℚ)conn`. The square of the theta
graph is the class of the necklace graph, two double edges joined in a ring, which is neither zero
nor the class of the theta graph; the weight system of the cross product takes the value `12` on
it. No element is a unit for the product.
-/

namespace Jacobi

namespace ConnectedSumProductSanity

open Diagram

/-- The product, built here from the class of the connected sum along the first half-edge of
each graph, is the product of `A(∅; R)conn` for the ring of rational numbers. -/
theorem connectedSumProduct_eq_connMul : connectedSumProduct = connMul ℚ := by
  refine LinearMap.ext₂ fun x y => Subtype.ext ?_
  show connectedSumMap (x : Space ℚ Empty) (y : Space ℚ Empty) = connSumMap ℚ x y
  rw [connectedSumMap_eq]

/-- The bilinear map that the product restricts sends the class of a graph that is not connected
to zero: the default of the construction, which no generator of the connected part meets. -/
theorem connectedSumMap_of_not_connected {n : ℕ} {D : Diagram (Fin n) Empty} (hD : ¬ D.Connected)
    (y : Space ℚ Empty) :
    connectedSumMap (Space.of ℚ n D) y = 0 ∧ connectedSumMap y (Space.of ℚ n D) = 0 := by
  rw [connectedSumMap_eq]
  exact ⟨connSumMap_of_not_connected_left ℚ hD y, connSumMap_of_not_connected_right ℚ hD y⟩

/-- The chosen data do not matter: the class of the connected sum along the first half-edge of
each of two connected graphs is the class of their connected sum along any half-edge of the first
and any half-edge of the second. -/
theorem connectedSumClass_eq_cls_connSum {n m : ℕ} {D : Diagram (Fin n) Empty}
    {E : Diagram (Fin m) Empty} (hD : D.Connected) (hE : E.Connected)
    (x : HalfEdge (Fin n) Empty) (y : HalfEdge (Fin m) Empty) :
    connectedSumClass n D m E =
      Space.relabelLegs ℚ (Equiv.sumEmpty Empty Empty) ((D.connSum E x y).cls ℚ) := by
  rw [connectedSumClass_eq]
  exact connSumOf_of_connected hD hE x y

/-- The class of the connected sum of the theta graph with itself along the first half-edge of
each is the class of the necklace graph. -/
theorem connectedSumClass_theta_theta : connectedSumClass 2 theta 2 theta = necklace.cls ℚ := by
  rw [connectedSumClass_eq_cls_connSum theta_connected theta_connected (Sum.inl (0, 0))
    (Sum.inl (0, 0)), cls_connSum_theta_theta]

/-- The bilinear map that the product restricts sends the classes of two connected graphs, on
any finite sets of vertices, to the class of their connected sum along any two half-edges. -/
theorem connectedSumMap_cls_cls {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {D : Diagram V Empty} {E : Diagram W Empty} (hD : D.Connected)
    (hE : E.Connected) (x : HalfEdge V Empty) (y : HalfEdge W Empty) :
    connectedSumMap (D.cls ℚ) (E.cls ℚ) =
      Space.relabelLegs ℚ (Equiv.sumEmpty Empty Empty) ((D.connSum E x y).cls ℚ) := by
  rw [connectedSumMap_eq]
  exact connSumMap_cls_cls ℚ hD hE x y

/-- The product of the classes of two connected graphs is the class of their connected sum along
any half-edge of the first and any half-edge of the second. -/
theorem connectedSumProduct_cls {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {D : Diagram V Empty} {E : Diagram W Empty} (hD : D.Connected)
    (hE : E.Connected) (x : HalfEdge V Empty) (y : HalfEdge W Empty) :
    (connectedSumProduct ⟨D.cls ℚ, cls_mem_connSubmodule hD⟩
        ⟨E.cls ℚ, cls_mem_connSubmodule hE⟩ : Space ℚ Empty) =
      Space.relabelLegs ℚ (Equiv.sumEmpty Empty Empty) ((D.connSum E x y).cls ℚ) := by
  rw [connectedSumProduct_eq_connMul]
  exact connMul_cls ℚ hD hE x y

/-- The two ways of joining the four ends of the cut edges give the same product: the sum along
`x` and the partner of `y` has the class of the product as well. -/
theorem connectedSumProduct_cls_pair {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {D : Diagram V Empty} {E : Diagram W Empty} (hD : D.Connected)
    (hE : E.Connected) (x : HalfEdge V Empty) (y : HalfEdge W Empty) :
    Space.relabelLegs ℚ (Equiv.sumEmpty Empty Empty) ((D.connSum E x (E.pair y)).cls ℚ) =
      (connectedSumProduct ⟨D.cls ℚ, cls_mem_connSubmodule hD⟩
        ⟨E.cls ℚ, cls_mem_connSubmodule hE⟩ : Space ℚ Empty) := by
  rw [connectedSumProduct_eq_connMul]
  exact (connMul_cls ℚ hD hE x (E.pair y)).symm

/-- The product is determined by the classes of the connected graphs: a bilinear map on the
connected part that sends the classes of any two connected graphs to the class of a connected sum
of theirs, along some half-edge of each, is the product. -/
theorem eq_connectedSumProduct_of_cls
    (f : ↥(connSubmodule ℚ Empty) →ₗ[ℚ] ↥(connSubmodule ℚ Empty) →ₗ[ℚ] ↥(connSubmodule ℚ Empty))
    (hf : ∀ {n m : ℕ} {D : Diagram (Fin n) Empty} {E : Diagram (Fin m) Empty} (hD : D.Connected)
      (hE : E.Connected), ∃ (x : HalfEdge (Fin n) Empty) (y : HalfEdge (Fin m) Empty),
      (f ⟨D.cls ℚ, cls_mem_connSubmodule hD⟩ ⟨E.cls ℚ, cls_mem_connSubmodule hE⟩ : Space ℚ Empty) =
        Space.relabelLegs ℚ (Equiv.sumEmpty Empty Empty) ((D.connSum E x y).cls ℚ)) :
    f = connectedSumProduct := by
  have key : ∀ {n m : ℕ} {D : Diagram (Fin n) Empty} {E : Diagram (Fin m) Empty}
      (hD : D.Connected) (hE : E.Connected) (h : Space.of ℚ n D ∈ connSubmodule ℚ Empty)
      (h' : Space.of ℚ m E ∈ connSubmodule ℚ Empty),
      f ⟨Space.of ℚ n D, h⟩ ⟨Space.of ℚ m E, h'⟩ =
        connectedSumProduct ⟨Space.of ℚ n D, h⟩ ⟨Space.of ℚ m E, h'⟩ := by
    intro n m D E hD hE h h'
    obtain ⟨x, y, hxy⟩ := hf hD hE
    have e : ∀ {k : ℕ} {G : Diagram (Fin k) Empty} (hG : G.Connected)
        (hk : Space.of ℚ k G ∈ connSubmodule ℚ Empty),
        (⟨Space.of ℚ k G, hk⟩ : ↥(connSubmodule ℚ Empty)) =
          ⟨G.cls ℚ, cls_mem_connSubmodule hG⟩ :=
      fun _ _ => Subtype.ext (cls_fin _ _).symm
    rw [e hD h, e hE h']
    exact Subtype.ext (hxy.trans (connectedSumProduct_cls hD hE x y).symm)
  have left : ∀ (a : Space ℚ Empty) (ha : a ∈ connSubmodule ℚ Empty) {m : ℕ}
      {E : Diagram (Fin m) Empty} (_ : E.Connected)
      (h' : Space.of ℚ m E ∈ connSubmodule ℚ Empty),
      f ⟨a, ha⟩ ⟨Space.of ℚ m E, h'⟩ = connectedSumProduct ⟨a, ha⟩ ⟨Space.of ℚ m E, h'⟩ := by
    intro a ha m E hE h'
    induction ha using Submodule.span_induction with
    | mem a h =>
      obtain ⟨n, D, hD, rfl⟩ := h
      exact key hD hE _ h'
    | zero =>
      show f 0 _ = connectedSumProduct 0 _
      rw [map_zero, map_zero]
    | add a b ha hb iha ihb =>
      show f (⟨a, ha⟩ + ⟨b, hb⟩) _ = connectedSumProduct (⟨a, ha⟩ + ⟨b, hb⟩) _
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, iha, ihb]
    | smul c a ha iha =>
      show f (c • ⟨a, ha⟩) _ = connectedSumProduct (c • ⟨a, ha⟩) _
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, iha]
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  obtain ⟨b, hb⟩ := b
  induction hb using Submodule.span_induction with
  | mem b h =>
    obtain ⟨m, E, hE, rfl⟩ := h
    exact left a.1 a.2 hE _
  | zero =>
    show f a 0 = connectedSumProduct a 0
    rw [map_zero, map_zero]
  | add b c hb hc ihb ihc =>
    show f a (⟨b, hb⟩ + ⟨c, hc⟩) = connectedSumProduct a (⟨b, hb⟩ + ⟨c, hc⟩)
    rw [map_add, map_add, ihb, ihc]
  | smul c b hb ihb =>
    show f a (c • ⟨b, hb⟩) = connectedSumProduct a (c • ⟨b, hb⟩)
    rw [map_smul, map_smul, ihb]

/-- No vertices are created or removed: the product of the classes of two connected graphs lies
in the part of the space spanned by the graphs with as many vertices as the two graphs have
together. -/
theorem connectedSumProduct_cls_mem_trivalentPart {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {D : Diagram V Empty} {E : Diagram W Empty} (hD : D.Connected)
    (hE : E.Connected) :
    (connectedSumProduct ⟨D.cls ℚ, cls_mem_connSubmodule hD⟩
        ⟨E.cls ℚ, cls_mem_connSubmodule hE⟩ : Space ℚ Empty) ∈
      Space.trivalentPart ℚ Empty (Fintype.card V + Fintype.card W) := by
  obtain ⟨x⟩ := hD.nonempty_halfEdge
  obtain ⟨y⟩ := hE.nonempty_halfEdge
  rw [connectedSumProduct_cls hD hE x y, ← cls_relabelLegs, ← Fintype.card_sum]
  exact Space.cls_mem_trivalentPart ℚ _

/-- The square of the class of the theta graph lies in the part with four vertices. -/
theorem connectedSumProduct_theta_theta_mem_trivalentPart :
    (connectedSumProduct ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩
        ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩ : Space ℚ Empty) ∈
      Space.trivalentPart ℚ Empty 4 :=
  connectedSumProduct_cls_mem_trivalentPart theta_connected theta_connected

/-- When the connected sum of two connected graphs is not connected, the product of their
classes is zero. -/
theorem connectedSumProduct_eq_zero_of_not_connected {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {D : Diagram V Empty} {E : Diagram W Empty} (hD : D.Connected)
    (hE : E.Connected) (x : HalfEdge V Empty) (y : HalfEdge W Empty)
    (h : ¬ (D.connSum E x y).Connected) :
    connectedSumProduct ⟨D.cls ℚ, cls_mem_connSubmodule hD⟩
      ⟨E.cls ℚ, cls_mem_connSubmodule hE⟩ = 0 := by
  rw [connectedSumProduct_eq_connMul]
  exact ConnectedSumSanity.connMul_eq_zero_of_connSum_not_connected ℚ hD hE x y h

/-- The product is commutative. -/
theorem connectedSumProduct_comm (x y : ↥(connSubmodule ℚ Empty)) :
    connectedSumProduct x y = connectedSumProduct y x := by
  rw [connectedSumProduct_eq_connMul]
  exact connMul_comm ℚ x y

/-- The product is associative. -/
theorem connectedSumProduct_assoc (x y z : ↥(connSubmodule ℚ Empty)) :
    connectedSumProduct (connectedSumProduct x y) z =
      connectedSumProduct x (connectedSumProduct y z) := by
  rw [connectedSumProduct_eq_connMul]
  exact connMul_assoc ℚ x y z

/-- The product is the multiplication of the commutative ring without unit `A(∅; ℚ)conn`. -/
theorem connectedSumProduct_eq_mul (x y : ↥(connSubmodule ℚ Empty)) :
    connectedSumProduct x y = x * y := by
  rw [connectedSumProduct_eq_connMul]
  rfl

/-- The square of the theta graph is the necklace graph: two double edges joined in a ring. -/
theorem connectedSumProduct_theta_theta :
    (connectedSumProduct ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩
        ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩ : Space ℚ Empty) =
      necklace.cls ℚ := by
  rw [connectedSumProduct_eq_connMul]
  exact ConnectedSumSanity.connMul_theta_theta ℚ

/-- The square of the theta graph, with both graphs written out. If `T` has two vertices joined
by three edges, the half-edge `i` of one to the half-edge `-i` of the other, and `N` has four
vertices with double edges between `0, 1` and between `2, 3` and single edges between `0, 3` and
between `1, 2`, then the square of the class of `T` is the class of `N`. -/
theorem connectedSumProduct_theta_theta_explicit (T : Diagram (Fin 2) Empty)
    (N : Diagram (Fin 4) Empty)
    (hT : T.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 1)))
    (hN : N.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inl (3, 0)) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inl (2, 0)) * Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) *
      Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 1)) * Equiv.swap (Sum.inl (2, 1)) (Sum.inl (3, 2)) *
      Equiv.swap (Sum.inl (2, 2)) (Sum.inl (3, 1)))
    (a : ↥(connSubmodule ℚ Empty)) (ha : (a : Space ℚ Empty) = T.cls ℚ) :
    (connectedSumProduct a a : Space ℚ Empty) = N.cls ℚ := by
  rw [connectedSumProduct_eq_connMul]
  exact ConnectedSumSanity.connMul_theta_theta_explicit ℚ T N hT hN a ha

/-- The square of the class of the theta graph is not zero: the product is not the zero map. -/
theorem connectedSumProduct_theta_theta_ne_zero :
    connectedSumProduct ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩
      ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩ ≠ 0 := by
  intro h
  have h1 := connectedSumProduct_theta_theta
  rw [h] at h1
  exact cls_necklace_ne_zero ℚ h1.symm

/-- The square of the class of the theta graph is not that class. -/
theorem connectedSumProduct_theta_theta_ne_theta :
    connectedSumProduct ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩
        ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩ ≠
      ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩ := by
  intro h
  have h1 := connectedSumProduct_theta_theta
  rw [h] at h1
  exact cls_necklace_ne_cls_theta ℚ h1.symm

/-- The weight system of the cross product takes the value `12` on the square of the theta
graph. -/
theorem epsilonWeight_connectedSumProduct_theta_theta (c : Empty → Fin 3) :
    Space.epsilonWeight ℚ c
        (connectedSumProduct ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩
          ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩ : Space ℚ Empty) = 12 := by
  rw [connectedSumProduct_eq_connMul]
  exact ConnectedSumSanity.epsilonWeight_connMul_theta_theta ℚ c

/-- The product has no unit. -/
theorem not_exists_connectedSumProduct_unit :
    ¬ ∃ e : ↥(connSubmodule ℚ Empty), ∀ x : ↥(connSubmodule ℚ Empty),
      connectedSumProduct e x = x := by
  rw [connectedSumProduct_eq_connMul]
  exact ConnectedSumSanity.not_exists_connMul_unit ℚ

end ConnectedSumProductSanity

end Jacobi
