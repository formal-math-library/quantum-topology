import Canon.Jacobi.Connected
import Canon.Lemmas.Jacobi.ConnSum

/-!
# The connected sum product on the connected part of the space of closed diagrams

The connected sum of two connected trivalent graphs along an edge of each is well defined on the
classes modulo AS and IHX, and is bilinear. It is the product of `A(∅; R)conn`.
-/

noncomputable section

namespace Jacobi

open Diagram

section gen

variable (R : Type*) [CommRing R]

open Classical in
/-- The class of the connected sum of two connected graphs without legs on standard vertex sets,
taken along the first half-edge of each, with the empty set of legs named by `Empty`; zero when
one of the two graphs is not connected. -/
def connSumOf : ∀ n : ℕ, Diagram (Fin n) Empty → ∀ m : ℕ, Diagram (Fin m) Empty → Space R Empty
  | .succ n, D, .succ m, E =>
    if D.Connected ∧ E.Connected then
      Space.relabelLegs R (Equiv.sumEmpty Empty Empty)
        ((D.connSum E (firstHalfEdge n Empty) (firstHalfEdge m Empty)).cls R)
    else 0
  | _, _, _, _ => 0

variable {R}

theorem connSumOf_of_not {n m : ℕ} (D : Diagram (Fin n) Empty) (E : Diagram (Fin m) Empty)
    (h : ¬ (D.Connected ∧ E.Connected)) : connSumOf R n D m E = 0 := by
  cases n <;> cases m <;> simp [connSumOf, h]

variable [Invertible (2 : R)]

theorem connSumOf_of_connected {n m : ℕ} {D : Diagram (Fin n) Empty} {E : Diagram (Fin m) Empty}
    (hD : D.Connected) (hE : E.Connected) (x : HalfEdge (Fin n) Empty)
    (y : HalfEdge (Fin m) Empty) :
    connSumOf R n D m E =
      Space.relabelLegs R (Equiv.sumEmpty Empty Empty) ((D.connSum E x y).cls R) := by
  obtain ⟨v, -, -⟩ := exists_eq_inl x
  obtain ⟨w, -, -⟩ := exists_eq_inl y
  cases n
  · exact v.elim0
  cases m
  · exact w.elim0
  rw [connSumOf, if_pos ⟨hD, hE⟩, cls_connSum_eq hD hE]

theorem connSumOf_relabel_left (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) (f : Equiv.Perm (Fin n)) :
    connSumOf R n (D.relabel f) m E = connSumOf R n D m E := by
  by_cases h : D.Connected ∧ E.Connected
  · obtain ⟨x⟩ := h.1.nonempty_halfEdge
    obtain ⟨y⟩ := h.2.nonempty_halfEdge
    rw [connSumOf_of_connected (h.1.relabel f) h.2 x y, connSumOf_of_connected h.1 h.2 x y,
      cls_connSum_relabel_left h.1 h.2]
  · rw [connSumOf_of_not _ _ h, connSumOf_of_not]
    rwa [connected_relabel_iff]

theorem connSumOf_relabel_right (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) (f : Equiv.Perm (Fin m)) :
    connSumOf R n D m (E.relabel f) = connSumOf R n D m E := by
  by_cases h : D.Connected ∧ E.Connected
  · obtain ⟨x⟩ := h.1.nonempty_halfEdge
    obtain ⟨y⟩ := h.2.nonempty_halfEdge
    rw [connSumOf_of_connected h.1 (h.2.relabel f) x y, connSumOf_of_connected h.1 h.2 x y,
      cls_connSum_relabel_right h.1 h.2]
  · rw [connSumOf_of_not _ _ h, connSumOf_of_not]
    rwa [connected_relabel_iff]

theorem connSumOf_swap_slots_left (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) (v : Fin n) {i j : Fin 3} (hij : i ≠ j) :
    connSumOf R n (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) m E =
      - connSumOf R n D m E := by
  by_cases h : D.Connected ∧ E.Connected
  · obtain ⟨x⟩ := h.1.nonempty_halfEdge
    obtain ⟨y⟩ := h.2.nonempty_halfEdge
    rw [connSumOf_of_connected (h.1.conj_swap_slots v i j) h.2 x y,
      connSumOf_of_connected h.1 h.2 x y, cls_connSum_swap_slots_left h.1 h.2 v hij, map_neg]
  · rw [connSumOf_of_not _ _ h, connSumOf_of_not, neg_zero]
    rwa [connected_conj_swap_slots_iff]

theorem connSumOf_swap_slots_right (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) (v : Fin m) {i j : Fin 3} (hij : i ≠ j) :
    connSumOf R n D m (E.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) =
      - connSumOf R n D m E := by
  by_cases h : D.Connected ∧ E.Connected
  · obtain ⟨x⟩ := h.1.nonempty_halfEdge
    obtain ⟨y⟩ := h.2.nonempty_halfEdge
    rw [connSumOf_of_connected h.1 (h.2.conj_swap_slots v i j) x y,
      connSumOf_of_connected h.1 h.2 x y, cls_connSum_swap_slots_right h.1 h.2 v hij, map_neg]
  · rw [connSumOf_of_not _ _ h, connSumOf_of_not, neg_zero]
    rwa [connected_conj_swap_slots_iff]

theorem connSumOf_ihx_left (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) {v w : Fin n} (hvw : v ≠ w)
    (hp : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    connSumOf R n D m E =
      connSumOf R n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) m E +
        connSumOf R n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) m E := by
  by_cases h : D.Connected ∧ E.Connected
  · obtain ⟨x⟩ := h.1.nonempty_halfEdge
    obtain ⟨y⟩ := h.2.nonempty_halfEdge
    rw [connSumOf_of_connected (h.1.conj_swap_ihx hp (by decide) (by decide)) h.2 x y,
      connSumOf_of_connected (h.1.conj_swap_ihx hp (by decide) (by decide)) h.2 x y,
      connSumOf_of_connected h.1 h.2 x y, cls_connSum_ihx_left h.1 h.2 hvw hp, map_add]
  · rw [connSumOf_of_not _ _ h, connSumOf_of_not, connSumOf_of_not, add_zero]
    · rwa [connected_conj_swap_ihx_iff hp (by decide) (by decide)]
    · rwa [connected_conj_swap_ihx_iff hp (by decide) (by decide)]

theorem connSumOf_ihx_right (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) {v w : Fin m} (hvw : v ≠ w)
    (hp : E.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    connSumOf R n D m E =
      connSumOf R n D m (E.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
        connSumOf R n D m (E.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  by_cases h : D.Connected ∧ E.Connected
  · obtain ⟨x⟩ := h.1.nonempty_halfEdge
    obtain ⟨y⟩ := h.2.nonempty_halfEdge
    rw [connSumOf_of_connected h.1 (h.2.conj_swap_ihx hp (by decide) (by decide)) x y,
      connSumOf_of_connected h.1 (h.2.conj_swap_ihx hp (by decide) (by decide)) x y,
      connSumOf_of_connected h.1 h.2 x y, cls_connSum_ihx_right h.1 h.2 hvw hp, map_add]
  · rw [connSumOf_of_not _ _ h, connSumOf_of_not, connSumOf_of_not, add_zero]
    · rwa [connected_conj_swap_ihx_iff hp (by decide) (by decide)]
    · rwa [connected_conj_swap_ihx_iff hp (by decide) (by decide)]

end gen

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The connected sum with a fixed graph on the left, on the space of diagrams without legs. -/
def connSumWith (n : ℕ) (D : Diagram (Fin n) Empty) : Space R Empty →ₗ[R] Space R Empty :=
  Space.lift (fun m E => connSumOf R n D m E)
    (fun m E f => connSumOf_relabel_right n D m E f)
    (fun m E v _ _ hij => connSumOf_swap_slots_right n D m E v hij)
    (fun m E _ _ hvw hp => connSumOf_ihx_right n D m E hvw hp)

theorem connSumWith_of (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ) (E : Diagram (Fin m) Empty) :
    connSumWith R n D (Space.of R m E) = connSumOf R n D m E :=
  Space.lift_of _ _ _ _ m E

/-- The connected sum as a bilinear map on the space of diagrams without legs: the classes of two
connected graphs go to the class of their connected sum, and the class of a graph that is not
connected is sent to zero in either argument. -/
def connSumMap : Space R Empty →ₗ[R] Space R Empty →ₗ[R] Space R Empty :=
  Space.lift (fun n D => connSumWith R n D)
    (fun n D f => Space.hom_ext fun m E => by
      rw [connSumWith_of, connSumWith_of, connSumOf_relabel_left])
    (fun n D v _ _ hij => Space.hom_ext fun m E => by
      rw [LinearMap.neg_apply, connSumWith_of, connSumWith_of,
        connSumOf_swap_slots_left n D m E v hij])
    (fun n D _ _ hvw hp => Space.hom_ext fun m E => by
      rw [LinearMap.add_apply, connSumWith_of, connSumWith_of, connSumWith_of]
      exact connSumOf_ihx_left n D m E hvw hp)

theorem connSumMap_of (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ) (E : Diagram (Fin m) Empty) :
    connSumMap R (Space.of R n D) (Space.of R m E) = connSumOf R n D m E := by
  rw [connSumMap, Space.lift_of, connSumWith_of]

theorem connSumWith_of_not_connected {n : ℕ} {D : Diagram (Fin n) Empty} (hD : ¬ D.Connected) :
    connSumWith R n D = 0 :=
  Space.hom_ext fun m E => by
    rw [connSumWith_of, connSumOf_of_not _ _ (fun h => hD h.1), LinearMap.zero_apply]

theorem connSumMap_of_not_connected_left {n : ℕ} {D : Diagram (Fin n) Empty} (hD : ¬ D.Connected)
    (y : Space R Empty) : connSumMap R (Space.of R n D) y = 0 := by
  rw [connSumMap, Space.lift_of, connSumWith_of_not_connected R hD, LinearMap.zero_apply]

/-- The connected sum map is symmetric. -/
theorem connSumMap_comm (x y : Space R Empty) : connSumMap R x y = connSumMap R y x := by
  have h : connSumMap R = (connSumMap R).flip := by
    refine Space.hom_ext fun n D => Space.hom_ext fun m E => ?_
    rw [LinearMap.flip_apply, connSumMap_of, connSumMap_of]
    by_cases h : D.Connected ∧ E.Connected
    · obtain ⟨a⟩ := h.1.nonempty_halfEdge
      obtain ⟨b⟩ := h.2.nonempty_halfEdge
      rw [connSumOf_of_connected h.1 h.2 a b, connSumOf_of_connected h.2 h.1 b a,
        cls_connSum_comm, Space.relabelLegs_relabelLegs]
      exact LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _
    · rw [connSumOf_of_not _ _ h, connSumOf_of_not _ _ (fun h' => h h'.symm)]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

theorem connSumMap_of_not_connected_right {m : ℕ} {E : Diagram (Fin m) Empty}
    (hE : ¬ E.Connected) (x : Space R Empty) : connSumMap R x (Space.of R m E) = 0 := by
  rw [connSumMap_comm, connSumMap_of_not_connected_left R hE]

/-- The connected sum map on the classes of two connected graphs without legs, on any finite
sets of vertices: the class of their connected sum along any two half-edges. -/
theorem connSumMap_cls_cls {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Diagram V Empty} {E : Diagram W Empty} (hD : D.Connected) (hE : E.Connected)
    (x : HalfEdge V Empty) (y : HalfEdge W Empty) :
    connSumMap R (D.cls R) (E.cls R) =
      Space.relabelLegs R (Equiv.sumEmpty Empty Empty) ((D.connSum E x y).cls R) := by
  rw [cls, cls, connSumMap_of,
    connSumOf_of_connected (hD.relabel _) (hE.relabel _)
      (vertexEquiv _ (Fintype.equivFin V) x) (vertexEquiv _ (Fintype.equivFin W) y),
    connSum_relabel_left, cls_relabel, connSum_relabel_right, cls_relabel]

theorem connSumMap_assoc_of (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) (k : ℕ) (F : Diagram (Fin k) Empty) :
    connSumMap R (connSumMap R (Space.of R n D) (Space.of R m E)) (Space.of R k F) =
      connSumMap R (Space.of R n D) (connSumMap R (Space.of R m E) (Space.of R k F)) := by
  by_cases hD : D.Connected
  swap
  · rw [connSumMap_of_not_connected_left R hD, connSumMap_of_not_connected_left R hD, map_zero,
      LinearMap.zero_apply]
  by_cases hE : E.Connected
  swap
  · rw [connSumMap_of_not_connected_right R hE, connSumMap_of_not_connected_left R hE, map_zero,
      map_zero, LinearMap.zero_apply]
  by_cases hF : F.Connected
  swap
  · rw [connSumMap_of_not_connected_right R hF, connSumMap_of_not_connected_right R hF, map_zero]
  obtain ⟨a⟩ := hD.nonempty_halfEdge
  obtain ⟨b⟩ := hE.nonempty_halfEdge
  obtain ⟨c⟩ := hF.nonempty_halfEdge
  by_cases hC : (D.connSum E a b).Connected
  swap
  · have h0 : Space.of R n D = 0 := by
      rw [← cls_fin]
      exact cls_eq_zero_of_connSum_not_connected hD hE a b hC
    simp only [h0, map_zero, LinearMap.zero_apply]
  by_cases hC' : (E.connSum F (E.pair b) c).Connected
  swap
  · have h0 : Space.of R m E = 0 := by
      rw [← cls_fin]
      exact cls_eq_zero_of_connSum_not_connected hE hF (E.pair b) c hC'
    simp only [h0, map_zero, LinearMap.zero_apply]
  have hb : b ≠ E.pair b := (E.pair_ne b).symm
  rw [← cls_fin n D, ← cls_fin m E, ← cls_fin k F, connSumMap_cls_cls R hD hE a b,
    connSumMap_cls_cls R hE hF (E.pair b) c, ← cls_relabelLegs, ← cls_relabelLegs,
    connSumMap_cls_cls R (hC.relabelLegs _) hF
      (legEquiv _ (Equiv.sumEmpty Empty Empty) (sumEquiv _ _ _ _ (Sum.inr (E.pair b)))) c,
    connSumMap_cls_cls R hD (hC'.relabelLegs _) a
      (legEquiv _ (Equiv.sumEmpty Empty Empty) (sumEquiv _ _ _ _ (Sum.inl b))),
    connSum_relabelLegs_left, connSum_relabelLegs_right, cls_relabelLegs, cls_relabelLegs,
    connSum_assoc D E F a hb c, map_sumAssocEquiv, cls_relabelLegs, cls_relabel,
    Space.relabelLegs_relabelLegs, Space.relabelLegs_relabelLegs, Space.relabelLegs_relabelLegs]
  exact LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _

/-- The connected sum map is associative. -/
theorem connSumMap_assoc (x y z : Space R Empty) :
    connSumMap R (connSumMap R x y) z = connSumMap R x (connSumMap R y z) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | hsmul r y hy => simp only [map_smul, LinearMap.smul_apply, hy]
    | hof m E =>
      induction z using Space.induction_on with
      | h0 => simp
      | hadd z z' hz hz' => simp only [map_add, hz, hz']
      | hsmul r z hz => simp only [map_smul, hz]
      | hof k F => exact connSumMap_assoc_of R n D m E k F

theorem connSumMap_mem {x y : Space R Empty} (hx : x ∈ connSubmodule R Empty)
    (hy : y ∈ connSubmodule R Empty) : connSumMap R x y ∈ connSubmodule R Empty := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, D, hD, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨m, E, hE, rfl⟩
      obtain ⟨a⟩ := hD.nonempty_halfEdge
      obtain ⟨b⟩ := hE.nonempty_halfEdge
      by_cases hC : (D.connSum E a b).Connected
      · rw [connSumMap_of, connSumOf_of_connected hD hE a b]
        exact Space.relabelLegs_mem_connSubmodule _ (cls_mem_connSubmodule hC)
      · have h0 : Space.of R n D = 0 := by
          rw [← cls_fin]
          exact cls_eq_zero_of_connSum_not_connected hD hE a b hC
        rw [h0, map_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
  · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

/-- The product of `A(∅; R)conn`, the connected part of the space of trivalent graphs without
legs modulo AS and IHX, as a bilinear map: the product of the classes of two connected graphs is
the class of their connected sum, the graph obtained by cutting an edge of each and joining the
four ends crosswise.

See more: ohtsuki-problems-invariants p.147 ; cdm-vassiliev-book p.209
Convention: for rings with 2 invertible; the circle without vertices is no graph, so in characteristic zero there is no unit; the sum is at the first half-edge of each graph, and its class does not depend on the half-edges; a graph that is not connected goes to zero, a default met by no generator of A(∅)conn. -/
def connMul : ↥(connSubmodule R Empty) →ₗ[R] ↥(connSubmodule R Empty) →ₗ[R]
    ↥(connSubmodule R Empty) :=
  LinearMap.mk₂ R (fun x y => ⟨connSumMap R x y, connSumMap_mem R x.2 y.2⟩)
    (fun x x' y => Subtype.ext (by simp))
    (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp))
    (fun c x y => Subtype.ext (by simp))

theorem connMul_coe (x y : ↥(connSubmodule R Empty)) :
    (connMul R x y : Space R Empty) = connSumMap R x y :=
  rfl

/-- The product of `A(∅; R)conn` is commutative. -/
theorem connMul_comm (x y : ↥(connSubmodule R Empty)) : connMul R x y = connMul R y x :=
  Subtype.ext (connSumMap_comm R x y)

/-- The product of `A(∅; R)conn` is associative. -/
theorem connMul_assoc (x y z : ↥(connSubmodule R Empty)) :
    connMul R (connMul R x y) z = connMul R x (connMul R y z) :=
  Subtype.ext (connSumMap_assoc R x y z)

/-- `A(∅; R)conn` with the connected sum product: a commutative ring without unit. -/
instance : NonUnitalCommRing ↥(connSubmodule R Empty) where
  __ : AddCommGroup ↥(connSubmodule R Empty) := inferInstance
  mul x y := connMul R x y
  left_distrib x := map_add (connMul R x)
  right_distrib x y z := LinearMap.map_add₂ (connMul R) x y z
  zero_mul := LinearMap.map_zero₂ (connMul R)
  mul_zero x := map_zero (connMul R x)
  mul_assoc := connMul_assoc R
  mul_comm := connMul_comm R

instance : IsScalarTower R ↥(connSubmodule R Empty) ↥(connSubmodule R Empty) :=
  ⟨fun r x y => LinearMap.map_smul₂ (connMul R) r x y⟩

instance : SMulCommClass R ↥(connSubmodule R Empty) ↥(connSubmodule R Empty) :=
  ⟨fun r x y => (map_smul (connMul R x) r y).symm⟩

variable {R} in
theorem mul_eq_connMul (x y : ↥(connSubmodule R Empty)) : x * y = connMul R x y :=
  rfl

/-- The product of the classes of two connected graphs without legs, on any finite sets of
vertices, is the class of their connected sum along any two half-edges. -/
theorem connMul_cls {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Diagram V Empty} {E : Diagram W Empty} (hD : D.Connected) (hE : E.Connected)
    (x : HalfEdge V Empty) (y : HalfEdge W Empty) :
    (connMul R ⟨D.cls R, cls_mem_connSubmodule hD⟩ ⟨E.cls R, cls_mem_connSubmodule hE⟩ :
        Space R Empty) =
      Space.relabelLegs R (Equiv.sumEmpty Empty Empty) ((D.connSum E x y).cls R) :=
  connSumMap_cls_cls R hD hE x y

end Jacobi
