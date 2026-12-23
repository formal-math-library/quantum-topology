import Canon.Jacobi.Truncation
import Canon.Jacobi.Connected
import Canon.Lemmas.Jacobi.Connected
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The algebra of trivalent graphs is the symmetric algebra of its connected part

A trivalent graph is in one way a disjoint union of connected graphs, and a relation AS or IHX
takes place in one component. Hence the algebra `A(∅; R)` of trivalent graphs modulo AS and IHX,
whose product is the disjoint union, is the symmetric algebra of the submodule `A(∅; R)conn`
spanned by the connected graphs, over every commutative ring `R`.

## Main result

* `Checks.ConnectedPart.isSymmetricAlgebra_connSubmodule`.
-/

noncomputable section

open Jacobi Jacobi.Diagram Function

namespace Checks.ConnectedPart

variable {V W U ι κ : Type*}

/-- The vertex of a half-edge of a graph without legs. -/
def vert : HalfEdge V Empty → V := Sum.elim Prod.fst Empty.elim

/-- In a graph without legs the vertex of a half-edge is a trivalent vertex. -/
theorem vertexOf_eq_vert (x : HalfEdge V Empty) : vertexOf x = Sum.inl (vert x) := by
  rcases x with ⟨v, i⟩ | l
  · rfl
  · exact l.elim

/-- The two ends of an edge of a graph without legs lie at linked vertices. -/
theorem linked_vert_pair (D : Diagram V Empty) (x : HalfEdge V Empty) :
    D.Linked (Sum.inl (vert x)) (Sum.inl (vert (D.pair x))) := by
  have h := D.linked_pair x
  rwa [vertexOf_eq_vert, vertexOf_eq_vert] at h

/-- A function on the vertices with the same value at the two ends of every edge has the same value
at linked vertices. -/
theorem eq_of_linked {D : Diagram V Empty} {g : V → ι}
    (hg : ∀ x, g (vert (D.pair x)) = g (vert x)) {v w : V}
    (h : D.Linked (Sum.inl v) (Sum.inl w)) : g v = g w := by
  suffices H : ∀ b : V ⊕ Empty, D.Linked (Sum.inl v) b → g v = Sum.elim g Empty.elim b from H _ h
  intro b hb
  induction hb with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨x, rfl, rfl⟩ := hbc
    rw [vertexOf_eq_vert] at ih ⊢
    exact ih.trans (hg x).symm

/-- The half-edges of a graph without legs, moved along a map of the vertices. -/
def mapSlots (φ : W → V) : HalfEdge W Empty → HalfEdge V Empty := Sum.map (Prod.map φ id) id

/-- A half-edge moved along a map of the vertices lies at the image of its vertex. -/
theorem vert_mapSlots (φ : W → V) (x : HalfEdge W Empty) : vert (mapSlots φ x) = φ (vert x) := by
  rcases x with ⟨v, i⟩ | l
  · rfl
  · exact l.elim

/-- Moving a half-edge along a composite of maps of the vertices is moving it along one map after
the other. -/
theorem mapSlots_comp (ψ : V → U) (φ : W → V) (x : HalfEdge W Empty) :
    mapSlots (ψ ∘ φ) x = mapSlots ψ (mapSlots φ x) := by
  rcases x with ⟨v, i⟩ | l
  · rfl
  · exact l.elim

/-- An injective map of the vertices moves different half-edges to different half-edges. -/
theorem mapSlots_injective {φ : W → V} (hφ : Injective φ) : Injective (mapSlots φ) :=
  Sum.map_injective.2 ⟨hφ.prodMap injective_id, injective_id⟩

/-- The map `φ` of the vertices takes the edges of the graph `E` to edges of the graph `D`. For an
injective `φ` this says that `E` is a union of components of `D`. -/
def IsOver (φ : W → V) (E : Diagram W Empty) (D : Diagram V Empty) : Prop :=
  ∀ x, mapSlots φ (E.pair x) = D.pair (mapSlots φ x)

/-- The identity of the vertices takes the edges of a graph to edges of this graph. -/
theorem isOver_id (D : Diagram V Empty) : IsOver id D D := fun x => by
  rw [mapSlots, Prod.map_id, Sum.map_id_id, id, id]

/-- If two maps of vertices take edges to edges, so does their composite. -/
theorem IsOver.comp {φ : W → V} {ψ : V → U} {E : Diagram W Empty} {D : Diagram V Empty}
    {F : Diagram U Empty} (hψ : IsOver ψ D F) (hφ : IsOver φ E D) : IsOver (ψ ∘ φ) E F :=
  fun x => by rw [mapSlots_comp, mapSlots_comp, hφ, hψ]

/-- Linked vertices go to linked vertices. -/
theorem IsOver.linked {φ : W → V} {E : Diagram W Empty} {D : Diagram V Empty} (hφ : IsOver φ E D)
    {v w : W} (h : E.Linked (Sum.inl v) (Sum.inl w)) :
    D.Linked (Sum.inl (φ v)) (Sum.inl (φ w)) :=
  Linked.map (mapSlots φ) (fun x => (hφ x).symm)
    (fun x y hxy => Linked.of_eq (by
      rw [vertexOf_eq_vert, vertexOf_eq_vert] at hxy
      rw [vertexOf_eq_vert, vertexOf_eq_vert, vert_mapSlots, vert_mapSlots, Sum.inl_injective hxy]))
    h (Sum.inl (v, 0)) (Sum.inl (w, 0)) rfl rfl

/-- A bijection of the vertices takes the edges of a graph to the edges of the graph relabelled by
it. -/
theorem isOver_relabel (D : Diagram V Empty) (e : V ≃ W) : IsOver e D (D.relabel e) := fun x =>
  (map_pair_apply (vertexEquiv Empty e) D x).symm

/-- Two vertices are linked after a relabelling exactly when they were linked before. -/
theorem linked_relabel_iff (D : Diagram V Empty) (e : V ≃ W) (v w : V) :
    (D.relabel e).Linked (Sum.inl (e v)) (Sum.inl (e w)) ↔ D.Linked (Sum.inl v) (Sum.inl w) := by
  refine ⟨fun h => ?_, (isOver_relabel D e).linked⟩
  have h' := (isOver_relabel (D.relabel e) e.symm).linked h
  rwa [relabel_relabel, Equiv.self_trans_symm, relabel_refl, e.symm_apply_apply,
    e.symm_apply_apply] at h'

/-- The first of two graphs is a union of components of their disjoint union. -/
theorem isOver_inl (D : Diagram V Empty) (E : Diagram W Empty) :
    IsOver Sum.inl D (D.closedSum E) := by
  rintro (⟨v, i⟩ | l)
  · exact (closedSum_pair_inl D E v i).symm
  · exact l.elim

/-- The second of two graphs is a union of components of their disjoint union. -/
theorem isOver_inr (D : Diagram V Empty) (E : Diagram W Empty) :
    IsOver Sum.inr E (D.closedSum E) := by
  rintro (⟨v, i⟩ | l)
  · exact (closedSum_pair_inr D E v i).symm
  · exact l.elim

/-- If two graphs map to a third one, edges to edges, then so does their disjoint union. -/
theorem IsOver.sumElim {D : Diagram U Empty} {E : Diagram V Empty} {F : Diagram W Empty}
    {φ : V → U} {ψ : W → U} (hφ : IsOver φ E D) (hψ : IsOver ψ F D) :
    IsOver (Sum.elim φ ψ) (E.closedSum F) D := by
  rintro (⟨v | w, i⟩ | l)
  · rw [show (Sum.inl (Sum.inl v, i) : HalfEdge (V ⊕ W) Empty) = mapSlots Sum.inl (Sum.inl (v, i))
      from rfl, ← isOver_inl, ← mapSlots_comp, ← mapSlots_comp]
    exact hφ _
  · rw [show (Sum.inl (Sum.inr w, i) : HalfEdge (V ⊕ W) Empty) = mapSlots Sum.inr (Sum.inl (w, i))
      from rfl, ← isOver_inr, ← mapSlots_comp, ← mapSlots_comp]
    exact hψ _
  · exact l.elim

/-- Two graphs that are carried to the same union of components have the same class. -/
theorem cls_eq_cls (R : Type*) [CommRing R] [Fintype V] [Fintype W] {E : Diagram V Empty}
    {F : Diagram W Empty} {D : Diagram U Empty} {φ : V → U} {ψ : W → U} (hE : IsOver φ E D)
    (hF : IsOver ψ F D) (hψ : Injective ψ) (e : V ≃ W) (he : ∀ v, ψ (e v) = φ v) :
    E.cls R = F.cls R := by
  have h : E.relabel e = F := by
    refine Diagram.ext fun x => mapSlots_injective hψ ?_
    obtain ⟨y, rfl⟩ := (vertexEquiv Empty e).surjective x
    have h1 : (E.relabel e).pair (vertexEquiv Empty e y) = mapSlots e (E.pair y) :=
      map_pair_apply (vertexEquiv Empty e) E y
    have h2 : vertexEquiv Empty e y = mapSlots e y := rfl
    have h3 : ψ ∘ e = φ := funext he
    rw [h1, hF, h2, ← mapSlots_comp, ← mapSlots_comp, h3, hE]
  rw [← h, cls_relabel]

/-- The half-edges at the vertices of a set, as the half-edges of a graph on this set. -/
def slotsEquiv (P : V → Prop) :
    {x : HalfEdge V Empty // P (vert x)} ≃ HalfEdge {v // P v} Empty where
  toFun
    | ⟨Sum.inl (v, i), h⟩ => Sum.inl (⟨v, h⟩, i)
  invFun
    | Sum.inl (v, i) => ⟨Sum.inl (v.1, i), v.2⟩
  left_inv := by
    rintro ⟨⟨v, i⟩ | l, h⟩
    · rfl
    · exact l.elim
  right_inv := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact l.elim

/-- The two ends of an edge lie both in a union of components, or none of them does. -/
theorem vert_pair_iff (D : Diagram V Empty) {P : V → Prop}
    (hP : ∀ v w, D.Linked (Sum.inl v) (Sum.inl w) → P v → P w) (x : HalfEdge V Empty) :
    P (vert (D.pair x)) ↔ P (vert x) :=
  ⟨hP _ _ (linked_vert_pair D x).symm, hP _ _ (linked_vert_pair D x)⟩

/-- The part of a graph on a set of vertices that is a union of components. -/
def part (D : Diagram V Empty) (P : V → Prop)
    (hP : ∀ v w, D.Linked (Sum.inl v) (Sum.inl w) → P v → P w) : Diagram {v // P v} Empty :=
  haveI := D.finite_vertices
  ofPerm (slotsEquiv P) (D.pair.subtypePerm (vert_pair_iff D hP))
    (fun a => Subtype.ext (D.pair_pair a.1))
    (fun a h => D.pair_ne a.1 (congrArg Subtype.val h))

/-- The part of a graph on a union of components has the edges of the graph. -/
theorem isOver_part (D : Diagram V Empty) (P : V → Prop)
    (hP : ∀ v w, D.Linked (Sum.inl v) (Sum.inl w) → P v → P w) :
    IsOver Subtype.val (part D P hP) D := by
  intro x
  have key : ∀ y : {x : HalfEdge V Empty // P (vert x)},
      mapSlots Subtype.val (slotsEquiv P y) = y.1 := by
    rintro ⟨⟨v, i⟩ | l, h⟩
    · rfl
    · exact l.elim
  obtain ⟨y, rfl⟩ := (slotsEquiv P).surjective x
  have h : (part D P hP).pair (slotsEquiv P y) =
      slotsEquiv P (D.pair.subtypePerm (vert_pair_iff D hP) y) :=
    congrArg (fun z => slotsEquiv P (D.pair.subtypePerm (vert_pair_iff D hP) z))
      ((slotsEquiv P).symm_apply_apply y)
  rw [h, key, key]
  rfl

/-- Vertices of a union of components that are linked in the graph are linked in this part. -/
theorem linked_part (D : Diagram V Empty) (P : V → Prop)
    (hP : ∀ v w, D.Linked (Sum.inl v) (Sum.inl w) → P v → P w) (a : {v // P v}) {b : V ⊕ Empty}
    (h : D.Linked (Sum.inl a.1) b) :
    ∃ b' : {v // P v}, b = Sum.inl b'.1 ∧ (part D P hP).Linked (Sum.inl a) (Sum.inl b') := by
  induction h with
  | refl => exact ⟨a, rfl, Linked.refl _ _⟩
  | tail _ hbc ih =>
    obtain ⟨b', rfl, hab⟩ := ih
    obtain ⟨x, hx, rfl⟩ := hbc
    rw [vertexOf_eq_vert] at hx
    rcases x with ⟨v, i⟩ | l
    · obtain rfl : v = b'.1 := Sum.inl_injective hx
      refine ⟨vert ((part D P hP).pair (Sum.inl (b', i))), ?_,
        hab.trans (linked_vert_pair (part D P hP) (Sum.inl (b', i)))⟩
      rw [vertexOf_eq_vert, ← vert_mapSlots Subtype.val, isOver_part]
      rfl
    · exact l.elim

/-- The part of a graph on a union of components, all of whose vertices are linked, is
connected. -/
theorem connected_part (D : Diagram V Empty) (P : V → Prop)
    (hP : ∀ v w, D.Linked (Sum.inl v) (Sum.inl w) → P v → P w) (h0 : ∃ v, P v)
    (h : ∀ v w, P v → P w → D.Linked (Sum.inl v) (Sum.inl w)) : (part D P hP).Connected := by
  obtain ⟨v, hv⟩ := h0
  refine ⟨⟨Sum.inl ⟨v, hv⟩⟩, ?_⟩
  rintro (a | a) (b | b)
  · obtain ⟨b', hb, hab⟩ := linked_part D P hP a (h a.1 b.1 a.2 b.2)
    obtain rfl : b = b' := Subtype.ext (Sum.inl_injective hb)
    exact hab
  · exact b.elim
  · exact a.elim
  · exact a.elim

/-- A function on the vertices is the list of components of a graph without legs when it takes
every value, and takes the same value at two vertices if and only if these are linked. -/
structure IsComponents (D : Diagram V Empty) (c : V → ι) : Prop where
  surjective : Surjective c
  linked_iff : ∀ v w, D.Linked (Sum.inl v) (Sum.inl w) ↔ c v = c w

namespace IsComponents

variable {D : Diagram V Empty} {c : V → ι} (hc : IsComponents D c)

include hc in
/-- A vertex that is linked to a vertex of the component `i` lies in the component `i`. -/
theorem closed (i : ι) (v w : V) (h : D.Linked (Sum.inl v) (Sum.inl w)) (hv : c v = i) :
    c w = i :=
  ((hc.linked_iff v w).1 h).symm.trans hv

/-- The component with the given index. -/
def comp (i : ι) : Diagram {v // c v = i} Empty := part D (fun v => c v = i) (hc.closed i)

/-- The component with a given index has the edges of the graph. -/
theorem isOver_comp (i : ι) : IsOver Subtype.val (hc.comp i) D := isOver_part D _ _

/-- Each component of a graph is connected. -/
theorem connected_comp (i : ι) : (hc.comp i).Connected :=
  connected_part D _ _ (hc.surjective i) fun v w hv hw => (hc.linked_iff v w).2 (hv.trans hw.symm)

variable [DecidableEq V]

/-- An exchange of two half-edges that joins and splits no components does not touch the
components without these half-edges. -/
theorem comp_conj_of_ne {a b : HalfEdge V Empty}
    (hc' : IsComponents (D.conj (Equiv.swap a b)) c) {i : ι} (ha : c (vert a) ≠ i)
    (hb : c (vert b) ≠ i) : hc'.comp i = hc.comp i := by
  have key : ∀ y : HalfEdge {v // c v = i} Empty,
      Equiv.swap a b (mapSlots Subtype.val y) = mapSlots Subtype.val y := fun y => by
    have h : c (vert (mapSlots Subtype.val y)) = i := by
      rw [vert_mapSlots]
      exact (vert y).2
    exact Equiv.swap_apply_of_ne_of_ne (fun h' => ha (h' ▸ h)) fun h' => hb (h' ▸ h)
  refine Diagram.ext fun x => mapSlots_injective Subtype.val_injective ?_
  rw [hc'.isOver_comp, map_pair, Equiv.symm_swap, key, ← hc.isOver_comp, key]

/-- An exchange of two half-edges that joins and splits no components is such an exchange in the
component of these half-edges. -/
theorem comp_conj {i : ι} (a b : HalfEdge {v // c v = i} Empty)
    (hc' : IsComponents
      (D.conj (Equiv.swap (mapSlots Subtype.val a) (mapSlots Subtype.val b))) c) :
    hc'.comp i = (hc.comp i).conj (Equiv.swap a b) := by
  have hinj := mapSlots_injective (Subtype.val_injective (p := fun v => c v = i))
  refine Diagram.ext fun x => hinj ?_
  rw [hc'.isOver_comp, map_pair, map_pair, Equiv.symm_swap, Equiv.symm_swap, hinj.map_swap,
    hc.isOver_comp, hinj.map_swap]

include hc in
/-- Exchanging two half-edges at one vertex, as in AS, does not change the components of a graph. -/
theorem conj_swap_slots (v : V) (i j : Fin 3) :
    IsComponents (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) c := by
  refine ⟨hc.surjective, fun a b => ?_⟩
  rw [← hc.linked_iff]
  refine ⟨fun h => ?_, Linked.conj_swap_slots v i j⟩
  have h' := Linked.conj_swap_slots v i j h
  rwa [conj_swap_conj_swap] at h'

include hc in
/-- Exchanging two half-edges at the ends of an edge, as in IHX, does not change the components of a
graph. -/
theorem conj_swap_ihx {v w : V} (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {i j : Fin 3}
    (hi : i ≠ 0) (hj : j ≠ 0) :
    IsComponents (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (w, j)))) c := by
  refine ⟨hc.surjective, fun a b => ?_⟩
  rw [← hc.linked_iff]
  refine ⟨fun h => ?_, Linked.conj_swap_ihx hD hi hj⟩
  have h' := Linked.conj_swap_ihx (conj_swap_pair_zero hD hi hj) hi hj h
  rwa [conj_swap_conj_swap] at h'

end IsComponents

variable (R : Type*) [CommRing R]

/-- The class of a connected graph, as an element of the connected part. -/
def connCls [Fintype V] (D : Diagram V Empty) (h : D.Connected) : connSubmodule R Empty :=
  ⟨D.cls R, Submodule.subset_span ⟨_, _, h.relabel _, rfl⟩⟩

variable {R} {B : Type*} [CommRing B] [Algebra R B] (f : connSubmodule R Empty →ₗ[R] B)

/-- The product of the values of a linear map on the components of a graph. -/
def value [Fintype V] [Fintype ι] [DecidableEq ι] {D : Diagram V Empty} {c : V → ι}
    (hc : IsComponents D c) : B :=
  ∏ i, f (connCls R (hc.comp i) (hc.connected_comp i))

/-- The value does not depend on the names of the vertices and of the components. -/
theorem value_eq_value [Fintype V] [Fintype W] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {D : Diagram V Empty} {D' : Diagram W Empty} {c : V → ι} {c' : W → κ}
    (hc : IsComponents D c) (hc' : IsComponents D' c') (e : V ≃ W) (he : D.relabel e = D') :
    value f hc = value f hc' := by
  subst he
  have h1 : ∀ v w, c v = c w ↔ c' (e v) = c' (e w) := fun v w => by
    rw [← hc.linked_iff, ← hc'.linked_iff, linked_relabel_iff]
  let σ : ι → κ := fun i => c' (e (surjInv hc.surjective i))
  have hσ : ∀ v, σ (c v) = c' (e v) := fun v => (h1 _ _).1 (surjInv_eq hc.surjective (c v))
  have hσ' : Bijective σ := by
    refine ⟨fun i j h => ?_, fun k => ?_⟩
    · have h' := (h1 _ _).2 h
      rwa [surjInv_eq hc.surjective, surjInv_eq hc.surjective] at h'
    · obtain ⟨w, rfl⟩ := hc'.surjective k
      exact ⟨c (e.symm w), by rw [hσ, e.apply_symm_apply]⟩
  refine Fintype.prod_bijective σ hσ' _ _ fun i => congrArg f (Subtype.ext ?_)
  refine cls_eq_cls R ((isOver_relabel D e).comp (hc.isOver_comp i)) (hc'.isOver_comp (σ i))
    Subtype.val_injective (e.subtypeEquiv fun v => ?_) fun v => rfl
  rw [← hσ, hσ'.1.eq_iff]

/-- AS: an exchange of two half-edges at one vertex changes the sign of the value. -/
theorem value_swap_slots [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {D : Diagram V Empty} {c : V → ι} (hc : IsComponents D c) (v : V) {i j : Fin 3} (hij : i ≠ j) :
    value f (hc.conj_swap_slots v i j) = - value f hc := by
  have hc' := hc.conj_swap_slots v i j
  rw [eq_neg_iff_add_eq_zero]
  refine (Finset.prod_add_prod_eq (Finset.mem_univ (c v))
    (f := fun k => if k = c v then 0 else f (connCls R (hc.comp k) (hc.connected_comp k)))
    ?_ (fun k _ hk => ?_) fun k _ hk => (if_neg hk).symm).trans
    (Finset.prod_eq_zero (Finset.mem_univ (c v)) (if_pos rfl))
  · rw [if_pos rfl, ← map_add, ← map_zero f]
    refine congrArg f (Subtype.ext ?_)
    have h : hc'.comp (c v) = _ := hc.comp_conj (Sum.inl (⟨v, rfl⟩, i)) (Sum.inl (⟨v, rfl⟩, j)) hc'
    change (hc'.comp (c v)).cls R + (hc.comp (c v)).cls R = 0
    rw [h, cls_swap_slots _ _ hij, neg_add_cancel]
  · refine (congrArg f (Subtype.ext ?_)).trans (if_neg hk).symm
    exact congrArg (cls R) (hc.comp_conj_of_ne hc' (Ne.symm hk) (Ne.symm hk))

/-- IHX: the value satisfies the relation IHX. -/
theorem value_ihx [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {D : Diagram V Empty} {c : V → ι} (hc : IsComponents D c) {v w : V} (hvw : v ≠ w)
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    value f hc = value f (hc.conj_swap_ihx hD (i := 2) (j := 1) (by decide) (by decide)) +
      value f (hc.conj_swap_ihx hD (i := 2) (j := 2) (by decide) (by decide)) := by
  have h₁ := hc.conj_swap_ihx hD (i := 2) (j := 1) (by decide) (by decide)
  have h₂ := hc.conj_swap_ihx hD (i := 2) (j := 2) (by decide) (by decide)
  have hw : c w = c v := by
    rw [eq_comm, ← hc.linked_iff]
    have h := linked_vert_pair D (Sum.inl (v, 0))
    rwa [hD] at h
  refine (Finset.prod_add_prod_eq (Finset.mem_univ (c v)) ?_ (fun k _ hk => ?_)
    fun k _ hk => ?_).symm
  · rw [← map_add]
    refine congrArg f (Subtype.ext ?_)
    have e₁ : h₁.comp (c v) = _ := hc.comp_conj (Sum.inl (⟨v, rfl⟩, 2)) (Sum.inl (⟨w, hw⟩, 1)) h₁
    have e₂ : h₂.comp (c v) = _ := hc.comp_conj (Sum.inl (⟨v, rfl⟩, 2)) (Sum.inl (⟨w, hw⟩, 2)) h₂
    change (h₁.comp (c v)).cls R + (h₂.comp (c v)).cls R = (hc.comp (c v)).cls R
    rw [e₁, e₂]
    refine (cls_ihx _ (fun h => hvw (congrArg Subtype.val h)) ?_).symm
    refine mapSlots_injective Subtype.val_injective ?_
    rw [hc.isOver_comp]
    exact hD
  · refine congrArg f (Subtype.ext ?_)
    exact congrArg (cls R) (hc.comp_conj_of_ne h₁ (Ne.symm hk) fun h => hk (h.symm.trans hw))
  · refine congrArg f (Subtype.ext ?_)
    exact congrArg (cls R) (hc.comp_conj_of_ne h₂ (Ne.symm hk) fun h => hk (h.symm.trans hw))

/-- Being linked, as an equivalence relation on the vertices of a graph without legs. -/
def linkedSetoid (D : Diagram V Empty) : Setoid V where
  r v w := D.Linked (Sum.inl v) (Sum.inl w)
  iseqv := ⟨fun _ => Linked.refl D _, Linked.symm, Linked.trans⟩

/-- The classes of linked vertices are the components of a graph. -/
theorem isComponents_mk (D : Diagram V Empty) : IsComponents D (Quotient.mk (linkedSetoid D)) :=
  ⟨Quotient.mk_surjective, fun _ _ => (Quotient.eq (r := linkedSetoid D)).symm⟩

open scoped Classical in
/-- The linear map on `A(∅; R)` whose value at a graph is the product of the values of `f` at its
components. -/
def valueHom : Space R Empty →ₗ[R] B :=
  Space.lift (fun _ D => value f (isComponents_mk D))
    (fun _ D e => (value_eq_value f _ _ e rfl).symm)
    (fun _ D v i j hij => by
      rw [← value_swap_slots f (isComponents_mk D) v hij]
      exact value_eq_value f _ _ (Equiv.refl _) (relabel_refl _))
    (fun _ D v w hvw hD => by
      rw [value_ihx f (isComponents_mk D) hvw hD]
      exact congrArg₂ (· + ·) (value_eq_value f _ _ (Equiv.refl _) (relabel_refl _))
        (value_eq_value f _ _ (Equiv.refl _) (relabel_refl _)))

/-- The linear map on `A(∅; R)` takes a graph to the product of the values of `f` on its components,
whatever their names are. -/
theorem valueHom_cls [Fintype V] [Fintype ι] [DecidableEq ι] {D : Diagram V Empty} {c : V → ι}
    (hc : IsComponents D c) : valueHom f (D.cls R) = value f hc := by
  classical
  rw [cls, valueHom, Space.lift_of]
  exact (value_eq_value f _ _ _ rfl).symm

/-- The value at a connected graph. -/
theorem valueHom_connected [Fintype V] (D : Diagram V Empty) (h : D.Connected) :
    valueHom f (D.cls R) = f (connCls R D h) := by
  have hc : IsComponents D fun _ => () :=
    ⟨fun _ => h.1.elim fun a => ⟨a.elim id Empty.elim, rfl⟩, fun v w => iff_of_true (h.2 _ _) rfl⟩
  rw [valueHom_cls f hc, value, Fintype.prod_unique]
  refine congrArg f (Subtype.ext ?_)
  exact cls_eq_cls R (hc.isOver_comp _) (isOver_id D) injective_id
    (Equiv.subtypeUnivEquiv fun _ => rfl) fun _ => rfl

/-- The linear map on `A(∅; R)` takes the empty graph to `1`. -/
theorem valueHom_one : valueHom f 1 = 1 := by
  have hc : IsComponents (Diagram.nil (Fin 0) Empty) (id : Fin 0 → Fin 0) :=
    ⟨surjective_id, fun v => v.elim0⟩
  rw [Space.one_def, valueHom_cls f hc, value, Fintype.prod_empty]

/-- The components of a disjoint union are those of the two graphs. -/
theorem IsComponents.sumMap {D : Diagram V Empty} {E : Diagram W Empty} {c : V → ι} {c' : W → κ}
    (hc : IsComponents D c) (hc' : IsComponents E c') :
    IsComponents (D.closedSum E) (Sum.map c c') := by
  refine ⟨hc.surjective.sumMap hc'.surjective, fun v w => ⟨eq_of_linked fun x => ?_, fun h => ?_⟩⟩
  · rcases x with ⟨v | v, i⟩ | l
    · rw [closedSum_pair_inl]
      refine (congrArg (Sum.map c c') (vert_mapSlots Sum.inl _)).trans (congrArg Sum.inl ?_)
      exact ((hc.linked_iff _ _).1 (linked_vert_pair D (Sum.inl (v, i)))).symm
    · rw [closedSum_pair_inr]
      refine (congrArg (Sum.map c c') (vert_mapSlots Sum.inr _)).trans (congrArg Sum.inr ?_)
      exact ((hc'.linked_iff _ _).1 (linked_vert_pair E (Sum.inl (v, i)))).symm
    · exact l.elim
  · rcases v with v | v <;> rcases w with w | w
    · exact (isOver_inl D E).linked ((hc.linked_iff v w).2 (Sum.inl_injective h))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact (isOver_inr D E).linked ((hc'.linked_iff v w).2 (Sum.inr_injective h))

/-- The linear map on `A(∅; R)` takes a disjoint union of two graphs to the product of their values.
-/
theorem valueHom_cls_mul_cls [Fintype V] [Fintype W] (D : Diagram V Empty) (E : Diagram W Empty) :
    valueHom f (D.cls R * E.cls R) = valueHom f (D.cls R) * valueHom f (E.cls R) := by
  classical
  have hc := isComponents_mk D
  have hc' := isComponents_mk E
  have hs := hc.sumMap hc'
  rw [Space.cls_mul_cls, valueHom_cls f hc, valueHom_cls f hc', valueHom_cls f hs, value,
    Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_)
  · refine congrArg f (Subtype.ext (Eq.symm ?_))
    refine cls_eq_cls R ((isOver_inl D E).comp (hc.isOver_comp i)) (hs.isOver_comp (Sum.inl i))
      Subtype.val_injective (Equiv.ofBijective (fun a => ⟨Sum.inl a.1, congrArg Sum.inl a.2⟩)
        ⟨fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩) fun a => rfl
    rintro ⟨v | w, h⟩
    · exact ⟨⟨v, Sum.inl_injective h⟩, rfl⟩
    · exact absurd h Sum.inr_ne_inl
  · refine congrArg f (Subtype.ext (Eq.symm ?_))
    refine cls_eq_cls R ((isOver_inr D E).comp (hc'.isOver_comp i)) (hs.isOver_comp (Sum.inr i))
      Subtype.val_injective (Equiv.ofBijective (fun a => ⟨Sum.inr a.1, congrArg Sum.inr a.2⟩)
        ⟨fun a b h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)), ?_⟩) fun a => rfl
    rintro ⟨v | w, h⟩
    · exact absurd h Sum.inl_ne_inr
    · exact ⟨⟨w, Sum.inr_injective h⟩, rfl⟩

/-- The algebra homomorphism on `A(∅; R)` that extends a linear map on the connected part. -/
def valueAlgHom : Space R Empty →ₐ[R] B :=
  AlgHom.ofLinearMap (valueHom f) (valueHom_one f) fun x y => by
    induction x using Space.induction_on with
    | h0 => simp
    | hadd x x' hx hx' => simp only [add_mul, map_add, hx, hx']
    | hsmul r x hx => simp only [smul_mul_assoc, map_smul, hx]
    | hof n D =>
      induction y using Space.induction_on with
      | h0 => simp
      | hadd y y' hy hy' => simp only [mul_add, map_add, hy, hy']
      | hsmul r y hy => simp only [mul_smul_comm, map_smul, hy]
      | hof m E =>
        rw [← cls_fin, ← cls_fin (R := R) m E]
        exact valueHom_cls_mul_cls f D E

/-- On the connected part the algebra homomorphism is the linear map `f` that it extends. -/
theorem valueAlgHom_coe (x : connSubmodule R Empty) : valueAlgHom f (x : Space R Empty) = f x := by
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, D, hD, rfl⟩ := hx
    refine (congrArg (valueHom f) (cls_fin n D).symm).trans ((valueHom_connected f D hD).trans ?_)
    exact congrArg f (Subtype.ext (cls_fin n D))
  | zero => exact (map_zero _).trans (map_zero f).symm
  | add x y hx hy ihx ihy =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ihx ihy).trans (map_add f ⟨x, hx⟩ ⟨y, hy⟩).symm)
  | smul r x hx ih =>
    exact (map_smul (valueAlgHom f) r x).trans
      ((congrArg (r • ·) ih).trans (map_smul f r ⟨x, hx⟩).symm)

variable (R)

/-- A graph is the disjoint union of the two parts on a union of components and on the rest. -/
theorem cls_part_mul_cls_part [Fintype V] (D : Diagram V Empty) (P : V → Prop) [DecidablePred P]
    (hP : ∀ v w, D.Linked (Sum.inl v) (Sum.inl w) → P v → P w)
    (hP' : ∀ v w, D.Linked (Sum.inl v) (Sum.inl w) → ¬ P v → ¬ P w) :
    (part D P hP).cls R * (part D (fun v => ¬ P v) hP').cls R = D.cls R := by
  rw [Space.cls_mul_cls]
  exact cls_eq_cls R ((isOver_part D P hP).sumElim (isOver_part D _ hP')) (isOver_id D)
    injective_id (Equiv.sumCompl P) fun v => by rcases v with v | v <;> rfl

/-- Every trivalent graph is a product of connected graphs. -/
theorem of_mem {S : Subalgebra R (Space R Empty)} (hS : ∀ x ∈ connSubmodule R Empty, x ∈ S)
    (n : ℕ) (D : Diagram (Fin n) Empty) : Space.of R n D ∈ S := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · have h : D = Diagram.nil (Fin 0) Empty := Diagram.ext fun x => by
        rcases x with ⟨v, i⟩ | l
        · exact v.elim0
        · exact l.elim
      rw [h, ← cls_fin, ← Space.one_def]
      exact S.one_mem
    · have hP : ∀ v w, D.Linked (Sum.inl v) (Sum.inl w) → D.Linked (Sum.inl 0) (Sum.inl v) →
        D.Linked (Sum.inl 0) (Sum.inl w) := fun v w h h0 => h0.trans h
      rw [← cls_fin, ← cls_part_mul_cls_part R D (fun v => D.Linked (Sum.inl 0) (Sum.inl v)) hP
        fun v w h h0 h1 => h0 (h1.trans h.symm)]
      refine S.mul_mem (hS _ ?_) (ih _ ?_ _)
      · exact (connCls R _ (connected_part D _ hP ⟨0, Linked.refl _ _⟩
          fun v w hv hw => hv.symm.trans hw)).2
      · have h := Fintype.card_subtype_lt (p := fun v => ¬ D.Linked (Sum.inl 0) (Sum.inl v))
          (x := 0) (not_not.2 (Linked.refl _ _))
        rwa [Fintype.card_fin] at h

/-- The algebra `A(∅; R)` of trivalent graphs modulo AS and IHX, with the disjoint union as
product, is the symmetric algebra of its connected part `A(∅; R)conn`. -/
theorem isSymmetricAlgebra_connSubmodule :
    IsSymmetricAlgebra (connSubmodule R Empty).subtype := by
  have h : (valueAlgHom (SymmetricAlgebra.ι R (connSubmodule R Empty))).comp
      (SymmetricAlgebra.lift (connSubmodule R Empty).subtype) = AlgHom.id R _ := by
    ext x
    simp [valueAlgHom_coe]
  refine ⟨LeftInverse.injective (DFunLike.congr_fun h), fun x => ?_⟩
  suffices H : x ∈ (SymmetricAlgebra.lift (connSubmodule R Empty).subtype).range from H
  have hS : ∀ x ∈ connSubmodule R Empty,
      x ∈ (SymmetricAlgebra.lift (connSubmodule R Empty).subtype).range := fun x hx =>
    ⟨SymmetricAlgebra.ι R _ ⟨x, hx⟩, SymmetricAlgebra.lift_ι_apply _ _⟩
  induction x using Space.induction_on with
  | h0 => exact zero_mem _
  | hof n D => exact of_mem R hS n D
  | hadd x y hx hy => exact add_mem hx hy
  | hsmul r x hx => exact Subalgebra.smul_mem _ hx r

end Checks.ConnectedPart
