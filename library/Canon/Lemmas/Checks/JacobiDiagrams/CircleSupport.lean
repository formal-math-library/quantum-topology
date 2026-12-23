/-
Diagrams whose support is the circle: graphs with an isotopy class of injections.
-/
import Canon.Lemmas.Checks.JacobiDiagrams.CyclicList
import Canon.Lemmas.Jacobi.NamingOrbits
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Dart

/-!
# Diagrams with support the circle

For Poirier (section 1.1) a diagram with support the circle is a finite graph, whose edges are
pairs of vertices, with univalent and trivalent vertices, together with an isotopy class of
injections of the univalent vertices into the circle; every component of the graph has a univalent
vertex.  An orientation is a cyclic order of the edges at every trivalent vertex.  The class `[Γ]`
of such a diagram in `A(S¹)` is the value of `Jacobi.Diagram.closedClass` at any graph with numbered
vertices and half-edges that presents the diagram, the univalent vertices being numbered
counterclockwise.

## Main definitions

* `Checks.CircleSupport.Supported`: oriented diagrams with support the circle.
* `Checks.CircleSupport.Supported.Iso`: their isomorphisms.
* `Checks.CircleSupport.Naming`: the graphs with names that present a diagram.

## Main results

* `Checks.CircleSupport.exists_naming`: every diagram is presented by a graph with names.
* `Checks.CircleSupport.existsUnique_class`: all of them, for all isomorphic diagrams, have one
  class.
-/

open Set Function

noncomputable section

namespace Checks.CircleSupport

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Jacobi.Invariance Jacobi.NamingOrbits

/-! ### Points of the circle in counterclockwise order -/

/-- The length of the arc that runs counterclockwise from `x` to `y`. -/
def arc (x y : UnitAddCircle) : ℝ :=
  AddCircle.equivIco (1 : ℝ) 0 (y - x)

/-- The length of an arc is not negative. -/
theorem arc_nonneg (x y : UnitAddCircle) : 0 ≤ arc x y :=
  (AddCircle.equivIco (1 : ℝ) 0 (y - x)).2.1

/-- The length of an arc is less than that of the circle. -/
theorem arc_lt_one (x y : UnitAddCircle) : arc x y < 1 :=
  (AddCircle.equivIco (1 : ℝ) 0 (y - x)).2.2.trans_eq (zero_add 1)

/-- As a point of the circle, the length of the arc from `x` to `y` is the difference `y - x`. -/
theorem coe_arc (x y : UnitAddCircle) : (arc x y : UnitAddCircle) = y - x :=
  AddCircle.coe_equivIco

/-- Arcs from one point with the same length have the same end. -/
theorem arc_injective (x : UnitAddCircle) : Injective (arc x) := fun y z h => by
  have := (coe_arc x y).symm.trans ((congrArg _ h).trans (coe_arc x z))
  exact sub_left_injective this

/-- The length of an arc is the number from `0` to `1` over the difference of its ends. -/
theorem arc_eq {x y : UnitAddCircle} {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    (h : (r : UnitAddCircle) = y - x) : arc x y = r := by
  rw [arc, ← h, AddCircle.equivIco_coe_eq ⟨h0, h1.trans_eq (zero_add 1).symm⟩]

/-- The arc from a point to itself has length zero. -/
theorem arc_self (x : UnitAddCircle) : arc x x = 0 :=
  arc_eq le_rfl one_pos (by simp)

/-- If `y` comes before `z` on the way from `x`, then `z` comes before `x` on the way from `y`. -/
theorem arc_lt_cyclic {x y z : UnitAddCircle} (hxy : x ≠ y) (h : arc x y < arc x z) :
    arc y z < arc y x := by
  have h0 : 0 < arc x y := (arc_nonneg x y).lt_of_ne fun e =>
    hxy (arc_injective x ((arc_self x).trans e))
  have h1 := arc_lt_one x z
  rw [arc_eq (x := y) (y := z) (r := arc x z - arc x y) (by linarith) (by linarith) (by
      rw [AddCircle.coe_sub, coe_arc, coe_arc]; abel),
    arc_eq (x := y) (y := x) (r := 1 - arc x y) (by linarith [arc_lt_one x y]) (by linarith) (by
      rw [AddCircle.coe_sub, coe_arc, AddCircle.coe_period]; abel)]
  linarith

/-- The order of three points on the circle does not change when they move without meeting. -/
theorem arc_lt_iff_of_joinedIn {U : Type*} {i i' : U → UnitAddCircle}
    (h : JoinedIn {i | Injective i} i i') {u v w : U} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    arc (i u) (i v) < arc (i u) (i w) ↔ arc (i' u) (i' v) < arc (i' u) (i' w) := by
  have key : ∀ {i i' : U → UnitAddCircle}, JoinedIn {i | Injective i} i i' →
      arc (i u) (i v) < arc (i u) (i w) → arc (i' u) (i' v) < arc (i' u) (i' w) := by
    intro i i' h hlt
    have hγ : ∀ t, Injective (h.somePath t) := h.somePath_mem
    have hc : ∀ {x}, u ≠ x → Continuous fun t => arc (h.somePath t u) (h.somePath t x) := by
      intro x hx
      refine continuous_iff_continuousAt.2 fun t => ?_
      have hsub : Continuous fun t => h.somePath t x - h.somePath t u :=
        ((continuous_apply x).comp h.somePath.continuous).sub
          ((continuous_apply u).comp h.somePath.continuous)
      have h0 : h.somePath t x - h.somePath t u ≠ ((0 : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_zero]
        exact sub_ne_zero.2 fun e => hx (hγ t e).symm
      exact continuous_subtype_val.continuousAt.comp (ContinuousAt.comp
        (f := fun t => h.somePath t x - h.somePath t u)
        (AddCircle.continuousAt_equivIco (1 : ℝ) 0 h0) hsub.continuousAt)
    by_contra! hle
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge ((hc huw).sub (hc huv)) (c := 0)
      ⟨1, by simpa using hle⟩ ⟨0, by simpa using hlt.le⟩
    exact hvw (hγ t (arc_injective _ (sub_eq_zero.1 ht))).symm
  exact ⟨key h, key h.symm⟩

variable {s : ℕ}

/-- The points of the list follow each other counterclockwise, once round the circle. -/
def IsCounterclockwise (q : Fin s → UnitAddCircle) : Prop :=
  ∀ a b c, a < b → b < c → arc (q a) (q b) < arc (q a) (q c)

/-- A rotated list of points in counterclockwise order is in counterclockwise order. -/
theorem IsCounterclockwise.comp_finCycle {q : Fin s → UnitAddCircle} (h : IsCounterclockwise q)
    (hq : Injective q) (k : Fin s) : IsCounterclockwise (q ∘ finCycle k) := by
  intro a b c hab hbc
  have hs : (finCycle k a < finCycle k b ∧ finCycle k b < finCycle k c) ∨
      (finCycle k b < finCycle k c ∧ finCycle k c < finCycle k a) ∨
      (finCycle k c < finCycle k a ∧ finCycle k a < finCycle k b) := by
    have := a.2
    have := b.2
    have := c.2
    have := k.2
    simp only [finCycle_apply, Fin.lt_def, Fin.val_add_eq_ite] at hab hbc ⊢
    split_ifs <;> omega
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h _ _ _ h1 h2
  · exact arc_lt_cyclic (hq.ne h2.ne) (arc_lt_cyclic (hq.ne h1.ne) (h _ _ _ h1 h2))
  · exact arc_lt_cyclic (hq.ne h1.ne) (h _ _ _ h1 h2)

/-- Two lists of the same points in counterclockwise order are rotations of each other. -/
theorem IsCounterclockwise.isRotated {q : Fin s → UnitAddCircle} (h : IsCounterclockwise q)
    (hq : Injective q) {π : Equiv.Perm (Fin s)} (hπ : IsCounterclockwise (q ∘ π)) :
    ((List.finRange s).map π).IsRotated (List.finRange s) := by
  rcases s with _ | s
  · exact .refl _
  have mono : ∀ {p : Fin (s + 1) → UnitAddCircle}, Injective p → IsCounterclockwise p →
      StrictMono fun j => arc (p 0) (p j) := by
    intro p hp h a b hab
    rcases eq_or_ne a 0 with rfl | ha
    · exact (arc_self (p 0)).trans_lt ((arc_nonneg _ _).lt_of_ne fun e =>
        hab.ne (hp (arc_injective _ ((arc_self _).trans e))))
    · exact h _ _ _ (Fin.pos_iff_ne_zero.2 ha) hab
  have h1 := mono (hq.comp π.injective) hπ
  have h2 := mono (hq.comp (finCycle (π 0)).injective) (h.comp_finCycle hq (π 0))
  have h0 : finCycle (π 0) 0 = π 0 := by simp
  simp only [comp_apply, h0] at h1 h2
  have he := (h1.range_inj h2).1 (by
    rw [show (fun j => arc (q (π 0)) (q (π j))) = (fun m => arc (q (π 0)) (q m)) ∘ π from rfl,
      show (fun j => arc (q (π 0)) (q (finCycle (π 0) j))) =
        (fun m => arc (q (π 0)) (q m)) ∘ finCycle (π 0) from rfl,
      π.surjective.range_comp, (finCycle (π 0)).surjective.range_comp])
  have : π = finCycle (π 0) := Equiv.ext fun j => hq (arc_injective _ (congrFun he j))
  rw [this]
  exact isRotated_map_finCycle _

/-! ### Diagrams and their namings -/

/-- An oriented diagram with support the circle: a finite graph with the trivalent vertices `T` and
the univalent vertices `U`, whose edges are pairs of vertices, each of whose components contains a
univalent vertex, with a cyclic order of the edges at every trivalent vertex, and an injection of
the univalent vertices into the circle, of which only the isotopy class matters.  The univalent
vertices have the orientation of the circle. -/
structure Supported (T U : Type) where
  /-- The graph. -/
  graph : SimpleGraph (T ⊕ U)
  [finite_trivalent : Finite T]
  [finite_univalent : Finite U]
  /-- The vertices in `T` belong to three edges. -/
  ncard_inl : ∀ a, (graph.neighborSet (Sum.inl a)).ncard = 3
  /-- The vertices in `U` belong to one edge. -/
  ncard_inr : ∀ u, (graph.neighborSet (Sum.inr u)).ncard = 1
  /-- Every component meets the circle. -/
  component : ∀ v, ∃ u, graph.Reachable v (Sum.inr u)
  /-- The other end of the next edge, in the cyclic order at a trivalent vertex. -/
  next : T → Equiv.Perm (T ⊕ U)
  isCycleOn_next : ∀ a, (next a).IsCycleOn (graph.neighborSet (Sum.inl a))
  /-- The points of the circle at which the univalent vertices lie. -/
  place : U → UnitAddCircle
  place_injective : Injective place

variable {T U T' U' : Type} {t t' s' : ℕ}

/-- An isomorphism of oriented diagrams: a bijection of the vertices that transports the edges, the
cyclic orders and the isotopy class of the injection. -/
structure Supported.Iso (Γ : Supported T U) (Γ' : Supported T' U') where
  /-- The bijection of the trivalent vertices. -/
  onT : T ≃ T'
  /-- The bijection of the univalent vertices. -/
  onU : U ≃ U'
  adj_iff : ∀ v w, Γ'.graph.Adj (Sum.map onT onU v) (Sum.map onT onU w) ↔ Γ.graph.Adj v w
  next_eq : ∀ a w, Γ.graph.Adj (Sum.inl a) w →
    Γ'.next (onT a) (Sum.map onT onU w) = Sum.map onT onU (Γ.next a w)
  joinedIn : JoinedIn {i | Injective i} Γ.place (Γ'.place ∘ onU)

/-- The graph `D` with named vertices and numbered half-edges presents the diagram `Γ`: its
half-edges are the edges of `Γ` with a direction, those at a trivalent vertex numbered along the
cyclic order, and its legs are numbered counterclockwise along the circle. -/
structure Naming (Γ : Supported T U) (D : Diagram (Fin t) (Fin s)) where
  /-- The names of the trivalent vertices. -/
  vertex : Fin t ≃ T
  /-- The names of the univalent vertices. -/
  leg : Fin s ≃ U
  /-- The edge of a half-edge, directed away from the vertex of the half-edge. -/
  dart : HalfEdge (Fin t) (Fin s) ≃ Γ.graph.Dart
  fst_dart : ∀ h, (dart h).fst = Sum.map vertex leg (vertexOf h)
  dart_pair : ∀ h, dart (D.pair h) = (dart h).symm
  next_dart : ∀ a j, Γ.next (vertex a) (dart (Sum.inl (a, j))).snd = (dart (Sum.inl (a, j + 1))).snd
  isCounterclockwise : IsCounterclockwise (Γ.place ∘ leg)

namespace Naming

variable {Γ : Supported T U} {Γ' : Supported T' U'} {D : Diagram (Fin t) (Fin s)}
  {D' : Diagram (Fin t') (Fin s')}

/-- A presentation of a diagram presents the isomorphic diagrams. -/
def ofIso (N : Naming Γ' D) (e : Γ.Iso Γ') : Naming Γ D where
  vertex := N.vertex.trans e.onT.symm
  leg := N.leg.trans e.onU.symm
  dart := N.dart.trans
    { toFun d := ⟨(Sum.map e.onT.symm e.onU.symm d.fst, Sum.map e.onT.symm e.onU.symm d.snd),
        (e.adj_iff _ _).1 (by simp [Sum.map_map])⟩
      invFun d := ⟨(Sum.map e.onT e.onU d.fst, Sum.map e.onT e.onU d.snd), (e.adj_iff _ _).2 d.adj⟩
      left_inv d := by ext <;> simp [Sum.map_map]
      right_inv d := by ext <;> simp [Sum.map_map] }
  fst_dart h := by simp [N.fst_dart, Sum.map_map]
  dart_pair h := by ext <;> simp [N.dart_pair]
  next_dart a j := by
    have hadj : Γ.graph.Adj (Sum.inl (e.onT.symm (N.vertex a)))
        (Sum.map e.onT.symm e.onU.symm (N.dart (Sum.inl (a, j))).snd) := by
      refine (e.adj_iff _ _).1 ?_
      have h := (N.dart (Sum.inl (a, j))).adj
      rw [N.fst_dart] at h
      simpa [Sum.map_map, vertexOf] using h
    have h := e.next_eq _ _ hadj
    simp only [Sum.map_map, Equiv.self_comp_symm, Sum.map_id_id, id_eq, Equiv.apply_symm_apply,
      N.next_dart] at h
    have h' := congrArg (Sum.map e.onT.symm e.onU.symm) h
    simp only [Sum.map_map, Equiv.symm_comp_self, Sum.map_id_id, id_eq] at h'
    exact h'.symm
  isCounterclockwise a b c hab hbc := by
    have hne : ∀ {a b}, a < b → (N.leg.trans e.onU.symm) a ≠ (N.leg.trans e.onU.symm) b :=
      fun h => (N.leg.trans e.onU.symm).injective.ne h.ne
    refine (arc_lt_iff_of_joinedIn e.joinedIn (hne hab) (hne (hab.trans hbc)) (hne hbc)).2 ?_
    simpa using N.isCounterclockwise a b c hab hbc

/-- **The class of a diagram does not depend on the names.** -/
theorem closedClass_eq (k : Type*) [Field k] [CharZero k] (N : Naming Γ D) (N' : Naming Γ D') :
    D.closedClass k = D'.closedClass k := by
  obtain rfl : t = t' := by
    simpa using Fintype.card_congr (N.vertex.trans N'.vertex.symm)
  obtain rfl : s = s' := by
    simpa using Fintype.card_congr (N.leg.trans N'.leg.symm)
  set f := N.vertex.trans N'.vertex.symm with hf
  set g := N.leg.trans N'.leg.symm with hg
  set e := N.dart.trans N'.dart.symm with he
  have hdart : ∀ h, N'.dart (e h) = N.dart h := fun h => N'.dart.apply_symm_apply _
  have hv : ∀ h, vertexOf (e h) = vertexOf (halfEdgeEquiv f g h) := fun h => by
    refine Sum.map_injective.2 ⟨N'.vertex.injective, N'.leg.injective⟩ ?_
    rw [← N'.fst_dart, hdart, N.fst_dart, vertexOf_halfEdgeEquiv, Sum.map_map]
    congr 1 <;> ext <;> simp [hf, hg]
  set p := (halfEdgeEquiv f g).symm.trans e with hpdef
  have hpe : ∀ h, p (halfEdgeEquiv f g h) = e h := fun h => by
    rw [hpdef, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hp : ∀ h, vertexOf (p h) = vertexOf h := fun h => by
    obtain ⟨h, rfl⟩ := (halfEdgeEquiv f g).surjective h
    rw [hpe, hv]
  have hD' : D' = (D.map (halfEdgeEquiv f g)).map p := by
    rw [map_map, show (halfEdgeEquiv f g).trans p = e from Equiv.ext hpe]
    ext x
    simp [he, ← N'.dart_pair, N.dart_pair]
  -- at each trivalent vertex the numbers of the half-edges are rotated
  have hslot : ∀ a j, ∃ j', p (Sum.inl (a, j)) = Sum.inl (a, j') := fun a j => by
    have h := hp (Sum.inl (a, j))
    rcases hx : p (Sum.inl (a, j)) with ⟨b, j'⟩ | l <;> rw [hx] at h <;> simp [vertexOf] at h
    exact ⟨j', by rw [h]⟩
  choose ρ hρ using hslot
  have hnext : ∀ a j, ρ a (j + 1) = ρ a j + 1 := fun a j => by
    have hd : ∀ j, N'.dart (Sum.inl (a, ρ a j)) = N.dart (Sum.inl (f.symm a, j)) := fun j => by
      rw [← hρ, ← hdart, ← hpe]
      simp
    have h : N'.dart (Sum.inl (a, ρ a (j + 1))) = N'.dart (Sum.inl (a, ρ a j + 1)) := by
      refine SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
      · rw [N'.fst_dart, N'.fst_dart]
        rfl
      · rw [← N'.next_dart, hd, hd, ← N.next_dart]
        simp [hf]
    simpa using N'.dart.injective h
  have hsign : Equiv.Perm.sign p = 1 := by
    have h3 : p * p * p = 1 := Equiv.ext fun x => by
      rcases x with ⟨a, j⟩ | l
      · simp only [Equiv.Perm.mul_apply, hρ, Equiv.Perm.one_apply]
        exact congrArg (fun j => Sum.inl (a, j)) ((by decide : ∀ r : Fin 3 → Fin 3,
          (∀ j, r (j + 1) = r j + 1) → ∀ j, r (r (r j)) = j) (ρ a) (hnext a) j)
      · have h := hp (Sum.inr l)
        have hl : p (Sum.inr l) = Sum.inr l := by
          rcases hx : p (Sum.inr l) with ⟨b, j'⟩ | l' <;> rw [hx] at h <;> simp [vertexOf] at h
          rw [h]
        simp [hl]
    have := congrArg Equiv.Perm.sign h3
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · exact h
    · simp [h] at this
  -- the legs are rotated along the circle
  have hrot : ((List.finRange s).map g).IsRotated (List.finRange s) := by
    refine N'.isCounterclockwise.isRotated (Γ.place_injective.comp N'.leg.injective) ?_
    have h := N.isCounterclockwise
    convert h using 1
    ext l
    simp [hg]
  rw [hD', closedClass_map_of_vertexOf k p hp, closedClass_rename k hrot, hsign]
  simp

/-- A graph that presents a diagram has a leg in every component. -/
theorem isLegLinked (N : Naming Γ D) : D.IsLegLinked := fun v => by
  have hadj : ∀ a b, Γ.graph.Adj a b → D.Adj (Sum.map N.vertex.symm N.leg.symm a)
      (Sum.map N.vertex.symm N.leg.symm b) := fun a b h => by
    have key : ∀ x, vertexOf x = Sum.map N.vertex.symm N.leg.symm (N.dart x).fst := fun x => by
      simp [N.fst_dart, Sum.map_map]
    refine ⟨N.dart.symm ⟨(a, b), h⟩, ?_, ?_⟩
    · rw [key, Equiv.apply_symm_apply]
    · rw [key, N.dart_pair, Equiv.apply_symm_apply]
      rfl
  obtain ⟨u, hu⟩ := Γ.component (Sum.inl (N.vertex v))
  rw [SimpleGraph.reachable_iff_reflTransGen] at hu
  have h : D.Linked _ _ := hu.lift _ hadj
  exact ⟨N.leg.symm u, by simpa using h⟩

end Naming

/-- The points of the circle can be numbered counterclockwise. -/
theorem exists_isCounterclockwise {U : Type} [Finite U] {i : U → UnitAddCircle} (hi : Injective i) :
    ∃ e : Fin (Nat.card U) ≃ U, IsCounterclockwise (i ∘ e) := by
  have := Fintype.ofFinite U
  let : LinearOrder U := LinearOrder.lift' (fun u => arc 0 (i u)) ((arc_injective 0).comp hi)
  let e := Fintype.orderIsoFinOfCardEq U Nat.card_eq_fintype_card.symm
  refine ⟨e.toEquiv, fun a b c hab hbc => ?_⟩
  have hlt : ∀ {a b}, a < b → arc 0 (i (e a)) < arc 0 (i (e b)) := fun h => e.strictMono h
  have harc : ∀ {a b}, a < b →
      arc (i (e a)) (i (e b)) = arc 0 (i (e b)) - arc 0 (i (e a)) := fun {a b} h =>
    arc_eq (by linarith [hlt h]) (by linarith [arc_nonneg 0 (i (e a)), arc_lt_one 0 (i (e b))])
      (by rw [AddCircle.coe_sub, coe_arc, coe_arc]; abel)
  have h := hlt hbc
  simp only [comp_apply, RelIso.coe_fn_toEquiv, harc hab, harc (hab.trans hbc)]
  linarith

/-- **Every diagram with support the circle is presented by a graph with names.** -/
theorem exists_naming (Γ : Supported T U) :
    ∃ D : Diagram (Fin (Nat.card T)) (Fin (Nat.card U)), Nonempty (Naming Γ D) := by
  have := Γ.finite_trivalent
  have := Γ.finite_univalent
  obtain ⟨leg, hleg⟩ := exists_isCounterclockwise Γ.place_injective
  let vertex := (Finite.equivFin T).symm
  have h0 : ∀ a, ∃ w, w ∈ Γ.graph.neighborSet (Sum.inl a) := fun a =>
    Set.nonempty_of_ncard_ne_zero (by rw [Γ.ncard_inl]; decide)
  choose w hw using h0
  have h1 : ∀ u, ∃ w, Γ.graph.neighborSet (Sum.inr u) = {w} := fun u =>
    Set.ncard_eq_one.1 (Γ.ncard_inr u)
  choose m hm using h1
  have hpow : ∀ a (j : ℕ), Γ.graph.Adj (Sum.inl a) ((Γ.next a ^ j) (w a)) := fun a j =>
    ((Γ.isCycleOn_next a).1.perm_pow j).mapsTo (hw a)
  let F : HalfEdge (Fin (Nat.card T)) (Fin (Nat.card U)) → Γ.graph.Dart := fun h =>
    match h with
    | Sum.inl (a, j) => ⟨(Sum.inl (vertex a), (Γ.next (vertex a) ^ (j : ℕ)) (w (vertex a))),
        hpow _ _⟩
    | Sum.inr l => ⟨(Sum.inr (leg l), m (leg l)), (hm (leg l)).ge rfl⟩
  have hF : Bijective F := by
    constructor
    · rintro (⟨a, j⟩ | l) (⟨b, j'⟩ | l') h
      · have h' := congrArg SimpleGraph.Dart.toProd h
        obtain rfl : a = b := by simpa [F] using congrArg Prod.fst h'
        have e := (CyclicList.existsUnique_pow_eq (Γ.isCycleOn_next (vertex a)) (Γ.ncard_inl _)
          (hw _) (hpow (vertex a) j)).unique rfl (congrArg Prod.snd h').symm
        rw [e]
      · exact absurd (congrArg (fun d => d.toProd.1) h) Sum.inl_ne_inr
      · exact absurd (congrArg (fun d => d.toProd.1) h) Sum.inr_ne_inl
      · have h' := congrArg (fun d => d.toProd.1) h
        rw [leg.injective (Sum.inr_injective h')]
    · rintro ⟨⟨a | u, b⟩, hab⟩
      · obtain ⟨a, rfl⟩ := vertex.surjective a
        obtain ⟨j, hj, -⟩ := CyclicList.existsUnique_pow_eq (Γ.isCycleOn_next (vertex a))
          (Γ.ncard_inl _) (hw _) hab
        exact ⟨Sum.inl (a, j), SimpleGraph.Dart.ext _ _ (Prod.ext rfl hj)⟩
      · obtain ⟨l, rfl⟩ := leg.surjective u
        exact ⟨Sum.inr l, SimpleGraph.Dart.ext _ _ (Prod.ext rfl ((hm (leg l)).le hab).symm)⟩
  let dart := Equiv.ofBijective F hF
  let flip : Equiv.Perm Γ.graph.Dart := SimpleGraph.Dart.symm_involutive.toPerm
  refine ⟨{ pair := (dart.trans flip).trans dart.symm, pair_pair := ?_, pair_ne := ?_ },
    ⟨{ vertex := vertex, leg := leg, dart := dart, fst_dart := ?_, dart_pair := ?_,
        next_dart := ?_, isCounterclockwise := hleg }⟩⟩
  · intro x
    simp [flip]
  · intro x h
    exact (dart x).symm_ne (by simpa [flip, Equiv.symm_apply_eq] using h)
  · rintro (⟨a, j⟩ | l) <;> rfl
  · intro x
    simp [flip]
  · intro a j
    change Γ.next (vertex a) ((Γ.next (vertex a) ^ (j : ℕ)) (w (vertex a))) =
      (Γ.next (vertex a) ^ ((j + 1 : Fin 3) : ℕ)) (w (vertex a))
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    fin_cases j
    · rfl
    · rfl
    · exact CyclicList.pow_three_apply (Γ.isCycleOn_next _) (Γ.ncard_inl _) (hw _)

/-- **The class of a diagram with support the circle**: all graphs with names that present diagrams
isomorphic to `Γ` have one and the same `Jacobi.Diagram.closedClass`, which is the class of a
diagram and not the value `0` of the graphs with a component that does not meet the circle. -/
theorem existsUnique_class (k : Type*) [Field k] [CharZero k] (Γ : Supported T U) :
    ∃! c : ClosedSpace k, ∀ (T' U' : Type) (Γ' : Supported T' U') (t s : ℕ)
      (D : Diagram (Fin t) (Fin s)), Nonempty (Γ.Iso Γ') → Nonempty (Naming Γ' D) →
        ∃ h : D.IsLegLinked,
          TangleSpace.of k _ (D.toTangleDiagram h) = c ∧ D.closedClass k = c := by
  obtain ⟨D, ⟨N⟩⟩ := exists_naming Γ
  refine ⟨D.closedClass k, fun T' U' Γ' t s D' ⟨e⟩ ⟨N'⟩ => ?_, fun c hc => ?_⟩
  · have h := (N'.ofIso e).closedClass_eq k N
    exact ⟨N'.isLegLinked, by rw [← h, closedClass, dif_pos N'.isLegLinked], h⟩
  · have e : Γ.Iso Γ :=
      { onT := Equiv.refl _
        onU := Equiv.refl _
        adj_iff := by simp
        next_eq := by simp
        joinedIn := JoinedIn.refl Γ.place_injective }
    obtain ⟨-, -, h⟩ := hc T U Γ _ _ D ⟨e⟩ ⟨N⟩
    exact h.symm

end Checks.CircleSupport
