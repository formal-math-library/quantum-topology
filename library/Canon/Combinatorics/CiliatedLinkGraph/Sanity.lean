/-
Tests of ciliated graphs of oriented links.
-/
import Canon.Combinatorics.CiliatedLinkGraph
import Canon.Combinatorics.CiliatedGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Order.Fin.Basic
import Mathlib.Order.WithBot
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of ciliated graphs of oriented links

* Links counted one after the other from the cilium are met clockwise, and the order at a vertex
  is recovered from the cyclic order and the link that comes first.
* The cilium as a point: it can be put on the circle of the links at a vertex so that a link `i`
  comes no later than a link `j` exactly when the cilium, `i` and `j` are met clockwise in this
  order.
* Moving the cilium: it can stand before any link, and at a vertex with finitely many links it
  has as many places as there are links (`card_orders`).
* The links come in pairs, and the cyclic orders are no further datum: forgetting them is a
  bijection onto the finite graphs with a linear order on the half-edges at each vertex.
* The example of the source, the graph with one vertex and two loops `a`, `b` on the torus, whose
  links are met clockwise in the order `a`, `b`, `a⁻¹`, `b⁻¹`: it has exactly four ciliations, one
  for each link that can come first, and an order that does not follow the circle is none.
* The graph of a triangulation: the tetrahedron, with three links at each of its four vertices
  and four triangular plaquettes.
-/

namespace CiliatedLinkGraphSanity

open Combinatorics

section General

variable {S L : Type*}

/-- Three links counted one after the other from the cilium are met clockwise in this order,
and not in the opposite order. -/
theorem sbtw_of_lt_of_lt (Γ : CiliatedLinkGraph S L) (x : S)
    (i j k : {i : L // Γ.target i = x}) (hij : (Γ.order x).lt i j)
    (hjk : (Γ.order x).lt j k) : (Γ.cyclic x).sbtw i j k ∧ ¬(Γ.cyclic x).btw k j i := by
  let _ := Γ.order x
  have hij' : i < j := hij
  have hjk' : j < k := hjk
  have h1 : (Γ.cyclic x).btw i j k := (Γ.btw_iff x i j k).mpr (Or.inl ⟨hij'.le, hjk'.le⟩)
  have h2 : ¬(Γ.cyclic x).btw k j i := by
    rw [Γ.btw_iff x k j i]
    rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd (h : k ≤ j) (not_le.mpr hjk')
    · exact absurd (h : j ≤ i) (not_le.mpr hij')
    · exact absurd (h : k ≤ j) (not_le.mpr hjk')
  exact ⟨(@sbtw_iff_btw_not_btw _ (Γ.cyclic x).toCircularPreorder i j k).mpr ⟨h1, h2⟩, h2⟩

/-- A linear order that refines a cyclic order is recovered from the cyclic order and its least
element. -/
theorem le_iff_btw_of_forall_le {α : Type*} (C : CircularOrder α) (o : LinearOrder α)
    (h : ∀ i j k, C.btw i j k ↔ o.le i j ∧ o.le j k ∨ o.le j k ∧ o.le k i ∨ o.le k i ∧ o.le i j)
    (c i j : α) (hc : ∀ k, o.le c k) : o.le i j ↔ C.btw c i j ∧ (j = c → i = c) := by
  rw [h c i j]
  constructor
  · intro hij
    refine ⟨Or.inl ⟨hc i, hij⟩, fun hj => ?_⟩
    subst hj
    exact le_antisymm hij (hc i)
  · rintro ⟨⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩, hjc⟩
    · exact h
    · exact h
    · have hj : j = c := le_antisymm h (hc j)
      rw [hjc hj, hj]

/-- The order at a vertex is recovered from the cyclic order and the link `c` that comes first:
a link `i` comes no later than a link `j` exactly when, going clockwise from `c`, one reaches
`i` before `j`, the link `c` itself being reached before every other link. -/
theorem le_iff_btw_of_least (Γ : CiliatedLinkGraph S L) (x : S)
    (c i j : {i : L // Γ.target i = x}) (hc : ∀ k, (Γ.order x).le c k) :
    (Γ.order x).le i j ↔ (Γ.cyclic x).btw c i j ∧ (j = c → i = c) :=
  le_iff_btw_of_forall_le (Γ.cyclic x) (Γ.order x) (Γ.btw_iff x) c i j hc

/-- The cilium as a point of the circle: the links at a vertex together with one more point
`⊥`, the cilium, carry a cyclic order that restricts to the cyclic order of the links and in
which the cilium, a link `i` and a link `j` are met clockwise in this order exactly when `i`
comes no later than `j`. -/
theorem exists_circularOrder_withBot (Γ : CiliatedLinkGraph S L) (x : S) :
    ∃ C : CircularOrder (WithBot {i : L // Γ.target i = x}),
      (∀ i j k : {i : L // Γ.target i = x},
        C.btw (i : WithBot _) j k ↔ (Γ.cyclic x).btw i j k) ∧
      ∀ i j : {i : L // Γ.target i = x}, C.btw ⊥ (i : WithBot _) j ↔ (Γ.order x).le i j := by
  let _ := Γ.order x
  refine ⟨LinearOrder.toCircularOrder _, fun i j k => ?_, fun i j => ?_⟩
  · rw [Γ.btw_iff x i j k]
    change (WithBot.some i ≤ WithBot.some j ∧ WithBot.some j ≤ WithBot.some k ∨
      WithBot.some j ≤ WithBot.some k ∧ WithBot.some k ≤ WithBot.some i ∨
        WithBot.some k ≤ WithBot.some i ∧ WithBot.some i ≤ WithBot.some j) ↔ _
    simp only [WithBot.coe_le_coe]
  · change (⊥ ≤ WithBot.some i ∧ WithBot.some i ≤ WithBot.some j ∨
      WithBot.some i ≤ WithBot.some j ∧ WithBot.some j ≤ ⊥ ∨
        WithBot.some j ≤ ⊥ ∧ ⊥ ≤ WithBot.some i) ↔ _
    simp only [WithBot.coe_le_coe, bot_le, true_and, le_bot_iff, WithBot.coe_ne_bot, and_false,
      false_and, or_false]

/-- The reversal pairs the links: it is injective. -/
theorem injective_reverse (Γ : CiliatedLinkGraph S L) : Function.Injective Γ.reverse :=
  fun i j h => by rw [← Γ.reverse_reverse i, h, Γ.reverse_reverse]

/-- Two cyclic orders with the same triples are equal. -/
theorem circularOrder_ext {α : Type*} {A B : CircularOrder α}
    (h : ∀ a b c, A.btw a b c ↔ B.btw a b c) : A = B := by
  have hs : ∀ a b c, A.sbtw a b c ↔ B.sbtw a b c := fun a b c => by
    rw [@sbtw_iff_btw_not_btw _ A.toCircularPreorder, @sbtw_iff_btw_not_btw _ B.toCircularPreorder,
      h a b c, h c b a]
  rcases A with @⟨@⟨@⟨⟨bA⟩, ⟨sA⟩, _, _, _, _⟩, _⟩, _⟩
  rcases B with @⟨@⟨@⟨⟨bB⟩, ⟨sB⟩, _, _, _, _⟩, _⟩, _⟩
  have hb : bA = bB := by
    funext a b c
    exact propext (h a b c)
  have hs' : sA = sB := by
    funext a b c
    exact propext (hs a b c)
  subst hb hs'
  rfl

/-- The cyclic orders are determined by the cilia: two ciliated graphs with the same underlying
graph and the same order at each vertex are equal. -/
theorem eq_of_le_iff {Γ Γ' : CiliatedLinkGraph S L} (hr : Γ.reverse = Γ'.reverse)
    (ht : Γ.target = Γ'.target)
    (hle : ∀ (i j : L) (e : Γ.target i = Γ.target j),
      (Γ.order (Γ.target j)).le ⟨i, e⟩ ⟨j, rfl⟩ ↔
        (Γ'.order (Γ'.target j)).le ⟨i, by rw [← ht, e]⟩ ⟨j, rfl⟩) : Γ = Γ' := by
  obtain ⟨r, t, rr, rn, cyc, ord, law⟩ := Γ
  obtain ⟨r', t', rr', rn', cyc', ord', law'⟩ := Γ'
  dsimp only at hr ht hle
  subst hr ht
  have ho : ord = ord' := by
    funext x
    refine LinearOrder.ext fun a b => ?_
    obtain ⟨b, rfl⟩ := b
    obtain ⟨a, ha⟩ := a
    exact hle a b ha
  subst ho
  have hc : cyc = cyc' :=
    funext fun x => circularOrder_ext fun a b c => (law x a b c).trans (law' x a b c).symm
  subst hc
  rfl

end General

section Move

variable {S L : Type*}

/-- Cutting a linear order open before `c`: the elements from `c` on come first, then the
elements before `c`, each part in its old order. -/
theorem toLex_le_iff {α : Type*} [LinearOrder α] (c a b : α) :
    toLex (decide (a < c), a) ≤ toLex (decide (b < c), b) ↔
      c ≤ a ∧ b < c ∨ (a < c ↔ b < c) ∧ a ≤ b := by
  rw [Prod.Lex.le_iff]
  by_cases ha : a < c <;> by_cases hb : b < c <;> simp [ha, hb, not_lt.mp]

/-- Cutting a linear order open before `c` does not change the cyclic order that it closes up
to. -/
theorem rot_iff {α : Type*} [LinearOrder α] (c i j k : α) :
    (i ≤ j ∧ j ≤ k ∨ j ≤ k ∧ k ≤ i ∨ k ≤ i ∧ i ≤ j) ↔
      (toLex (decide (i < c), i) ≤ toLex (decide (j < c), j) ∧
          toLex (decide (j < c), j) ≤ toLex (decide (k < c), k) ∨
        toLex (decide (j < c), j) ≤ toLex (decide (k < c), k) ∧
          toLex (decide (k < c), k) ≤ toLex (decide (i < c), i) ∨
        toLex (decide (k < c), k) ≤ toLex (decide (i < c), i) ∧
          toLex (decide (i < c), i) ≤ toLex (decide (j < c), j)) := by
  simp only [toLex_le_iff]
  by_cases hi : i < c <;> by_cases hj : j < c <;> by_cases hk : k < c <;> grind

open Classical in
/-- The order at the vertex `x` after the cilium at the target of the link `c` is moved to stand
just before `c`: at that vertex the links from `c` on are counted first, then the links that
came before `c`; the orders at the other vertices are kept. -/
noncomputable abbrev movedOrder (Γ : CiliatedLinkGraph S L) (c : L) (x : S) :
    LinearOrder {i : L // Γ.target i = x} :=
  if h : Γ.target c = x then
    letI := Γ.order x
    LinearOrder.lift' (fun i : {i : L // Γ.target i = x} => toLex (decide (i < ⟨c, h⟩), i))
      fun _ _ e => congrArg (fun p => (ofLex p).2) e
  else Γ.order x

/-- Moving the cilium: the ciliated graph in which the cilium at the vertex to which the link
`c` points stands just before `c`, and everything else is kept. -/
noncomputable def moveCilium (Γ : CiliatedLinkGraph S L) (c : L) : CiliatedLinkGraph S L where
  reverse := Γ.reverse
  target := Γ.target
  reverse_reverse := Γ.reverse_reverse
  reverse_ne := Γ.reverse_ne
  cyclic := Γ.cyclic
  order := movedOrder Γ c
  btw_iff x i j k := by
    rw [Γ.btw_iff x i j k]
    by_cases h : Γ.target c = x
    · rw [movedOrder, dif_pos h]
      exact @rot_iff _ (Γ.order x) ⟨c, h⟩ i j k
    · rw [movedOrder, dif_neg h]

/-- Moving the cilium keeps the graph and its cyclic orders. -/
theorem moveCilium_cyclic (Γ : CiliatedLinkGraph S L) (c : L) :
    (moveCilium Γ c).reverse = Γ.reverse ∧ (moveCilium Γ c).target = Γ.target ∧
      (moveCilium Γ c).cyclic = Γ.cyclic :=
  ⟨rfl, rfl, rfl⟩

/-- After the cilium is moved to stand before a link `c`, this link is counted first among the
links that point to its target. -/
theorem le_moveCilium (Γ : CiliatedLinkGraph S L) (x : S) (c k : {i : L // Γ.target i = x}) :
    ((moveCilium Γ c.1).order x).le c k := by
  obtain ⟨c, rfl⟩ := c
  let _ := Γ.order (Γ.target c)
  change (movedOrder Γ c (Γ.target c)).le _ _
  rw [movedOrder, dif_pos rfl]
  refine (toLex_le_iff (⟨c, rfl⟩ : {i : L // Γ.target i = Γ.target c}) ⟨c, rfl⟩ k).mpr ?_
  by_cases hk : k < ⟨c, rfl⟩
  · exact Or.inl ⟨le_rfl, hk⟩
  · exact Or.inr ⟨by simp [hk], not_lt.mp hk⟩

/-- Moving the cilium at one vertex keeps the orders at the other vertices. -/
theorem moveCilium_order_of_ne (Γ : CiliatedLinkGraph S L) (c : L) (x : S)
    (h : Γ.target c ≠ x) : (moveCilium Γ c).order x = Γ.order x := by
  change movedOrder Γ c x = _
  rw [movedOrder, dif_neg h]

/-- At a vertex with finitely many links the cilium has as many places as there are links: the
linear orders of the links at the vertex that refine their cyclic order are as many as the
links, each of which can be counted first. -/
theorem card_orders (Γ : CiliatedLinkGraph S L) (x : S) [Finite {i : L // Γ.target i = x}]
    [Nonempty {i : L // Γ.target i = x}] :
    Nat.card {o : LinearOrder {i : L // Γ.target i = x} // ∀ i j k, (Γ.cyclic x).btw i j k ↔
      o.le i j ∧ o.le j k ∨ o.le j k ∧ o.le k i ∨ o.le k i ∧ o.le i j} =
      Nat.card {i : L // Γ.target i = x} := by
  refine (Nat.card_eq_of_bijective (fun c => ⟨(moveCilium Γ c.1).order x,
    (moveCilium Γ c.1).btw_iff x⟩) ⟨fun c c' h => ?_, fun o => ?_⟩).symm
  · have h' : (moveCilium Γ c.1).order x = (moveCilium Γ c'.1).order x := congrArg Subtype.val h
    have h1 := le_moveCilium Γ x c c'
    rw [h'] at h1
    exact ((moveCilium Γ c'.1).order x).le_antisymm _ _ h1 (le_moveCilium Γ x c' c)
  · obtain ⟨o, ho⟩ := o
    obtain ⟨c, hc⟩ := @Finite.exists_min _ _ _ _ o id
    refine ⟨c, Subtype.ext (LinearOrder.ext fun i j => ?_)⟩
    exact (le_iff_btw_of_forall_le (Γ.cyclic x) _ ((moveCilium Γ c.1).btw_iff x) c i j
      (le_moveCilium Γ x c)).trans (le_iff_btw_of_forall_le (Γ.cyclic x) o ho c i j hc).symm

end Move

section Flags

variable {S L : Type*} [Finite S] [Finite L]

/-- The oriented link `i` names a half-edge, the end of its edge at the vertex `target i`:
forgetting the cyclic orders of a ciliated graph leaves a finite graph with a linear order on
the half-edges at each vertex. -/
def toCiliatedGraph (Γ : CiliatedLinkGraph S L) : CiliatedGraph S L where
  vert := Γ.target
  flip := Γ.reverse
  flip_flip := Γ.reverse_reverse
  flip_ne := Γ.reverse_ne
  order := Γ.order

/-- The cyclic orders are no further datum: forgetting them is a bijection from the ciliated
graphs with vertices `S` and oriented links `L` onto the finite graphs with vertices `S` and
half-edges `L` that carry a linear order on the half-edges at each vertex. -/
theorem bijective_toCiliatedGraph :
    Function.Bijective (toCiliatedGraph : CiliatedLinkGraph S L → CiliatedGraph S L) := by
  constructor
  · intro Γ Γ' h
    have key : ∀ G G' : CiliatedGraph S L, G = G' → ∀ (i j : L) (e : G.vert i = G.vert j)
        (e' : G'.vert i = G'.vert j),
        (G.order (G.vert j)).le ⟨i, e⟩ ⟨j, rfl⟩ ↔ (G'.order (G'.vert j)).le ⟨i, e'⟩ ⟨j, rfl⟩ := by
      rintro G _ rfl i j e e'
      exact Iff.rfl
    exact eq_of_le_iff (congrArg CiliatedGraph.flip h) (congrArg CiliatedGraph.vert h)
      fun i j e => key _ _ h i j e _
  · intro G
    exact ⟨⟨G.flip, G.vert, G.flip_flip, G.flip_ne,
      fun x => @LinearOrder.toCircularOrder _ (G.order x), G.order, fun _ _ _ _ => Iff.rfl⟩, rfl⟩

end Flags

section OneVertex

/-- In a graph with one vertex: going clockwise around the vertex from the link `i`, one reaches
the link `j` before the link `k`. -/
def Clockwise {L : Type*} (Γ : CiliatedLinkGraph Unit L) (i j k : L) : Prop :=
  (Γ.cyclic ()).btw ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩

/-- In a graph with one vertex: counted from the cilium, the link `i` comes no later than the
link `j`. -/
def Precedes {L : Type*} (Γ : CiliatedLinkGraph Unit L) (i j : L) : Prop :=
  (Γ.order ()).le ⟨i, rfl⟩ ⟨j, rfl⟩

/-- The links come in pairs: no graph has three links. -/
theorem isEmpty_unit_fin_three : IsEmpty (CiliatedLinkGraph Unit (Fin 3)) :=
  ⟨fun Γ => by
    have key : ∀ f : Fin 3 → Fin 3, (∀ i, f (f i) = i) → ∃ i, f i = i := by decide
    obtain ⟨i, hi⟩ := key Γ.reverse Γ.reverse_reverse
    exact Γ.reverse_ne i hi⟩

/-- The graph with one vertex and two loops `a`, `b` on the torus. Its links `a`, `b`, `a⁻¹`,
`b⁻¹` are named `0`, `1`, `2`, `3`, in the order in which they are met clockwise around the
vertex, and the cilium stands just before the link `c`. -/
def torus (c : Fin 4) : CiliatedLinkGraph Unit (Fin 4) where
  reverse i := i + 2
  target _ := ()
  reverse_reverse := by decide
  reverse_ne := by decide
  cyclic _ := @LinearOrder.toCircularOrder _ (LinearOrder.lift' (fun i => i.1)
    Subtype.val_injective)
  order _ := LinearOrder.lift' (fun i => i.1 - c) fun _ _ e => Subtype.ext (sub_left_injective e)
  btw_iff := by
    rintro - ⟨i, -⟩ ⟨j, -⟩ ⟨k, -⟩
    change (i ≤ j ∧ j ≤ k ∨ j ≤ k ∧ k ≤ i ∨ k ≤ i ∧ i ≤ j) ↔
      (i - c ≤ j - c ∧ j - c ≤ k - c ∨ j - c ≤ k - c ∧ k - c ≤ i - c ∨
        k - c ≤ i - c ∧ i - c ≤ j - c)
    revert c i j k
    decide

theorem precedes_torus_iff (c i j : Fin 4) : Precedes (torus c) i j ↔ i - c ≤ j - c :=
  Iff.rfl

theorem clockwise_torus_iff (c i j k : Fin 4) :
    Clockwise (torus c) i j k ↔ i ≤ j ∧ j ≤ k ∨ j ≤ k ∧ k ≤ i ∨ k ≤ i ∧ i ≤ j :=
  Iff.rfl

/-- The example of the source, with the cilium before `a`: the link `a⁻¹` is the reverse of
`a` and `b⁻¹` that of `b`, and the links are counted in the order `a`, `b`, `a⁻¹`, `b⁻¹`. -/
theorem torus_zero :
    (torus 0).reverse 0 = 2 ∧ (torus 0).reverse 1 = 3 ∧ Precedes (torus 0) 0 1 ∧
      Precedes (torus 0) 1 2 ∧ Precedes (torus 0) 2 3 ∧ ¬Precedes (torus 0) 1 0 := by
  simp only [precedes_torus_iff]
  decide

/-- With the cilium before `b` the links are counted in the order `b`, `a⁻¹`, `b⁻¹`, `a`. -/
theorem torus_one :
    Precedes (torus 1) 1 2 ∧ Precedes (torus 1) 2 3 ∧ Precedes (torus 1) 3 0 ∧
      ¬Precedes (torus 1) 0 1 := by
  simp only [precedes_torus_iff]
  decide

/-- There is a ciliated graph with one vertex and two loops `a`, `b` whose links are counted
from the cilium, and met clockwise, in the order `a`, `b`, `a⁻¹`, `b⁻¹`. -/
theorem exists_precedes :
    ∃ Γ : CiliatedLinkGraph Unit (Fin 4), Γ.reverse 0 = 2 ∧ Γ.reverse 1 = 3 ∧ Precedes Γ 0 1 ∧
      Precedes Γ 1 2 ∧ Precedes Γ 2 3 ∧ Clockwise Γ 0 1 2 ∧ Clockwise Γ 1 2 3 :=
  ⟨torus 0, by simp only [precedes_torus_iff, clockwise_torus_iff]; decide⟩

/-- Moving the cilium of the graph on the torus from before `a` to before the link `c` gives the
ciliation in which `c` comes first. -/
theorem moveCilium_torus (c : Fin 4) : moveCilium (torus 0) c = torus c := by
  refine eq_of_le_iff rfl rfl fun i j _ => ?_
  change (movedOrder (torus 0) c ()).le ⟨i, rfl⟩ ⟨j, rfl⟩ ↔ i - c ≤ j - c
  rw [movedOrder, dif_pos rfl]
  refine (@toLex_le_iff _ ((torus 0).order ()) ⟨c, rfl⟩ ⟨i, rfl⟩ ⟨j, rfl⟩).trans ?_
  change (c - 0 ≤ i - 0 ∧ j - 0 < c - 0 ∨ (i - 0 < c - 0 ↔ j - 0 < c - 0) ∧ i - 0 ≤ j - 0) ↔
    i - c ≤ j - c
  revert c i j
  decide

/-- The clockwise walk along the boundary of a plaquette of the graph on the torus: no link lies
strictly between the link `i` and the link `i + 1`, which is therefore the next link clockwise,
and passing again and again from a link to the reverse of the next link one runs from `a`
through all four links. So the graph has one plaquette, with four sides, and one vertex and two
edges: it is a graph on the torus. -/
theorem torus_plaquette (c : Fin 4) :
    (∀ i k, ¬((torus c).cyclic ()).sbtw ⟨i, rfl⟩ ⟨k, rfl⟩ ⟨i + 1, rfl⟩) ∧
      ∀ i, ∃ n, (fun i => (torus c).reverse (i + 1))^[n] 0 = i := by
  constructor
  · intro i k
    change ¬(i < k ∧ k < i + 1 ∨ k < i + 1 ∧ i + 1 < i ∨ i + 1 < i ∧ i < k)
    revert i k
    decide
  · have h : ∀ i : Fin 4, ∃ n ∈ Finset.range 4, (fun i : Fin 4 => i + 1 + 2)^[n] 0 = i := by
      decide
    exact fun i => (h i).imp fun n hn => hn.2

/-- An order that does not follow the circle is no cilium: when the links are met clockwise in
the order `a`, `b`, `a⁻¹`, `b⁻¹`, they are not counted in the order `a`, `a⁻¹`, `b`. -/
theorem not_precedes_of_clockwise :
    ¬∃ Γ : CiliatedLinkGraph Unit (Fin 4),
      (∀ i j k, Clockwise Γ i j k ↔ i ≤ j ∧ j ≤ k ∨ j ≤ k ∧ k ≤ i ∨ k ≤ i ∧ i ≤ j) ∧
        Precedes Γ 0 2 ∧ Precedes Γ 2 1 := by
  rintro ⟨Γ, hc, h02, h21⟩
  have h := (hc 0 2 1).mp ((Γ.btw_iff () ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨1, rfl⟩).mpr (Or.inl ⟨h02, h21⟩))
  revert h
  decide

/-- The graph on the torus has exactly four ciliations, one for each of its four links that can
come first: there are four ciliated graphs with one vertex whose links `a`, `b`, `a⁻¹`, `b⁻¹`
are met clockwise in this order. -/
theorem card_torus :
    Nat.card {Γ : CiliatedLinkGraph Unit (Fin 4) // Γ.reverse = (fun i => i + 2) ∧
      ∀ i j k, Clockwise Γ i j k ↔ i ≤ j ∧ j ≤ k ∨ j ≤ k ∧ k ≤ i ∨ k ≤ i ∧ i ≤ j} = 4 := by
  have hbij : Function.Bijective fun c : Fin 4 =>
      (⟨torus c, rfl, fun _ _ _ => Iff.rfl⟩ : {Γ : CiliatedLinkGraph Unit (Fin 4) //
        Γ.reverse = (fun i => i + 2) ∧
          ∀ i j k, Clockwise Γ i j k ↔ i ≤ j ∧ j ≤ k ∨ j ≤ k ∧ k ≤ i ∨ k ≤ i ∧ i ≤ j}) := by
    constructor
    · intro c c' h
      have h' : torus c = torus c' := congrArg Subtype.val h
      have h1 : Precedes (torus c) c' c ↔ Precedes (torus c') c' c := by rw [h']
      rw [precedes_torus_iff, precedes_torus_iff] at h1
      have key : ∀ c c' : Fin 4, (c' - c ≤ c - c ↔ c' - c' ≤ c - c') → c = c' := by decide
      exact key c c' h1
    · rintro ⟨Γ, hr, hcyc⟩
      obtain ⟨⟨c, hc0⟩, hc⟩ := @Finite.exists_min _ _ _ ⟨⟨(0 : Fin 4), rfl⟩⟩ (Γ.order ()) id
      refine ⟨c, Subtype.ext (eq_of_le_iff hr.symm (funext fun _ => rfl) fun i j _ => ?_)⟩
      have h := le_iff_btw_of_least Γ () ⟨c, rfl⟩ ⟨i, rfl⟩ ⟨j, rfl⟩ hc
      have h2 : ∀ c i j : Fin 4, ((c ≤ i ∧ i ≤ j ∨ i ≤ j ∧ j ≤ c ∨ j ≤ c ∧ c ≤ i) ∧
          (j = c → i = c)) ↔ i - c ≤ j - c := by decide
      have hmain : Precedes Γ i j ↔ i - c ≤ j - c := by
        rw [← h2 c i j, ← hcyc c i j]
        exact h.trans (and_congr Iff.rfl (by rw [Subtype.mk.injEq, Subtype.mk.injEq]))
      exact hmain.symm
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

end OneVertex

section Tetrahedron

/-- The oriented links of the tetrahedron with the vertices `0`, `1`, `2`, `3`: the pair
`(u, x)` with `u ≠ x` is the link along the edge between `u` and `x` that points from `u`
towards `x`. -/
abbrev TetraLink : Type := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

/-- The place of the link from `u` among the three links that point to the vertex `x` of the
tetrahedron, counted clockwise, as seen from outside, starting from the smallest neighbour of
`x`: around `0` the neighbours come in the order `1`, `2`, `3`, around `1` in the order `0`,
`3`, `2`, around `2` in the order `0`, `1`, `3` and around `3` in the order `0`, `2`, `1`. -/
def tetraRank (x u : Fin 4) : ℕ :=
  ![![0, 0, 1, 2], ![0, 0, 2, 1], ![0, 1, 0, 2], ![0, 2, 1, 0]] x u

theorem tetraRank_injective :
    ∀ x u v : Fin 4, u ≠ x → v ≠ x → tetraRank x u = tetraRank x v → u = v := by
  decide

/-- The graph of a triangulation: the vertices and edges of the tetrahedron, which triangulates
the sphere, with the cilium at each vertex placed just before the link from its smallest
neighbour. -/
def tetra : CiliatedLinkGraph (Fin 4) TetraLink where
  reverse p := ⟨(p.1.2, p.1.1), p.2.symm⟩
  target p := p.1.2
  reverse_reverse _ := rfl
  reverse_ne p h := p.2 (congrArg (fun q : TetraLink => q.1.2) h)
  cyclic x := @LinearOrder.toCircularOrder _ (LinearOrder.lift' (fun p => tetraRank x p.1.1.1)
    fun a b e => Subtype.ext (Subtype.ext (Prod.ext
      (tetraRank_injective x _ _ (fun h => a.1.2 (h.trans a.2.symm))
        (fun h => b.1.2 (h.trans b.2.symm)) e) (a.2.trans b.2.symm))))
  order x := LinearOrder.lift' (fun p => tetraRank x p.1.1.1)
    fun a b e => Subtype.ext (Subtype.ext (Prod.ext
      (tetraRank_injective x _ _ (fun h => a.1.2 (h.trans a.2.symm))
        (fun h => b.1.2 (h.trans b.2.symm)) e) (a.2.trans b.2.symm)))
  btw_iff _ _ _ _ := Iff.rfl

/-- Three links point to each vertex of the tetrahedron. -/
theorem card_tetra (x : Fin 4) : Nat.card {i : TetraLink // tetra.target i = x} = 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  revert x
  decide

/-- The order at a vertex of the tetrahedron: the link from `u` comes no later than the link
from `v` exactly when `u` has the lower place. -/
theorem tetra_le_iff (x u v : Fin 4) (hu : u ≠ x) (hv : v ≠ x) :
    (tetra.order x).le ⟨⟨(u, x), hu⟩, rfl⟩ ⟨⟨(v, x), hv⟩, rfl⟩ ↔ tetraRank x u ≤ tetraRank x v :=
  Iff.rfl

/-- The neighbour from which the next link comes, clockwise around `x`, after the link from
`u`. -/
def tetraNext (x u : Fin 4) : Fin 4 :=
  ![![0, 2, 3, 1], ![3, 1, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3]] x u

theorem tetraNext_ne : ∀ x u : Fin 4, u ≠ x → tetraNext x u ≠ x := by
  decide

/-- No link lies strictly between the link from `u` and the link from `tetraNext x u`, which is
therefore the next link clockwise around `x`. -/
theorem not_sbtw_tetraNext (x u w : Fin 4) (hu : u ≠ x) (hw : w ≠ x) :
    ¬(tetra.cyclic x).sbtw ⟨⟨(u, x), hu⟩, rfl⟩ ⟨⟨(w, x), hw⟩, rfl⟩
      ⟨⟨(tetraNext x u, x), tetraNext_ne x u hu⟩, rfl⟩ := by
  change ¬(tetraRank x u < tetraRank x w ∧ tetraRank x w < tetraRank x (tetraNext x u) ∨
    tetraRank x w < tetraRank x (tetraNext x u) ∧ tetraRank x (tetraNext x u) < tetraRank x u ∨
      tetraRank x (tetraNext x u) < tetraRank x u ∧ tetraRank x u < tetraRank x w)
  revert x u w
  decide

/-- The clockwise walk along the boundary of a plaquette: from a link pointing to `x`, pass to
the reverse of the next link clockwise around `x`. -/
def tetraFace (p : TetraLink) : TetraLink :=
  ⟨(p.1.2, tetraNext p.1.2 p.1.1), (tetraNext_ne p.1.2 p.1.1 p.2).symm⟩

/-- The plaquettes of the tetrahedron are triangles: the walk along the boundary of a plaquette
closes up after three links, and not before. -/
theorem tetraFace_three :
    ∀ p : TetraLink, tetraFace (tetraFace (tetraFace p)) = p ∧ tetraFace p ≠ p := by
  decide

end Tetrahedron

end CiliatedLinkGraphSanity
