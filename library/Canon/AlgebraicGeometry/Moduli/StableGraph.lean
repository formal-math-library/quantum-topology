/-
Stable graphs with labelled vertices and oriented, labelled edges.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring.RingNF

/-!
# Stable graphs

A stable graph of genus `g` with `n` legs indexes a boundary stratum of `M̄_{g,n}`.  A sum over
isomorphism classes of stable graphs weighted by `1 / |Aut|` is the sum over graphs whose `V`
vertices are numbered and whose `E` edges are numbered and oriented, each weighted by
`1 / (V! E! 2^E)`: by the orbit–stabiliser theorem a class has `V! E! 2^E / |Aut|` numberings.

## Main definitions

* `StableGraph g n`: a stable graph with numbered vertices and numbered oriented edges.
* `StableGraph.slots`, `StableGraph.slot`: the legs and half-edges at a vertex, in their order.
* `StableGraph.weight`: the weight `1 / (V! E! 2^E)`.
-/

open Finset

/-- The **stable graphs of genus `g` with `n` legs**, with numbered vertices and numbered,
oriented edges: a genus on every vertex, the vertex at either end of every edge (the end `false`
first), and the vertex of every leg.  The graph is connected and not empty, the genera and the
first Betti number `E - V + 1` add up to `g`, and it is stable: a vertex of genus `h` with `m`
legs and half-edges has `2h - 2 + m > 0`.  Loops and multiple edges are allowed.

See more: teleman-structure-2d-semi p.21
Convention: vertices are numbered and edges are numbered and oriented; an isomorphism class is an orbit of the renumberings, and its automorphisms are the renumberings that fix a representative. -/
@[ext] structure StableGraph (g n : ℕ) where
  /-- The number of vertices. -/
  numVertices : ℕ
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The genus of a vertex. -/
  genus : Fin numVertices → ℕ
  /-- The vertex at each of the two ends of an edge. -/
  endVertex : Fin numEdges → Bool → Fin numVertices
  /-- The vertex of a leg. -/
  legVertex : Fin n → Fin numVertices
  numVertices_pos : 0 < numVertices
  connected : ∀ v w, Relation.EqvGen
    (fun a b => ∃ e, endVertex e false = a ∧ endVertex e true = b) v w
  genus_eq : ∑ v, genus v + numEdges + 1 = g + numVertices
  stable : ∀ v, 2 < 2 * genus v +
    ((List.finRange n).filter (legVertex · = v)).length +
    (((List.finRange numEdges).flatMap fun e => [(e, false), (e, true)]).filter
      fun h => endVertex h.1 h.2 = v).length

namespace StableGraph

variable {g n : ℕ} (Γ : StableGraph g n)

/-- The legs and half-edges of a stable graph. -/
abbrev Slot : Type := Fin n ⊕ Fin Γ.numEdges × Bool

/-- The vertex of a leg or half-edge. -/
def slotVertex : Γ.Slot → Fin Γ.numVertices :=
  Sum.elim Γ.legVertex fun h => Γ.endVertex h.1 h.2

/-- The legs and half-edges at a vertex: the legs in their order, then the half-edges in the
order of the edges, the first end before the second. -/
def slots (v : Fin Γ.numVertices) : List Γ.Slot :=
  ((List.finRange n).filter (Γ.legVertex · = v)).map Sum.inl ++
    (((List.finRange Γ.numEdges).flatMap fun e => [(e, false), (e, true)]).filter
      fun h => Γ.endVertex h.1 h.2 = v).map Sum.inr

/-- The number of legs and half-edges at a vertex. -/
abbrev valence (v : Fin Γ.numVertices) : ℕ :=
  (Γ.slots v).length

/-- The `i`-th leg or half-edge at a vertex. -/
def slot (v : Fin Γ.numVertices) (i : Fin (Γ.valence v)) : Γ.Slot :=
  (Γ.slots v).get i

/-- Every vertex has a stable moduli space of curves. -/
theorem two_lt_valence (v : Fin Γ.numVertices) : 2 < 2 * Γ.genus v + Γ.valence v := by
  have := Γ.stable v
  simp only [valence, slots, List.length_append, List.length_map]
  omega

/-- The weight `1 / (V! E! 2^E)` of a numbered stable graph. -/
def weight : ℚ :=
  1 / (Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges : ℕ)

/-- The legs and half-edges are distributed over the vertices. -/
theorem sum_valence : ∑ v, Γ.valence v = n + 2 * Γ.numEdges := by
  have key : ∀ {α : Type} (f : α → Fin Γ.numVertices) (l : List α),
      ∑ v, (l.filter (f · = v)).length = l.length := by
    intro α f l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.length_cons]
      rw [← ih]
      calc ∑ v, (if decide (f a = v) = true then a :: List.filter (fun x => decide (f x = v)) l
            else List.filter (fun x => decide (f x = v)) l).length
          = ∑ v, ((if f a = v then 1 else 0) +
              (List.filter (fun x => decide (f x = v)) l).length) :=
            Finset.sum_congr rfl fun v _ => by by_cases h : f a = v <;> simp [h, add_comm]
        _ = _ := by rw [Finset.sum_add_distrib]; simp [add_comm]
  simp only [valence, slots, List.length_append, List.length_map, Finset.sum_add_distrib]
  rw [key Γ.legVertex, key fun h : Fin Γ.numEdges × Bool => Γ.endVertex h.1 h.2]
  simp [List.length_flatMap, mul_comm]

/-- A stable graph has at most `2g - 2 + n` vertices and `3g - 3 + n` edges. -/
theorem bounds : Γ.numVertices + 2 ≤ 2 * g + n ∧ Γ.numEdges + 3 ≤ 3 * g + n := by
  have h₁ : ∑ _v : Fin Γ.numVertices, 3 ≤ ∑ v, (2 * Γ.genus v + Γ.valence v) :=
    Finset.sum_le_sum fun v _ => Γ.two_lt_valence v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Γ.sum_valence] at h₁
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h₁
  have := Γ.genus_eq
  have := Γ.numVertices_pos
  omega

/-- There are finitely many numbered stable graphs of given genus and number of legs. -/
instance finite : Finite (StableGraph g n) := by
  let code : StableGraph g n → Σ V : Fin (2 * g + n + 1), Σ E : Fin (3 * g + n + 1),
      (Fin V → Fin (3 * g + n + 1)) × (Fin E → Bool → Fin V) × (Fin n → Fin V) := fun Γ =>
    ⟨⟨Γ.numVertices, by have := Γ.bounds; omega⟩, ⟨Γ.numEdges, by have := Γ.bounds; omega⟩,
      fun v => ⟨Γ.genus v, by
        have h := Γ.genus_eq
        have hv := Finset.single_le_sum (f := Γ.genus) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)
        have := Γ.bounds
        omega⟩, Γ.endVertex, Γ.legVertex⟩
  refine Finite.of_injective code fun Γ Δ h => ?_
  cases Γ; cases Δ
  simp only [code, Sigma.mk.inj_iff, Fin.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [heq_eq_eq, Sigma.mk.inj_iff, Fin.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [heq_eq_eq, Prod.mk.injEq, Prod.mk.injEq, funext_iff] at h
  obtain ⟨hg, he, hl⟩ := h
  congr 1
  funext v
  exact congrArg Fin.val (hg v)

/-- The numbered stable graphs of given genus and number of legs, as a finite type. -/
noncomputable instance fintype : Fintype (StableGraph g n) :=
  Fintype.ofFinite _

end StableGraph
