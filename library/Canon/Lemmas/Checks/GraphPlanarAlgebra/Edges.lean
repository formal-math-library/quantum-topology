/-
The edges of a bipartite graph, directed from the even to the odd vertices.
-/
import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Bipartite graphs by their edges

A bipartite graph with multiple edges is often given by its sets of even and of odd vertices and by
a set of edges, each with an even source and an odd target.  `BipartiteMultigraph` records the
number of edges between two vertices instead.  Here the edges are recovered from this number.

## Main definitions

* `Checks.GraphEdges.Edge`: the edges, directed from the even to the odd vertices.

## Main results

* `Checks.GraphEdges.natCard_edge`: the number of edges from one vertex to another.
* `Checks.GraphEdges.bijective_dart`: the darts are the edges and the edges run through backwards.
* `Checks.GraphEdges.exists_graph`: every finite set of edges with sources and targets is that of
  a graph.
-/

open BipartiteMultigraph

namespace Checks.GraphEdges

universe u

variable {V : Type u} (G : BipartiteMultigraph V)

/-- The edges of the graph, each directed from its even vertex to its odd vertex. -/
def Edge : Type u :=
  {d : G.Dart // G.side d.src = false}

variable {G}

/-- An edge joins vertices on different sides. -/
theorem side_dst (d : G.Dart) : G.side d.dst = !G.side d.src := by
  have h := G.side_ne d.src d.dst fun h => (h ▸ d.index).elim0
  cases h1 : G.side d.src <;> cases h2 : G.side d.dst <;> simp [h1, h2] at h ⊢

/-- Between an even and an odd vertex there are as many edges as the graph records. -/
theorem natCard_edge {v w : V} (hv : G.side v = false) :
    Nat.card {e : Edge G // e.1.src = v ∧ e.1.dst = w} = G.adj v w := by
  have e : Fin (G.adj v w) ≃ {e : Edge G // e.1.src = v ∧ e.1.dst = w} :=
    { toFun := fun i => ⟨⟨⟨v, w, i⟩, hv⟩, rfl, rfl⟩
      invFun := fun e => e.1.1.index.cast (by rw [e.2.1, e.2.2])
      left_inv := fun i => rfl
      right_inv := by
        rintro ⟨⟨⟨a, b, i⟩, h⟩, rfl, rfl⟩
        rfl }
  rw [← Nat.card_congr e, Nat.card_fin]

/-- **The darts are the edges `ε` and the edges `ε*` run through backwards.** -/
theorem bijective_dart :
    Function.Bijective (Sum.elim (fun e => e.1) fun e => e.1.rev : Edge G ⊕ Edge G → G.Dart) := by
  have hrev : ∀ e : Edge G, G.side e.1.rev.src = true := fun e => by
    show G.side e.1.dst = true
    rw [side_dst, e.2]
    rfl
  refine ⟨?_, fun d => ?_⟩
  · rintro (e | e) (e' | e') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have h1 := hrev e'
      rw [← show e.1 = e'.1.rev from h, e.2] at h1
      cases h1
    · have h1 := hrev e
      rw [show e.1.rev = e'.1 from h, e'.2] at h1
      cases h1
    · refine congrArg Sum.inr (Subtype.ext ?_)
      rw [← Dart.rev_rev e.1, show e.1.rev = e'.1.rev from h, Dart.rev_rev]
  · by_cases h : G.side d.src = false
    · exact ⟨Sum.inl ⟨d, h⟩, rfl⟩
    · have h1 : G.side d.rev.src = false := by
        show G.side d.dst = false
        rw [side_dst]
        simpa using h
      exact ⟨Sum.inr ⟨d.rev, h1⟩, d.rev_rev⟩

/-- **Every finite set of edges, each with an even source and an odd target, is that of a
graph**: there are as many edges from `a` to `b` as the graph records, in both directions. -/
theorem exists_graph {A B E : Type u} [Finite E] (s : E → A) (t : E → B) :
    ∃ G : BipartiteMultigraph (A ⊕ B), (∀ a, G.side (Sum.inl a) = false) ∧
      (∀ b, G.side (Sum.inr b) = true) ∧
      ∃ φ : E ≃ Edge G, ∀ e, (φ e).1.src = Sum.inl (s e) ∧ (φ e).1.dst = Sum.inr (t e) := by
  let c : A → B → ℕ := fun a b => Nat.card {e : E // s e = a ∧ t e = b}
  let G : BipartiteMultigraph (A ⊕ B) :=
    { adj := fun v w => v.elim (fun a => w.elim (fun _ => 0) fun b => c a b)
        fun b => w.elim (fun a => c a b) fun _ => 0
      adj_comm := by rintro (a | b) (a' | b') <;> rfl
      side := Sum.isRight
      side_ne := by rintro (a | b) (a' | b') h <;> simp at h ⊢ }
  refine ⟨G, fun _ => rfl, fun _ => rfl, ?_⟩
  let f : E → Edge G := fun e =>
    ⟨⟨Sum.inl (s e), Sum.inr (t e),
      Finite.equivFin {e' : E // s e' = s e ∧ t e' = t e} ⟨e, rfl, rfl⟩⟩, rfl⟩
  have key : ∀ {a a' b b'} (x : {e : E // s e = a ∧ t e = b}) (x' : {e : E // s e = a' ∧ t e = b'}),
      (⟨Sum.inl a, Sum.inr b, Finite.equivFin _ x⟩ : G.Dart) =
        ⟨Sum.inl a', Sum.inr b', Finite.equivFin _ x'⟩ → x.1 = x'.1 := by
    intro a a' b b' x x' h
    injection h with h1 h2 h3
    cases h1
    cases h2
    rw [(Finite.equivFin _).injective (eq_of_heq h3)]
  refine ⟨Equiv.ofBijective f ⟨fun e e' h => ?_, ?_⟩, fun e => ⟨rfl, rfl⟩⟩
  · exact key ⟨e, rfl, rfl⟩ ⟨e', rfl, rfl⟩ (congrArg Subtype.val h)
  · rintro ⟨⟨a | b, a' | b', i⟩, h⟩
    · exact i.elim0
    · obtain ⟨⟨e, rfl, rfl⟩, he⟩ := (Finite.equivFin {e : E // s e = a ∧ t e = b'}).surjective i
      exact ⟨e, by simp only [f]; rw [he]⟩
    · cases h
    · cases h

end Checks.GraphEdges
