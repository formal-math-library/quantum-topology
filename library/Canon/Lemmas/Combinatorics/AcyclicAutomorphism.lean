/-
Automorphisms of finite trees.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Automorphisms of finite forests are determined on the leaves

An injective homomorphism of an acyclic graph to itself carries a path between two fixed vertices to
a path between them, so to the same path.  In a finite acyclic graph each vertex lies on a path
between two vertices with at most one neighbour, one that cannot be prolonged.

## Main results

* `SimpleGraph.IsAcyclic.map_eq_self_of_mem_support`: paths between fixed vertices are fixed.
* `SimpleGraph.IsAcyclic.map_eq_self`: the identity on the leaves is the identity.
-/

open Function

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {φ : G →g G} {v : V}

/-- An injective homomorphism of an acyclic graph to itself fixes the paths between fixed
vertices. -/
theorem IsAcyclic.map_eq_self_of_mem_support (hG : G.IsAcyclic) (hφ : Injective φ) {a b : V}
    (ha : φ a = a) (hb : φ b = b) {p : G.Walk a b} (hp : p.IsPath) (hv : v ∈ p.support) :
    φ v = v := by
  have h1 : ((p.map φ).copy ha hb).IsPath := by simpa using hp.map hφ
  have h2 := congrArg (fun q : G.Path a b => q.1.support)
    ((hG.subsingleton_path a b).elim ⟨_, h1⟩ ⟨p, hp⟩)
  simp only [Walk.support_copy, Walk.support_map] at h2
  exact List.map_inj_left.1 (h2.trans (List.map_id _).symm) v hv

/-- **Automorphisms of a finite acyclic graph are determined on the leaves**: one that fixes all
vertices with at most one neighbour is the identity. -/
theorem IsAcyclic.map_eq_self [Finite V] (hG : G.IsAcyclic) (hφ : Injective φ)
    (h : ∀ v, (G.neighborSet v).Subsingleton → φ v = v) (v : V) : φ v = v := by
  -- a longest path through the vertex
  have hfin : {n | ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ v ∈ p.support ∧
      p.length = n}.Finite := by
    have := Fintype.ofFinite V
    refine (Set.finite_lt_nat (Fintype.card V)).subset ?_
    rintro _ ⟨a, b, p, hp, -, rfl⟩
    exact hp.length_lt
  obtain ⟨_, ⟨a, b, p, hp, hv, rfl⟩, hmax⟩ := hfin.exists_maximal
    ⟨0, v, v, .nil, .nil, by simp, rfl⟩
  have ha : ∀ c, G.Adj a c → c = p.snd := fun c hc => hG.eq_snd_of_adj_start hp hc <| by
    by_contra hcp
    have := hmax ⟨c, b, p.cons hc.symm, hp.cons hcp, by simp [hv], rfl⟩
    grind [Walk.length_cons]
  have hb : ∀ c, G.Adj b c → c = p.penultimate := fun c hc =>
    hG.eq_penultimate_of_adj_end hp hc <| by
      by_contra hcp
      have := hmax ⟨a, c, p.concat hc, hp.concat hcp hc, by simp [Walk.support_concat, hv], rfl⟩
      grind [Walk.length_concat]
  exact hG.map_eq_self_of_mem_support hφ (h a fun c hc d hd => (ha c hc).trans (ha d hd).symm)
    (h b fun c hc d hd => (hb c hc).trans (hb d hd).symm) hp hv

end SimpleGraph
