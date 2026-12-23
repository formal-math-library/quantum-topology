/-
Isomorphisms of graphs with two-cells.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Simple connectivity along an isomorphism

An isomorphism of graphs that carries cells to cells carries simple connectivity of the
two-complexes.

## Main results

* `SimpleGraph.IsSimplyConnectedWith.of_iso`
-/

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {F : ∀ u, Set (G.Walk u u)} {K : ∀ x, Set (H.Walk x x)}

/-- A map that sends each edge to one edge sends a walk to its image. -/
theorem mapWalk_eq_map (φ : G →g H) :
    ∀ {u v : V} (p : G.Walk u v),
      mapWalk φ (fun _ _ h => Walk.cons (φ.map_adj h) .nil) p = p.map φ
  | _, _, .nil => rfl
  | _, _, .cons h p => by
    rw [mapWalk, mapWalk_eq_map φ p, Walk.cons_append, Walk.nil_append, Walk.map_cons]

/-- An isomorphism carrying cells to cells carries simple connectivity. -/
theorem IsSimplyConnectedWith.of_iso (hG : G.IsSimplyConnectedWith F) (φ : G ≃g H)
    (hcell : ∀ a, ∀ c ∈ F a, c.map φ.toHom ∈ K (φ a)) : H.IsSimplyConnectedWith K := by
  refine hG.of_mapWalk φ.toHom φ.surjective
    (fun _ _ h => Walk.cons (φ.toHom.map_adj h) .nil)
    (fun a b h => WalkHomotopic.step_back (φ.toHom.map_adj h)) (fun a c hc => ?_)
    (fun a a' he => ?_) fun x y h => ?_
  · rw [mapWalk_eq_map]
    exact .of_mem (hcell a c hc)
  · obtain rfl : a = a' := φ.injective he
    exact ⟨.nil, .refl _⟩
  · obtain ⟨a, rfl⟩ := φ.surjective x
    obtain ⟨b, rfl⟩ := φ.surjective y
    exact ⟨a, b, .cons (φ.map_adj_iff.1 h) .nil, rfl, rfl, .refl _⟩

end SimpleGraph
