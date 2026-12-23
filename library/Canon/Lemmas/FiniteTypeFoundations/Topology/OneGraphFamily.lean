/-
Families of at most one Y-graph from surgeries.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphClassSurgery

/-!
# Families of at most one Y-graph

A surgery along a Y-graph gives a family with one member whose subfamilies have the cobordism and
the result as results, and a cobordism with an interior piece gives the empty family with itself
as result.

## Main results

* `FiniteTypeFoundations.Cobordism.IsYGraphSurgery.exists_family`.
-/

open Set
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- A surgery along a Y-graph as the results of a family with one member. -/
theorem Cobordism.IsYGraphSurgery.exists_family {M N : Cobordism g f} (h : M.IsYGraphSurgery N) :
    ∃ (P : Cobordism.InteriorPiece M)
      (G : Fin 1 → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (U : Fin 1 → Set P.space.carrier)
      (κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier),
      (∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ p : Finset (Fin 1), M.IsSurgeryAlong P
        (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) (if p = ∅ then M else N) := by
  obtain ⟨P, G, hG, U, κ, hκ, hMN⟩ := h
  refine ⟨P, fun _ => G, fun _ => U, fun _ => κ, fun _ => ⟨hG, hκ⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun p => ?_⟩
  rcases p.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [if_pos rfl]
    exact isSurgeryRelBoundary_self_of_isEmpty _ _
  · obtain rfl : p = Finset.univ :=
      Finset.eq_univ_iff_forall.2 fun j => Subsingleton.elim i j ▸ hi
    rw [if_neg Finset.univ_nonempty.ne_empty]
    exact IsSurgeryRelBoundary.finOne (j := P.map) (κ := fun _ : Fin 1 => κ) hMN

end FiniteTypeFoundations

end
