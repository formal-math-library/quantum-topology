/-
Starring a simplex at a vertex that the complex has already.
-/
import Canon.SimplicialComplex.Stellar

/-!
# Stellar subdivision needs a new vertex

The formula of `PreAbstractSimplicialComplex.stellarSubdivisionB` makes sense for every vertex.  At
a new one it subdivides the complex; at an old one the dimension can drop.

## Main result

* `Checks.StellarSubdivision.exists_card_lt_of_mem_vertices`: an edge of a triangle, starred at the
  opposite vertex.
-/

open Finset PreAbstractSimplicialComplex

namespace Checks.StellarSubdivision

/-- **An old vertex gives no subdivision.** Starring an edge of a triangle at the opposite vertex
leaves the two other edges: a complex of dimension two becomes one of dimension one. -/
theorem exists_card_lt_of_mem_vertices :
    ∃ (K : PreAbstractSimplicialComplex (Fin 3)) (s : Finset (Fin 3)) (a : Fin 3),
      s ∈ K.faces ∧ a ∈ K.vertices ∧ a ∉ s ∧ (∃ t ∈ K.faces, t.card = 3) ∧
        ∀ t ∈ (K.stellarSubdivisionB s a).faces, t.card < 3 := by
  refine ⟨⟨{t | t.Nonempty}, fun t ht => ⟨ht, fun _ _ hu => hu⟩⟩, {0, 1}, 2, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, by simp⟩
  · exact Finset.singleton_nonempty _
  · decide
  · exact ⟨univ, univ_nonempty, by simp⟩
  · intro t ht
    by_contra h
    obtain rfl : t = univ := by
      refine Finset.eq_univ_of_card t (le_antisymm (Finset.card_le_univ t) ?_)
      simpa using h
    rcases ht with ⟨-, h⟩ | ⟨-, h, -⟩
    · exact h (subset_univ _)
    · exact h (by decide)

end Checks.StellarSubdivision
