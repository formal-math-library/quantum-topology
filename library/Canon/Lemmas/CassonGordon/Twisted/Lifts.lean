/-
The lifts of simplices to the cover of a cocycle.
-/
import Canon.Lemmas.CassonGordon.Twisted.Complex
import Canon.Lemmas.CassonGordon.Twisted.Cover

/-!
# Lifts of simplices to the cover of a cocycle

In a cover of a `1`-cocycle with values in a group `G` every simplex has one lift for each value
in `G`; the faces of the lifts are lifts of the faces.

## Main definitions

* `Knot.CassonGordon.IsCocycleCover.liftSimplex`: the lift with a given value.

## Main results

* `Knot.CassonGordon.IsCocycleCover.δ_liftSimplex`: its faces.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex

noncomputable section

namespace Knot.CassonGordon

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {G : Type} [AddCommGroup G]
  {a : singularCochain X G 1} {p : C(E, X)} {b : E → G}

/-- The lift of a simplex with a given value of `b` at the vertex `0`. -/
def IsCocycleCover.liftSimplex (hp : IsCocycleCover a p b) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (g : G) :
    (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ :=
  (hp.lift n σ g).choose

/-- The lift lies over the simplex and has the given value of `b` at the vertex `0`. -/
theorem IsCocycleCover.liftSimplex_spec (hp : IsCocycleCover a p b) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (g : G) :
    singularSimplexMap n p (hp.liftSimplex σ g) = σ ∧
      b (toMap (hp.liftSimplex σ g) (stdSimplex.vertex 0)) = g :=
  (hp.lift n σ g).choose_spec.1

/-- The faces of a lift are lifts of the faces. -/
theorem IsCocycleCover.δ_liftSimplex (hp : IsCocycleCover a p b) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (g : G) :
    (TopCat.toSSet.obj (TopCat.of E)).δ 0 (hp.liftSimplex σ g) =
        hp.liftSimplex ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) (g + a (firstEdge σ)) ∧
      ∀ i : Fin (n + 1), (TopCat.toSSet.obj (TopCat.of E)).δ i.succ (hp.liftSimplex σ g) =
        hp.liftSimplex ((TopCat.toSSet.obj (TopCat.of X)).δ i.succ σ) g := by
  obtain ⟨h1, h2⟩ := hp.liftSimplex_spec σ g
  generalize hp.liftSimplex σ g = τ at h1 h2 ⊢
  refine ⟨(hp.lift n _ _).choose_spec.2 _ ⟨?_, ?_⟩,
    fun i => (hp.lift n _ _).choose_spec.2 _ ⟨?_, ?_⟩⟩
  · rw [← δ_singularSimplexMap]
    exact congrArg _ h1
  · have he := hp.edge (firstEdge τ)
    rw [firstEdge, map_eq_reindex, toMap_reindex_vertex, toMap_reindex_vertex] at he
    rw [δ_eq_reindex, toMap_reindex_vertex, ← h2, ← h1]
    exact he.symm
  · rw [← δ_singularSimplexMap]
    exact congrArg _ h1
  · rw [δ_eq_reindex, toMap_reindex_vertex, ← h2, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)]

end Knot.CassonGordon
