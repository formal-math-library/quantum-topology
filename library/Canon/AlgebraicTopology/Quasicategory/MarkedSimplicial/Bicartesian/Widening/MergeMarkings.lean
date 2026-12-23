import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian

open CategoryTheory Simplicial

namespace MarkedOverMergeWidening

/-- Extending along `Fin 2 → Unit` the doubly marked `Δ[1]` over itself whose first marking is
all edges and whose second marking holds only the degenerate edges gives the marking of all
edges: the two markings are merged, and the nondegenerate edge is marked. -/
theorem extend_merge_marked :
    ((SSet.MarkedOver.extend (S := (Δ[1] : SSet.{0})) (fun _ : Fin 2 => ())).obj
      ⟨Δ[1], 𝟙 _, fun i => {e | i = 1 → e ∈ (Δ[1] : SSet.{0}).degenerate 1},
        fun _ _ h _ => h⟩).marked () = Set.univ := by
  ext e
  exact ⟨fun _ => Set.mem_univ _, fun _ => Or.inr ⟨0, rfl, fun h => absurd h (by decide)⟩⟩

/-- The adjunction `extend j ⊣ restrict j` at `j : Fin 2 → Unit`: the identity of `Δ[1]`, as a
map from the doubly marked `Δ[1]` (first marking all edges, second the degenerate ones) to the
restriction of `Δ[1]` marked by all its edges, transposes to a map out of the merged object
whose underlying map of simplicial sets is the identity. -/
theorem extendAdjunction_merge_hom :
    (((SSet.MarkedOver.extendAdjunction (S := (Δ[1] : SSet.{0}))
        (fun _ : Fin 2 => ())).homEquiv
      ⟨Δ[1], 𝟙 _, fun i => {e | i = 1 → e ∈ (Δ[1] : SSet.{0}).degenerate 1},
        fun _ _ h _ => h⟩
      ⟨Δ[1], 𝟙 _, fun _ => Set.univ, fun _ => Set.subset_univ _⟩).symm
      ⟨𝟙 _, Category.comp_id _, fun _ _ _ => Set.mem_univ _⟩).hom = 𝟙 _ := by
  rw [SSet.MarkedOver.extendAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The reindexing `Fin 2 → Unit` is none of the source's reindexings `Unit → Fin 2`: its source
`Fin 2` is not equivalent to `Unit`, and its target `Unit` is not equivalent to `Fin 2`. -/
theorem fin_two_not_equiv_unit_and_back :
    ¬ Nonempty (Fin 2 ≃ Unit) ∧ ¬ Nonempty (Unit ≃ Fin 2) :=
  ⟨fun ⟨e⟩ => by simpa using Fintype.card_congr e,
    fun ⟨e⟩ => by simpa using Fintype.card_congr e⟩

/-- At the constant reindexing `Unit → Fin 2` at `0` the declaration gives back the forgetful
functor `π : (X, E, E') ↦ (X, E)`. -/
theorem forgetCartesian_eq_restrict (S : SSet.{0}) :
    SSet.DoublyMarkedOver.forgetCartesian (S := S) =
      SSet.MarkedOver.restrict (fun _ : Unit => (0 : Fin 2)) :=
  rfl

end MarkedOverMergeWidening
