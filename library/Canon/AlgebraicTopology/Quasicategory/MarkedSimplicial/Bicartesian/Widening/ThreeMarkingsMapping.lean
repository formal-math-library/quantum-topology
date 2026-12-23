import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian

open CategoryTheory Simplicial

namespace MarkedOverMappingWidening

/-- In the tensor `Δ[1] ⊗ M`, `M` the object `Δ[1]` over itself with three markings whose third
marking holds only the degenerate edges, the diagonal edge (the nondegenerate edge in both
factors) is not in the third marking: its image in `M` is the nondegenerate edge. -/
theorem diagonal_edge_not_mem_tensor_thirdMarking :
    ((SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.stdSimplex.objEquiv.symm (𝟙 _)) :
        (Δ[1] : SSet.{0}) _⦋1⦌ × (Δ[1] : SSet.{0}) _⦋1⦌) ∉
      (SSet.MarkedOver.tensor (Δ[1] : SSet.{0})
        (⟨Δ[1], 𝟙 _, fun i => {e | i = 2 → e ∈ (Δ[1] : SSet.{0}).degenerate 1},
          fun _ _ h _ => h⟩ : SSet.MarkedOver (Δ[1] : SSet.{0}) (Fin 3))).marked 2 := by
  have hnd : (SSet.stdSimplex.objEquiv.symm (𝟙 _) : (Δ[1] : SSet.{0}) _⦋1⦌) ∉
      (Δ[1] : SSet.{0}).degenerate 1 := by
    rw [← SSet.mem_nonDegenerate_iff_notMem_degenerate]
    exact SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1
  exact fun h => hnd (h rfl)

/-- With three markings of `Δ[1]` over itself, the mapping space from the object whose markings
are all edges to the object whose third marking holds only the degenerate edges (its first two
markings being all edges) has no vertex: a vertex would be a morphism carrying the nondegenerate
edge into the third marking. -/
theorem isEmpty_mapping_vertex_allMarked_to_thirdFlat :
    IsEmpty ((SSet.MarkedOver.mapping
      (⟨Δ[1], 𝟙 _, fun _ => Set.univ, fun _ => Set.subset_univ _⟩ :
        SSet.MarkedOver (Δ[1] : SSet.{0}) (Fin 3))
      ⟨Δ[1], 𝟙 _, fun i => {e | i = 2 → e ∈ (Δ[1] : SSet.{0}).degenerate 1},
        fun _ _ h _ => h⟩) _⦋0⦌) := by
  refine ⟨fun φ => ?_⟩
  have f := (SSet.MarkedOver.homEquivVertex _ _).symm φ
  have hf : f.hom = 𝟙 _ := by simpa using f.w
  have hnd : (SSet.stdSimplex.objEquiv.symm (𝟙 _) : (Δ[1] : SSet.{0}) _⦋1⦌) ∉
      (Δ[1] : SSet.{0}).degenerate 1 := by
    rw [← SSet.mem_nonDegenerate_iff_notMem_degenerate]
    exact SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1
  have hm := f.map_mem 2 (SSet.stdSimplex.objEquiv.symm (𝟙 _)) (Set.mem_univ _)
  have happ : f.hom.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 _) : (Δ[1] : SSet.{0}) _⦋1⦌) =
      SSet.stdSimplex.objEquiv.symm (𝟙 _) := by
    rw [hf]
    rfl
  rw [happ] at hm
  exact hnd (hm rfl)

/-- The index `Fin 3` of three markings is neither the index `Unit` of the marked simplicial sets
nor the index `Fin 2` of the doubly marked simplicial sets. -/
theorem fin_three_not_equiv_fin_two_or_unit :
    ¬ Nonempty (Fin 3 ≃ Fin 2) ∧ ¬ Nonempty (Fin 3 ≃ Unit) :=
  ⟨fun ⟨e⟩ => by simpa using Fintype.card_congr e,
    fun ⟨e⟩ => by simpa using Fintype.card_congr e⟩

/-- At two markings the vertices of `Map(M, N)` are the morphisms `M ⟶ N` of doubly marked
simplicial sets over `S`: the printed case. -/
theorem mapping_vertex_equiv_hom_doublyMarked {S : SSet.{0}} (M N : SSet.DoublyMarkedOver S) :
    Nonempty ((SSet.MarkedOver.mapping M N) _⦋0⦌ ≃ (M ⟶ N)) :=
  ⟨(SSet.MarkedOver.homEquivVertex M N).symm⟩

end MarkedOverMappingWidening
