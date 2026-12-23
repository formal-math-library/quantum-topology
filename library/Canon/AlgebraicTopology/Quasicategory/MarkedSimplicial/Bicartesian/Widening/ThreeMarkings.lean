import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian

open CategoryTheory Simplicial

namespace MarkedOverWidening

/-- With three markings of `Δ[1]` over itself there is no morphism from the object whose markings
are all edges to the object whose third marking holds only the degenerate edges (its first two
markings being all edges): the nondegenerate edge would have to land in the third marking. -/
theorem isEmpty_hom_allMarked_to_thirdFlat :
    IsEmpty ((⟨Δ[1], 𝟙 _, fun _ => Set.univ, fun _ => Set.subset_univ _⟩ :
        SSet.MarkedOver (Δ[1] : SSet.{0}) (Fin 3)) ⟶
      ⟨Δ[1], 𝟙 _, fun i => {e | i = 2 → e ∈ (Δ[1] : SSet.{0}).degenerate 1},
        fun _ _ h _ => h⟩) := by
  refine ⟨fun f => ?_⟩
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

/-- The index `Fin 3` of three markings is neither the index `Fin 2` of the doubly marked
simplicial sets `(X, E, E')` nor the index `Unit` of the marked simplicial sets `(X, E)`. -/
theorem fin_three_not_equiv_fin_two_or_unit :
    ¬ Nonempty (Fin 3 ≃ Fin 2) ∧ ¬ Nonempty (Fin 3 ≃ Unit) :=
  ⟨fun ⟨e⟩ => by simpa using Fintype.card_congr e,
    fun ⟨e⟩ => by simpa using Fintype.card_congr e⟩

/-- At the index `Fin 2` the declaration gives back the doubly marked simplicial sets over `S`. -/
theorem doublyMarkedOver_eq_markedOver_fin_two (S : SSet.{0}) :
    SSet.DoublyMarkedOver S = SSet.MarkedOver S (Fin 2) :=
  rfl

end MarkedOverWidening
