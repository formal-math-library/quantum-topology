import Canon.Geometry.Manifold.Jet.Transversality

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace JetStratificationEmptyExample

/-- The plane `ℝ²` has a stratification one of whose strata is empty (the strata: the whole plane,
of dimension `2`, and the empty set, of dimension `0`). So the structure admits empty strata. -/
theorem exists_stratification_with_empty_stratum :
    ∃ 𝒮 : Stratification (𝓡 2) (EuclideanSpace ℝ (Fin 2)), ∃ i, 𝒮.stratum i = ∅ := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⊤
  letI cs0 : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (∅ : Set (EuclideanSpace ℝ (Fin 2))) :=
    ChartedSpace.empty _ _
  have e0 : IsSmoothEmbedding (𝓡 0) (𝓡 2) ∞
      (Subtype.val : (∅ : Set (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨PUnit, inferInstance, inferInstance, fun x => isEmptyElim x⟩,
      Topology.IsEmbedding.subtypeVal⟩
  refine ⟨{
    Index := Bool
    stratum := fun b => cond b (U : Set (EuclideanSpace ℝ (Fin 2))) ∅
    dim := fun b => cond b 2 0
    chartedSpace := fun b => match b with
      | false => cs0
      | true => inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) U)
    isSmoothEmbedding := fun b => match b with
      | false => e0
      | true => IsSmoothEmbedding.of_opens (I := 𝓡 2) (n := ∞) U
    pairwise_disjoint := ?_
    iUnion_eq_univ := ?_ }, false, rfl⟩
  · rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · exact Set.empty_disjoint _
    · exact Set.disjoint_empty _
    · exact absurd rfl h
  · exact eq_univ_of_forall fun p => mem_iUnion.2 ⟨true, Set.mem_univ p⟩

end JetStratificationEmptyExample
