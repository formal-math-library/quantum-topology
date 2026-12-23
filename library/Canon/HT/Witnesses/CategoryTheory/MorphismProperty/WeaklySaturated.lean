import Canon.CategoryTheory.MorphismProperty.WeaklySaturated
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

open CategoryTheory CategoryTheory.MorphismProperty

namespace HT.Witnesses.CategoryTheory.MorphismProperty.WeaklySaturated

universe u

/-- The monomorphisms of simplicial sets are stable under transfinite pushouts (indexed by
well-ordered types in `Type u`); with retracts they form a weakly saturated class (Lurie, DAG X,
Definition 1.4.4). -/
theorem monomorphisms_sSet_isStableUnderTransfinitePushouts :
    IsStableUnderTransfinitePushouts.{u} (monomorphisms SSet.{u}) := by
  refine ⟨?_⟩
  change transfiniteCompositions.{u} (monomorphisms SSet.{u}).pushouts ≤ _
  rw [transfiniteCompositions_le_iff, pushouts_le_iff]

end HT.Witnesses.CategoryTheory.MorphismProperty.WeaklySaturated
