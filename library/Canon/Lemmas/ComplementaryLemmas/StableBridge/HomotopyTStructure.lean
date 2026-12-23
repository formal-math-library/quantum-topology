import Canon.Lemmas.ComplementaryLemmas.StableBridge.TStructures

/-!
# t-structures on the homotopy category

A t-structure by degrees on a stable infinity-category is one on its triangulated homotopy category.

## Main results

* `ComplementaryLemmas.exists_triangulated_tStructure`
-/

universe u

open CategoryTheory Limits Simplicial Pretriangulated
open SSet InfinityCat InfinityFoundations

namespace ComplementaryLemmas

/-- **A t-structure by degrees is one on the homotopy category.** -/
theorem exists_triangulated_tStructure {C : SSet.{u}} (t : C.TStructure)
    [Preadditive (hoFunctor.obj C)] [HasShift (hoFunctor.obj C) ℤ]
    [HasZeroObject (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
    [Pretriangulated (hoFunctor.obj C)]
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (hφ : ∀ T, T ∈ distTriang (hoFunctor.obj C) ↔ IsCofiberTriangle φ T) :
    ∃ T : Triangulated.TStructure (hoFunctor.obj C), (∀ n x, T.le n (hoObj x) ↔ t.le n x) ∧
      ∀ n x, T.ge n (hoObj x) ↔ t.ge n x := by
  have hC := isStableCategory_of_isStable t.isStable
  have := hC.quasicategory
  obtain ⟨T, hP, hQ⟩ := (isTStructure_of_tStructure t).exists_homotopy_tStructure (φ := φ) hφ
  refine ⟨T, fun n x ↦ ?_, fun n x ↦ ?_⟩
  · rw [le_iff_mem_connectiveFrom, ← Set.ext hP]
    exact (Set.ext_iff.1 (connectiveFrom_neg_le_eq φ hC T n) x).symm
  · rw [ge_iff_mem_coconnectiveUpTo, ← Set.ext hQ]
    exact (Set.ext_iff.1 (coconnectiveUpTo_neg_ge_eq φ hC T n) x).symm

end ComplementaryLemmas
