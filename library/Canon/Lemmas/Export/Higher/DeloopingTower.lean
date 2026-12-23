import Canon.Lemmas.HigherCat.UnderlyingEmKMonoidal
import Canon.Lemmas.HigherCat.UnderlyingEmLevel

/-!
# Deloopings of symmetric monoidal fold Segal spaces that need not be complete

A symmetric monoidal `k`-fold Segal space whose levels are Kan complexes has, for every `m`, a
delooping that is a fold Segal space with `m + k` directions and is connected below `m`.
Completeness plays no part.

## Main results

* `Export.isNFoldSegal_underlyingEm`
* `Export.isJConnected_underlyingEm`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Export

open HigherCat InfinityCat

variable {k : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k}

/-- The deloopings of a symmetric monoidal fold Segal space with Kan levels are fold Segal
spaces. -/
theorem isNFoldSegal_underlyingEm (hC : IsSymmetricMonoidal C)
    (kC : ∀ (a : SegalGamma) K, SSet.KanComplex ((C.obj a).obj K)) (m : ℕ) :
    IsNFoldSegal (underlyingEm m C) := by
  refine ⟨fun i K => ?_, fun i K => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact underlyingEm.isSegalSpace_slice_castAdd hC kC i K
    · rw [underlyingEm.slice_natAdd]
      exact (hC.1 _).1 i _
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact fun x => underlyingEm.isWeakEquivalence_map_freeze hC i K _
    · rw [comp_underlyingEm_of_head_eq_const _ _ (freezeFunctor_natAdd_comp_headIndex i K),
        freezeFunctor_natAdd_comp_tailIndex]
      exact fun x => ((hC.1 _).2 i _).isWeakEquivalence_map rfl _

/-- The delooping in `m` new directions is connected at every place below `m`. -/
theorem isJConnected_underlyingEm (hC : IsSymmetricMonoidal C) {m j : ℕ} (hj : j < m) :
    IsJConnected j (underlyingEm m C) := by
  intro i hi K
  obtain ⟨i, rfl⟩ : ∃ a : Fin m, Fin.castAdd k a = i := ⟨⟨i, by omega⟩, rfl⟩
  refine underlyingEm.isWeakEquivalence_toUnit_obj hC _ i ?_
  rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl]

end Export
