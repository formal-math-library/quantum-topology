/-
Final pointed actions on the slices under one cube.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.FinalSlices
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.OneCube
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp

/-!
# Final pointed actions on the slices under one cube

In a tensor-presentable category pointed actions on the slice under one cube have a final member,
as sections on that slice (compare Lurie, *Higher algebra*, 5.3.1.15).

## Main results

* `FieldTheoryResults.DefectTriple.SliceActions.exists_isStronglyFinal_singleCube`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple.SliceActions

/-- **Pointed actions on the slice under one cube have a final member.** -/
theorem exists_isStronglyFinal_singleCube {d : ℕ} {κ : Cardinal.{0}}
    {C : SymmetricMonoidalInfinityCategory.{1}} (hC : C.IsTensorPresentable κ)
    {B : (cubeFamilies.{1} d : SSet.{1}) ⟶ C.total}
    (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) C.proj B)
    (σ : (Δ[0] : SSet.{1}) ⟶ Targets d)
    (hσ : (singleCubesProj d).app _ (σ.app _ (stdSimplex.obj₀Equiv.symm 0)) = NFin.pt 1) :
    ∃ z : (actionsOn C.proj B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌,
      IsStronglyFinal z := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory (actionsOn C.proj B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) :=
    quasicategory_relativeSections
  obtain ⟨z, hz⟩ := exists_isHomTerminal_pointedActions_singleCube d hC hB (σ ≫ 𝟙 _) fun x => by
    obtain rfl : x = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    exact hσ
  revert z
  rw [pointedActions_comp]
  exact fun z hz => ⟨z, (isStronglyFinal_iff_isHomTerminal z).2 hz⟩

end FieldTheoryResults.DefectTriple.SliceActions

end
