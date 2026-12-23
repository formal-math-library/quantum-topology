/-
Centres of algebras over cubes in a tensor-presentable category.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.CentreExistence
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.FineActions
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.MemberSlices
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.MemberUnions
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.PointArrows
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.SingleCubeSlices
import Canon.InfinityCat.TensorPresentable

/-!
# Centres of algebras over cubes

Pointed actions on the slices under one cube have final members; those on the slices follow by
descent along the fine arrows and their members, and glue to a centre (Lurie, *Higher algebra*,
5.3.1.14).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isCentre`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SliceActions

variable {d : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}} {B : (cubeFamilies.{1} d : SSet.{1}) ⟶ V}

/-- Pointed actions on a slice are final exactly when their restrictions to the fine arrows are. -/
theorem isStronglyFinal_iff_fine (hq : InfinityCat.IsSymmetricMonoidal q)
    (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) q B) (σ : (Δ[0] : SSet.{1}) ⟶ Targets d)
    (z : (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌) :
    IsStronglyFinal z ↔ IsStronglyFinal
      ((pull (ArrowLabels.fineUsing (singleCubesProj d) σ Set.univ).ι rfl :
        (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) ⟶
          (actionsOn q B (fineMap σ Set.univ) : SSet.{1})).app _ z) := by
  have := hq.isCoCartesianFibration.1
  rcases d.eq_zero_or_pos with rfl | hd
  · exact (isStronglyFinal_iff_fineUsing_univ_zero hB.1 σ z _ (lift_pull _ _ z)).symm
  · exact isStronglyFinal_iff_fineUsing hd hq hB σ z

/-- A final pointed action on the fine arrows gives one on the slice. -/
theorem exists_isStronglyFinal_of_fine (hq : InfinityCat.IsSymmetricMonoidal q)
    (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) q B) (σ : (Δ[0] : SSet.{1}) ⟶ Targets d)
    (h : ∃ y : (actionsOn q B (fineMap σ Set.univ) : SSet.{1}) _⦋0⦌, IsStronglyFinal y) :
      ∃ z : (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌, IsStronglyFinal z := by
  have := hq.isCoCartesianFibration.1
  rcases d.eq_zero_or_pos with rfl | hd
  · exact exists_isStronglyFinal_of_fineUsing_univ_zero hB.1 σ h
  · exact exists_isStronglyFinal_of_fineUsing hd hq hB σ h

/-- **Algebras over cubes in a tensor-presentable category have centres.** -/
theorem exists_isCentre (d : ℕ) {κ : Cardinal.{0}} {C : SymmetricMonoidalInfinityCategory.{1}}
    (hC : C.IsTensorPresentable κ)
    (B : (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) _⦋0⦌) :
    ∃ Z : (algebraActions (cubeFamilies.proj.{1} d) C.proj B : SSet.{1}) _⦋0⦌,
      IsCentre (cubeFamilies.proj.{1} d) C.proj B Z := by
  have hq : InfinityCat.IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  have hB := (vertex_mem_fullSubcomplex_iff _).1 B.2.2
  have hext := membersExtend hq hB
  obtain ⟨z, hz, hpull⟩ := exists_finalSlices hq hB (isStronglyFinal_iff_fine hq hB)
    (exists_isStronglyFinal_of_fine hq hB) (isStronglyFinal_iff_members hq hB hext)
    (exists_isStronglyFinal_members hq hB hext) (exists_isStronglyFinal_singleCube hC hB)
  exact exists_isCentre_of_finalSlices d B z hz hpull

end FieldTheoryResults.DefectTriple

end
