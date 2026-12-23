/-
The proof that the R-matrix of a semisimple cohomological field theory is unique.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT.Statements
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Classification
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.FreeOfDeligneMumford
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetFibreValue

/-!
# Semisimple cohomological field theories: uniqueness of the R-matrix

## Main results

* `UnitalCohFT.rMatrix_unique_of_isSemisimple_proved`.
-/

namespace UnitalCohFT

open ModuliIntersectionData StableMappingClass.Recon

/-- **Uniqueness of the `R`-matrix.**

Route: the Deligne–Mumford data exist on the spaces of stable curves
(`StableMappingClass.Moduli.exists_moduliIntersectionData_isDeligneMumford`).  The published proof
reads the `R`-matrix off the smooth curves in the stable range, which needs the classes `κ` and
`ψ` to generate their cohomology freely there, the theorem of Looijenga
(`exists_isFreeUpTo_of_isDeligneMumford`).  Of the theorems it rests on, Harer stability is
`Tower.isExactInRange` with `bijective_trivialMap_of_apply_mk`, and Mumford's conjecture is used on
the mapping class group as `bijective_evenEval_kappa`: the classes of
`Kappa.exists_nonvanishing_kappaFamily` are independent and
`UpperBound.rank_groupCohomology_mod_le` bounds the rank.  Departures: instead of Teichmüller
theory the classes of curves with tangent vectors at the marks inject into those of the orbits of
families of metrics (`injective_cohomologyMap_orbitsToSing`), where they are multiples of the
classes of the group (`exists_groupClass_baseSpaceMap_kappaClass_eq_smul`), and the torus
quotients `isTorusQuotient_forget` remove the vectors; the rules of gluing, forgetting and base
change are proved in the charts (`psiGluingFacts_of_isDeligneMumford`,
`forgetFacts_of_isDeligneMumford`, `gluingBaseChange_of_isDeligneMumford`).  Then, in the frame of
idempotents, the values on smooth curves with two marks separate `ψ₁^k`, `ψ₂^k` and `κ_k`
(`HasFreeClasses.hasIndependentClasses`), so the matrices agree degree by degree
(`rMatrix_unique_of_facts`). -/
theorem rMatrix_unique_of_isSemisimple_proved :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
        F.IsSemisimple → F.IsEven → ∀ (R R' : RMatrix F.pairing)
          (Θ Θ' : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ →
          M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) →
          M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ' →
          M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(F.omega g n)) → R = R' :=
  rMatrix_unique_of_hasFreeClasses fun _ hM =>
    exists_isFreeUpTo_of_isDeligneMumford hM (psiGluingFacts_of_isDeligneMumford hM)
      (forgetFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM)

end UnitalCohFT
