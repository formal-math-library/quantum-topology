/-
The proof of Teleman's reconstruction theorem.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT.Statements
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Proofs.Classification
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly

/-!
# Semisimple cohomological field theories: reconstruction

The uniqueness of the `R`-matrix and Givental's conjecture are proved in `Proofs.Uniqueness` and
`Proofs.GenusZero`.

## Main results

* `UnitalCohFT.exists_rMatrix_of_isSemisimple_proved`.
-/

namespace UnitalCohFT

open ModuliIntersectionData StableMappingClass.Recon

/-- **Teleman's reconstruction theorem.**

Route: the data exist (`Moduli.exists_moduliIntersectionData_isDeligneMumford`).  In place of the
theorems cited there on stable cohomology, freeness of the classes `κ` and `ψ` on smooth curves of
large genus is proved (`exists_isFreeUpTo_of_isDeligneMumford`): Harer stability is
`Tower.isExactInRange` with `Kappa.map_blockSum_inl_injective`, Mumford's conjecture is
`bijective_evenEval_kappa` from `Kappa.exists_nonvanishing_kappaFamily` and
`UpperBound.rank_groupCohomology_mod_le`, and Looijenga's theorem on marked points is replaced by
the torus quotients `isTorusQuotient_forget`.  The rules of pulling back
and pushing forward along gluing and forgetting are proved in orbifold charts
(`forgetFacts_of_isDeligneMumford`, `gluingBaseChange_of_isDeligneMumford`,
`gluingCalculus_of_isDeligneMumford`).  Givental's action on the topological part exists
(`exists_isTranslation_isRMatrixAction`) and satisfies the gluing laws
(`isGluingFamily_actionFamily`).  Departures: the `R`-matrix is built degree by degree
(`exists_rMatrix_of_actionFamilies`), the first difference from the theory being a first
variation on smooth curves of large genus (`hasStableVariations_of_facts`), in place of the
exponentials of combinations of the classes `κ`; that nothing else is
left on the boundary is shown by Euler classes of the strata with one component of large genus
(`detectsTangentFamilies_of_hasStarEulerClasses`), and without points by the dilaton
equation with `κ₀ = 2g - 2` (`kappaClass_zero_eq`). -/
theorem exists_rMatrix_of_isSemisimple_proved :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
        F.IsSemisimple → ∃ (R : RMatrix F.pairing)
            (Θ : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          M.IsTranslation (R.translationCoeff F.unit)
              (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
            M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) :=
  exists_rMatrix_of_gluingCalculus (fun _ => forgetFacts_of_isDeligneMumford)
    (fun _ => gluingBaseChange_of_isDeligneMumford) fun _ => gluingCalculus_of_isDeligneMumford

end UnitalCohFT
