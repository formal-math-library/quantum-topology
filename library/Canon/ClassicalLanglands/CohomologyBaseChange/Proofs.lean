import Canon.ClassicalLanglands.CohomologyBaseChange.Statements
import Canon.Lemmas.ClassicalLanglands.Coherent.PerfectCech

/-!
# Proof that cohomology of proper flat families is perfect and commutes with base change

The statement is in `Canon.ClassicalLanglands.CohomologyBaseChange.Statements`. The ingredients are
the Čech complex of an affine cover, Noetherian approximation and the finiteness theorem, collected
in `Canon.Lemmas.ClassicalLanglands.Coherent.PerfectCech`.
-/

universe w₁ w₂ u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A proof of `coherentCohomology_of_proper_flat`: the Čech complex of an affine cover computes
the cohomology, commutes with base change, and comes from a Noetherian ring, over which its
cohomology is finitely generated.

Route: EGA III 3.2.1 is `finite_cohomology_of_coherent`, by dévissage (`IsExactClass.of_coherent`),
Chow's lemma (`AlgebraicGeometry.exists_chow`) and finiteness and vanishing for the twisting sheaves
of projective schemes (EGA III 2.2.1,
`AlgebraicGeometry.ProjectiveChartData.exists_forall_twistSystem`). For EGA III 7.7: the Čech
complex of an affine cover computes derived global sections (`derivedSectionsObjCechIso`) and
commutes with base change (`isIso_transposeComplexHom_cechPullbackComplex`, giving
`isIso_baseChangeMap_of_isPullback`); a bounded flat complex with finitely generated cohomology over
a Noetherian ring has a finite projective model
(`CochainComplex.exists_finite_projective_quasiIso`). The general base is reduced to a Noetherian
one by descending scheme and module (`GLCoherent.exists_noetherian_model`, EGA IV 8), and the model
is cut down to degrees `0` to `d` by vanishing above the dimension of the fibre at each closed point
(`exactAt_extendScalars_cechModuleComplex`, from
`openCohomology_top_eq_zero_of_topologicalKrullDim_le`). Departure: flatness of `f` is not used,
only that of `F` over the base. -/
theorem coherentCohomology_of_proper_flat_proved {A : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (d : ℕ)
    (hd : ∀ s : Spec A, topologicalKrullDim (f.fiber s) ≤ d)
    (F : X.Modules) [SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf) F]
    (hF : IsFlatOverSpec f F)
    [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)] :
    (∃ P : CochainComplex (ModuleCat.{u} A) ℤ, P.IsStrictlyGE 0 ∧ P.IsStrictlyLE d ∧
        (∀ n, Module.Finite A (P.X n) ∧ Module.Projective A (P.X n)) ∧
        Nonempty (DerivedCategory.Q.obj P ≅ derivedSectionsObj f F)) ∧
      (∀ (A' : CommRingCat.{u}) (φ : A ⟶ A')
        [HasDerivedCategory.{w₁} (Limits.pullback f (Spec.map φ)).Modules]
        [HasDerivedCategory.{w₂} (ModuleCat.{u} A')],
        IsIso (derivedBaseChangeMap f (Limits.pullback.snd f (Spec.map φ))
          (Limits.pullback.fst f (Spec.map φ)) Limits.pullback.condition F)) ∧
      (IsNoetherianRing A → ∀ i : ℤ, Module.Finite A (cohomologyModule f F i)) := by
  have := isSeparated_of_spec f
  have := isQuasicoherent_of_isFinitePresentation F
  obtain ⟨n, U, hU, haff, P, ψ, hP₀, hPd, hP, _⟩ := exists_perfect_cechModuleComplex f hd F hF
  let e : DerivedCategory.Q.obj P ≅ derivedSectionsObj f F :=
    asIso (DerivedCategory.Q.map ψ) ≪≫ derivedSectionsObjCechIso f F hU haff
  refine ⟨⟨P, hP₀, hPd, hP, ⟨e⟩⟩, fun A' φ _ _ ↦
    isIso_baseChangeMap_of_isPullback f (IsPullback.of_hasPullback f (Spec.map φ)) F hF hU haff,
    fun _ i ↦ finite_cohomology_of_coherent f
      ⟨inferInstance, hasFiniteSections_of_isFinitePresentation F⟩ i⟩

end AlgebraicGeometry.Scheme.Modules
