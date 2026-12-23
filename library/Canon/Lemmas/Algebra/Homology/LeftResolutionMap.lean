import Canon.Lemmas.Algebra.Homology.LeftResolutionExchange

/-!
# Exact functors carrying one functorial left resolution to another

If the comparison of the coverings of two functorial left resolutions along a functor preserving
kernels is an isomorphism, so is the comparison of the resolutions; with an invertible exchange of
additive functors, so is the exchange with the resolutions.

## Main results

* `CategoryTheory.Abelian.LeftResolution.isIso_resolutionComparisonApp`
* `CategoryTheory.Abelian.LeftResolution.extendedExchangeIso`
-/

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Abelian.LeftResolution

variable {A A' : Type*} [Category* A] [Abelian A] [Category* A'] [Abelian A']
  {Λ : LeftResolution (𝟭 A)} {Λ' : LeftResolution (𝟭 A')} {G : A' ⥤ A}
  [G.PreservesZeroMorphisms] [∀ {X Y : A'} (g : X ⟶ Y), PreservesLimit (parallelPair g 0) G]

lemma isIso_kernelToImage {X Y : A} {g : X ⟶ Y} {X' Y' : A'} {g' : X' ⟶ Y'}
    (a : X ⟶ G.obj X') (b : Y ⟶ G.obj Y') (w : g ≫ b = a ≫ G.map g') [IsIso a] [IsIso b] :
    IsIso (kernelToImage a b w) := by
  unfold kernelToImage
  infer_instance

variable (γ : G ⋙ Λ.F ≅ Λ'.F ⋙ G)
  (hγ : ∀ M, γ.hom.app M ≫ G.map (Λ'.π.app M) = Λ.π.app (G.obj M))

lemma isIso_resolutionComparisonApp (M : A') : IsIso (resolutionComparisonApp γ.hom hγ M) := by
  have : ∀ N, IsIso (γ.hom.app N) := fun N => NatIso.hom_app_isIso γ N
  have h : ∀ n, IsIso ((resolutionComparisonApp γ.hom hγ M).f n) := fun n => by
    induction n using Nat.twoStepInduction with
    | zero =>
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Λ.chainComplexXZeroIso _).isIso_hom
        (@IsIso.comp_isIso _ _ _ _ _ _ _ (this M)
          (G.mapIso (Λ'.chainComplexXZeroIso M)).isIso_inv)
    | one =>
      have h' := @isIso_kernelToImage _ _ _ _ _ _ G _ _ _ _ (Λ.π.app (G.obj M)) _ _ (Λ'.π.app M)
        (γ.hom.app M) (𝟙 _) ((Category.comp_id _).trans (hγ M).symm) (this M) (IsIso.id _)
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Λ.chainComplexXOneIso _).isIso_hom
        (@IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso Λ.F _)
          (@IsIso.comp_isIso _ _ _ _ _ _ _ (this _)
            (G.mapIso (Λ'.chainComplexXOneIso M)).isIso_inv))
    | more n h₀ h₁ =>
      rw [resolutionComparisonApp_f_succ_succ]
      have h' := @isIso_kernelToImage _ _ _ _ _ _ G _ _ _ _
        ((Λ.chainComplex (G.obj M)).d (n + 1) n) _ _ ((Λ'.chainComplex M).d (n + 1) n)
        ((resolutionComparisonApp γ.hom hγ M).f (n + 1))
        ((resolutionComparisonApp γ.hom hγ M).f n)
        ((resolutionComparisonApp γ.hom hγ M).comm (n + 1) n).symm h₁ h₀
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Λ.chainComplexXIso _ n).isIso_hom
        (@IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso Λ.F _)
          (@IsIso.comp_isIso _ _ _ _ _ _ _ (this _)
            (G.mapIso (Λ'.chainComplexXIso M n)).isIso_inv))
  exact HomologicalComplex.Hom.isIso_of_components _

variable {B B' : Type*} [Category* B] [Preadditive B] [HasZeroObject B] [Category* B']
  [Preadditive B'] [HasZeroObject B'] {H : A ⥤ B} [H.Additive] {H' : A' ⥤ B'} [H'.Additive]
  {G' : B' ⥤ B} [G'.Additive] (ν : G ⋙ H ≅ H' ⋙ G')

/-- `H` of the resolutions by `Λ` is `G'` of `H'` of those by `Λ'`. -/
def extendedExchangeIso [G.Additive] :
    G ⋙ extendedResolution Λ H ≅
      extendedResolution Λ' H' ⋙ G'.mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents
    (fun M => @asIso _ _ _ _ ((extendedExchange γ.hom hγ ν.hom).app M) (by
      have := isIso_resolutionComparisonApp γ hγ M
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (Functor.map_isIso _ ((ComplexShape.embeddingDownNat.extendFunctor A).map
          (resolutionComparisonApp γ.hom hγ M)))
        (@IsIso.comp_isIso _ _ _ _ _ _ _
          ((H.mapHomologicalComplex _).mapIso (HomologicalComplex.mapExtendIso G _ _)).isIso_inv
          ((NatIso.mapHomologicalComplex ν (ComplexShape.up ℤ)).app _).isIso_hom)))
    fun f => (extendedExchange γ.hom hγ ν.hom).naturality f

end CategoryTheory.Abelian.LeftResolution
