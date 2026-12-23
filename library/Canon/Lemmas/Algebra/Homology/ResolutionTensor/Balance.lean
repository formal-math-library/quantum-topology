/-
The two ways of resolving a tensor product of modules agree.
-/
import Canon.Lemmas.Algebra.Homology.KFlatTensor
import Canon.Lemmas.Algebra.Homology.ResolutionTensor
import Canon.Lemmas.FoamCategories.Complexes.HorizontalLaws

/-!
# Balance of derived tensor products of modules

For flat resolutions `F` of a module `M` and `G` of a module `N` over a commutative ring, `F ⊗ N`
and `G ⊗ M` have the same cohomology: both are the cohomology of the tensor product of two
projective resolutions.

## Main results

* `CochainComplex.nonempty_homology_tensorRight_balance`
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace CochainComplex

variable {A : Type u} [CommRing A] {M N : ModuleCat.{u} A}

/-- The tensor product of a module in degree zero with a complex is the complex tensored with the
module. -/
def tensorObjSingleIso (X : ModuleCat.{u} A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    HomologicalComplex.tensorObj ((single _ (ComplexShape.up ℤ) 0).obj X) K ≅
      ((tensorRight X).mapHomologicalComplex _).obj K :=
  (FoamCat.mapBifunctorSingleIso (curriedTensor (ModuleCat.{u} A)) X K).symm ≪≫
    (NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight X) _).app K

/-- A K-flat resolution tensored with a projective resolution computes the tensor product with the
resolved module. -/
theorem quasiIso_leftMap_π' (P : ProjectiveResolution M) (Q : ProjectiveResolution N) :
    QuasiIso (leftMap (curriedTensor (ModuleCat.{u} A)) Q.cochainComplex P.π') :=
  (isKFlat_of_isKProjective Q.cochainComplex).quasiIso_tensor P.π'

/-- **Balance.** Tensoring a flat resolution of `M` with `N` and a flat resolution of `N` with `M`
give the same cohomology. -/
theorem nonempty_homology_tensorRight_balance {F G : CochainComplex (ModuleCat.{u} A) ℤ}
    [F.IsStrictlyLE 0] [G.IsStrictlyLE 0] (hF : ∀ n, Module.Flat A (F.X n))
    (hG : ∀ n, Module.Flat A (G.X n)) (π : F ⟶ (single _ (ComplexShape.up ℤ) 0).obj M)
    [QuasiIso π] (ρ : G ⟶ (single _ (ComplexShape.up ℤ) 0).obj N) [QuasiIso ρ] (n : ℤ) :
    Nonempty ((((tensorRight N).mapHomologicalComplex _).obj F).homology n ≅
      (((tensorRight M).mapHomologicalComplex _).obj G).homology n) := by
  let P := projectiveResolution M
  let Q := projectiveResolution N
  let T := curriedTensor (ModuleCat.{u} A)
  have hM := quasiIso_leftMap_π' P Q
  have hN := quasiIso_leftMap_π' Q P
  let eM := isoOfQuasiIsoAt (leftMap T Q.cochainComplex P.π') n ≪≫
    (homologyFunctor _ _ n).mapIso (tensorObjSingleIso M Q.cochainComplex)
  let eN := isoOfQuasiIsoAt (leftMap T P.cochainComplex Q.π') n ≪≫
    (homologyFunctor _ _ n).mapIso (tensorObjSingleIso N P.cochainComplex)
  let π₁ : P.cochainComplex ⟶ (single _ (ComplexShape.up ℤ) 0).obj M := P.π'
  let ρ₁ : Q.cochainComplex ⟶ (single _ (ComplexShape.up ℤ) 0).obj N := Q.π'
  have : QuasiIso π₁ := inferInstanceAs (QuasiIso P.π')
  have : QuasiIso ρ₁ := inferInstanceAs (QuasiIso Q.π')
  obtain ⟨a⟩ := nonempty_homology_tensorRight_iso π hF (flat_cochainComplex P) π₁ N n
  obtain ⟨b⟩ := nonempty_homology_tensorRight_iso ρ hG (flat_cochainComplex Q) ρ₁ M n
  exact ⟨a ≪≫ eN.symm ≪≫
    (homologyFunctor _ _ n).mapIso (tensorSwapIso Q.cochainComplex P.cochainComplex) ≪≫
      eM ≪≫ b.symm⟩

end CochainComplex
