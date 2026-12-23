/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.SatakeFibreFunctor.Statements
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.SatakeFibreFunctor.Proofs.OfPackage
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.ConvolutionCohomology

/-!
# Cohomology is a symmetric monoidal fibre functor, proved

Every pair of objects of the Satake category is read on the windows, so convolution makes the
category monoidal with monoidal cohomology, and the theorem follows from this package.

## Main results

* `LanglandsStatement.satake_fibre_functor_proved`
-/

open SatakePackage

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsSatake

namespace LanglandsStatement

/-- **Cohomology is a symmetric monoidal fibre functor.**

Route: as in the published proof, cohomology is monoidal and respects the exchange of the factors
because a pair of objects spreads out over the line, where the two factors move apart. There the
spread lives on the Beilinson–Drinfeld Grassmannian, here on a family of lattices
(`SatakePackage.SatakeTheory.exists_windowReading`,
`SatakePackage.SatakeTheory.exists_convolution_monoidal_cohomology`). There semisimplicity is a
consequence of purity and parity, and makes cohomology exact and faithful. Here cohomology is exact
and faithful by its splitting into weights (`SatakePackage.LanglandsSatake.exact_cohomology`,
`SatakePackage.LanglandsSatake.faithful_cohomology`), and semisimplicity comes from the weights and
the cups with the determinant classes (`SatakePackage.LanglandsSatake.fibreFunctor_clauses`). Then,
as there, the symmetry exists and is unique since cohomology is faithful
(`CategoryTheory.FibreFunctor.existsUnique_symmetric_braiding`), and as the objects whose cohomology
is a line have inverses (`SatakePackage.LanglandsSatake.exists_tensor_inverse_of_faithful`), the
category is neutral Tannakian by the criterion of Deligne and Milne
(`CategoryTheory.FibreFunctor.isNeutralTannakian_of_invertible_lines`). -/
theorem satake_fibre_functor_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) :
    (∃ (ρ : MatrixRealisation k H) (j : Fin ρ.count), ρ.IsAdjointRepresentation j) ∧
    ∀ (ρ : MatrixRealisation k H) (j : Fin ρ.count), ρ.IsAdjointRepresentation j →
    letI := fun n =>
      SheafOfModules.hasExt.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))
    ∃ (_ : ∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k)))
      (_ : ∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))),
    (∀ n, ∃ (e : ℕ) (γ : Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) e),
      IsFundamentalClass γ) ∧
    ∀ (d : ℕ → ℕ) (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n)),
      (∀ n, IsFundamentalClass (γ n)) →
    ∃ (_ : HasFiniteProducts (ρ.SatakeCategory P)) (_ : HasKernels (ρ.SatakeCategory P))
      (_ : HasCokernels (ρ.SatakeCategory P)) (_ : IsNormalMonoCategory (ρ.SatakeCategory P))
      (_ : IsNormalEpiCategory (ρ.SatakeCategory P)),
    letI : Abelian (ρ.SatakeCategory P) := {}
    (∀ l, P.IsDominant l → ∃ A, ρ.IsIntersectionCohomologySystem P l A) ∧
    (∀ A, ρ.IsSumOfIntersectionCohomology P A) ∧
    (∀ (n : ℕ) (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))),
      ρ.IsSatakeModule P n A → ∀ l : X →+ ℤ,
        Function.Bijective ((ρ.weightFunctorToClosure P n l).app A).hom ∧
          Set.BijOn ((deRhamRestriction (ρ.latticeAmbient n k)
            (ρ.isClosed_semiInfiniteClosure P n l) (l P.twoRho)).app A).hom
            (ρ.weightSubspace P n l A) Set.univ) ∧
    (ρ.cohomology P γ).Faithful ∧ PreservesFiniteLimits (ρ.cohomology P γ) ∧
    PreservesFiniteColimits (ρ.cohomology P γ) ∧
    ∃ (M : MonoidalCategory (ρ.SatakeCategory P))
      (hc : ρ.CommutesWithCup γ (fun n => ρ.determinantClass j n))
      (wt : (ρ.cohomology P γ).Grading (X →+ ℤ)),
      (∀ A l, wt.part A l = ρ.cohomologyWeightPart P γ A l) ∧
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P), MonoidalLinear k (ρ.SatakeCategory P)) ∧
      ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      ∃ μ : (ρ.cohomology P γ).Monoidal,
        (ρ.cohomologyGrading P γ).IsMonoidal ∧ wt.IsMonoidal ∧
        (ρ.cohomology P γ).IsMonoidalDerivation (ρ.cohomologyCupMap P hc) ∧
        ∃ (S : SymmetricCategory (ρ.SatakeCategory P))
          (hS : ∀ A B : ρ.SatakeCategory P,
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map (β_ A B).hom =
              (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
                Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A),
          (∀ S' : SymmetricCategory (ρ.SatakeCategory P),
            (letI := S'; ∀ A B : ρ.SatakeCategory P,
              Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map (β_ A B).hom =
                (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
                  Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) → S' = S) ∧
          letI : (ρ.cohomology P γ).Braided := { μ with braided := hS }
          Functor.IsNeutralTannakian k (ρ.cohomology P γ) := by
  refine satakeFibreFunctor_of_monoidal hG P fun ρ _ _ d γ hγ => ?_
  obtain ⟨M, hlin, hconv, μ, hdeg, hwt, hcup, hswap, -⟩ :=
    SatakeTheory.exists_convolution_monoidal_cohomology hG P ρ γ hγ
  exact ⟨M, hlin, hconv, μ, hdeg, hwt, hcup, hswap⟩

end LanglandsStatement

end
