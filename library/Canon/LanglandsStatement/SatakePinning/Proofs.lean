/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.SatakePinning.Statements
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.SatakePinning.Proofs.OfPackage
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.ConvolutionCohomology

/-!
# The geometric Satake equivalence with the pinned dual group, proved

Every pair of objects of the Satake category is read on the windows, so convolution makes the
category monoidal with monoidal cohomology, and the theorem follows from this package.

## Main results

* `LanglandsStatement.geometricSatake_pinning_proved`
-/

open SatakePackage

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsSatake

namespace LanglandsStatement

/-- **Geometric Satake with the pinned dual group.**

Route: the published proof quotes the computation of the principal nilpotent from hard Lefschetz for
the determinant line and that of the cohomology of the affine Grassmannian; the equivalence comes
from Tannakian duality and the weight functors, with semisimplicity from purity. Lattice models with
the adjoint representation exist by `LanglandsSatake.exists_isAdjointRepresentation_of_isReductive`,
and their inclusions have fundamental classes by
`LanglandsStatement.MatrixRealisation.exists_isFundamentalClass_ambientInclusion`. Here cohomology
is monoidal for convolution (`SatakePackage.SatakeTheory.exists_convolution_monoidal_cohomology`, from
readings of pairs of objects on a family of lattices over the line,
`SatakePackage.SatakeTheory.exists_windowReading`), and semisimplicity follows from the monoidal
structure (`SatakePackage.LanglandsSatake.isSemisimpleCategory_satakeCategory`). The weights and the
pinned equivalence are
`SatakePackage.LanglandsSatake.finite_and_finrank_weightFunctor_of_isSemisimpleCategory` and
`SatakePackage.LanglandsSatake.pinning_clauses`, the latter by Tannakian duality as in the source
(`SatakePackage.SatakeCategory.exists_representations_equivalence`). Instead of hard Lefschetz, the
cup with the determinant class of the adjoint representation is not zero on the lowest weights
(`SatakePackage.LanglandsSatake.exists_adjoint_cohomologyCupMap_ne_zero`), so it is regular
nilpotent; a primitive class of degree two acts by it
(`SatakePackage.LanglandsSatake.exists_primitive_principalNilpotent`). That the primitive classes
are the centraliser is shown by induction on the cocharacters whose lowest classes reach their
Schubert varieties (`SatakePackage.SatakeTheory.reachesSchubert_add_of_reachesSchubert`,
`SatakePackage.SatakeTheory.classes_of_step`), not from the equivariant cohomology. -/
theorem geometricSatake_pinning_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.Pinning k H X)
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ X)) (hdual : P.IsDual Pd) :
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
    let B := P.toBorelTorus
    ∃ (hc : ρ.CommutesWithCup γ (fun n => ρ.determinantClass j n))
      (M : MonoidalCategory (ρ.SatakeCategory B))
      (_ : SymmetricCategory (ρ.SatakeCategory B))
      (_ : (ρ.cohomology B γ).Braided)
      (wt : (ρ.cohomology B γ).Grading (X →+ ℤ)),
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory B),
        MonoidalLinear k (ρ.SatakeCategory B)) ∧
      ρ.IsConvolutionProduct B (fun A A' => A ⊗ A') ∧
      (∀ A l, wt.part A l = ρ.cohomologyWeightPart B γ A l) ∧ wt.IsMonoidal ∧
      let IsPair := IsPinnedEquivalence (ρ.cohomology B γ)
        (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom)
        (ρ.cohomologyCupMap B hc) Pd.torus Pd.principalNilpotent
      (∃ (S : FDComod k Hd ⥤ ρ.SatakeCategory B) (_ : S.Braided)
          (β : S ⋙ ρ.cohomology B γ ≅ FDComod.forgetModule),
        IsPair S β ∧
        (∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
          Simple V → Pd.IsHighestWeight V l →
            ρ.IsIntersectionCohomologySystem B l.toAddMonoidHom (S.obj V)) ∧
        (∃ x : SatakeTheory.LevelClasses ρ 2,
          SatakeTheory.IsPrimitiveClass ρ γ B x ∧
            SatakeTheory.IsActionOf ρ γ B x (ρ.cohomologyCupMap B hc) ∧
            SatakeTheory.IsLieAlgebraImage ρ γ B S β x Pd.principalNilpotent) ∧
        (∀ (a : ℕ), ∀ x ∈ SatakeTheory.grassmannianCohomology ρ γ a,
          ∃ η, SatakeTheory.IsActionOf ρ γ B x η) ∧
        (∀ (a : ℕ) (x : SatakeTheory.LevelClasses ρ a),
          SatakeTheory.IsPrimitiveClass ρ γ B x →
            ∃ ξ, SatakeTheory.IsLieAlgebraImage ρ γ B S β x ξ) ∧
        (∀ (s : Finset ℕ) (x : ∀ a, SatakeTheory.LevelClasses ρ a)
            (ξ : ℕ → HopfAlgebra.PointDerivation k Hd),
          (∀ a ∈ s, SatakeTheory.IsPrimitiveClass ρ γ B (x a) ∧
            SatakeTheory.IsLieAlgebraImage ρ γ B S β (x a) (ξ a)) →
          ∑ a ∈ s, ξ a = 0 → ∀ a ∈ s, x a = 0) ∧
        ∀ ζ : HopfAlgebra.PointDerivation k Hd, ⁅ζ, Pd.principalNilpotent⁆ = 0 ↔
          ∃ (s : Finset ℕ) (x : ∀ a, SatakeTheory.LevelClasses ρ a)
            (ξ : ℕ → HopfAlgebra.PointDerivation k Hd),
            (∀ a ∈ s, SatakeTheory.IsPrimitiveClass ρ γ B (x a) ∧
              SatakeTheory.IsLieAlgebraImage ρ γ B S β (x a) (ξ a)) ∧
            ζ = ∑ a ∈ s, ξ a) ∧
      ∀ (S S' : FDComod k Hd ⥤ ρ.SatakeCategory B) [S.Braided] [S'.Braided]
        (β : S ⋙ ρ.cohomology B γ ≅ FDComod.forgetModule)
        (β' : S' ⋙ ρ.cohomology B γ ≅ FDComod.forgetModule),
        IsPair S β → IsPair S' β' →
          ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧
            Functor.whiskerRight θ.hom (ρ.cohomology B γ) ≫ β'.hom = β.hom :=
  satakePinning_of_monoidal hG P hGd Pd hdual fun ρ _ _ _ γ hγ =>
    SatakeTheory.exists_convolution_monoidal_cohomology hG P.toBorelTorus ρ γ hγ

end LanglandsStatement

end
