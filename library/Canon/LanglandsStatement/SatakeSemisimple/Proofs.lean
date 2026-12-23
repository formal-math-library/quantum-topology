/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.SatakeSemisimple.Statements
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.SatakeSemisimple.Proofs.OfPackage
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.ConvolutionCohomology

/-!
# The Satake category is semisimple and closed under convolution, proved

Every pair of objects of the Satake category is read on the windows, so convolution makes the
category monoidal with monoidal cohomology, and the theorem follows from this package.

## Main results

* `LanglandsStatement.satakeCategory_semisimple_convolution_proved`
-/

open SatakePackage

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSatake

namespace LanglandsStatement

/-- **The Satake category is semisimple and closed under convolution.**

Route: the published proof gets semisimplicity from the purity of the stalks of the intersection
cohomology sheaves and the parity of the orbits. Here cohomology is monoidal for convolution
(`SatakePackage.SatakeTheory.exists_convolution_monoidal_cohomology`, from readings of pairs of
objects on a family of lattices over the line, `SatakePackage.SatakeTheory.exists_windowReading`),
weights add, and the cups with the determinant classes are derivations; by these a simple object on
the component of the unit is a direct summand of the endomorphism object of a simple one. As simple
objects have no self-extensions, all extensions split
(`SatakePackage.LanglandsSatake.isSemisimpleCategory_of_forall_monoidal`). Convolution is in degree
zero because its map is semismall (`HopfAlgebra.BorelTorus.isStratifiedSemismall_of_schubert`). The
published proof takes the simple objects from connected stabilisers of the orbits. Here the vector
fields of a unipotent group, which span the tangent directions of an orbit near `t^ν`, act
nilpotently on equivariant modules, so that by
`SatakePackage.LanglandsStatement.MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple`
a simple one is an intermediate extension. The objects `IC_μ` exist, are simple and differ by
`SatakePackage.LanglandsStatement.MatrixRealisation.exists_isIntersectionCohomologySystem`,
`SatakePackage.LanglandsStatement.MatrixRealisation.simple_intersectionCohomologySystem` and
`SatakePackage.LanglandsStatement.MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff`;
the unit is `IC_0` by `SatakePackage.LanglandsSatake.unit_isIntersectionCohomologySystem`. -/
theorem satakeCategory_semisimple_convolution_proved {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) :
    Nonempty (MatrixRealisation k H) ∧ ∀ ρ : MatrixRealisation k H,
      IsSemisimpleCategory (ρ.SatakeCategory P) ∧
      (∀ l, P.IsDominant l → ∃ A, ρ.IsIntersectionCohomologySystem P l A) ∧
      (∀ A : ρ.SatakeCategory P,
        Simple A ↔ ∃ l, P.IsDominant l ∧ ρ.IsIntersectionCohomologySystem P l A) ∧
      (∀ l m A B, P.IsDominant l → P.IsDominant m → ρ.IsIntersectionCohomologySystem P l A →
        ρ.IsIntersectionCohomologySystem P m B → (Nonempty (A ≅ B) ↔ l = m)) ∧
      (∀ A B : ρ.SatakeCategory P, ∃ n₀, ∀ N, n₀ ≤ N →
        letI := HasDerivedCategory.standard
          (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + N) k)))
        ∃ C : ρ.SatakeModule P (N + N), Nonempty
          (((LanglandsSatake.convolution ρ N (N + N)).obj (StableSystem.obj A.obj (N + N))).obj
              (StableSystem.obj B.obj N) ≅ (DerivedCategory.singleFunctor _ 0).obj C.obj)) ∧
      ∃ M : MonoidalCategory (ρ.SatakeCategory P),
        ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
        ρ.IsIntersectionCohomologySystem P 0 (𝟙_ (ρ.SatakeCategory P)) := by
  refine satakeSemisimple_of_monoidal hG P fun ρ _ _ d γ hγ => ?_
  obtain ⟨M, hlin, hconv, μ, hdeg, hwt, hcup, hswap, -⟩ :=
    SatakeTheory.exists_convolution_monoidal_cohomology hG P ρ γ hγ
  exact ⟨M, hlin, hconv, μ, hdeg, hwt, hcup, hswap⟩

end LanglandsStatement

end
