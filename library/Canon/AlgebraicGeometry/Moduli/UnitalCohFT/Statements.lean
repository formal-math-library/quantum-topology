/-
Teleman's classification of semisimple cohomological field theories: statements.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT

/-!
# Teleman's classification of semisimple cohomological field theories

Throughout, `M` ranges over the intersection data of the Deligne–Mumford spaces `M̄_{g,n}`, the
space `V` is a finite-dimensional complex vector space and a theory carries its pairing `η` and
its flat unit `1`.  Each statement also asserts that the Deligne–Mumford spaces form such data.
-/

namespace UnitalCohFT

open ModuliIntersectionData

/-- **Teleman's reconstruction theorem.**  A semisimple cohomological field theory `Ω` with flat
unit on the Deligne–Mumford spaces is `R(Tω)` for an `R`-matrix `R`, where `ω` is its degree-zero
part and `T(z) = z(1 - R⁻¹(z)1)`.

Catalogue: qt-thm-w-teleman-s-reconstruction-of-semisimple-cohfts-fr
First proved or stated (we believe): Teleman (2012), The structure of 2D semi-simple field theories. -/
theorem exists_rMatrix_of_isSemisimple :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
        F.IsSemisimple → ∃ (R : RMatrix F.pairing)
            (Θ : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          M.IsTranslation (R.translationCoeff F.unit)
              (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
            M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) :=
  sorry

/-- **Uniqueness of the `R`-matrix.**  If a semisimple cohomological field theory `Ω` with flat
unit and even classes equals `R(T_R ω)` and `R'(T_{R'} ω)` for `R`-matrices `R` and `R'`, where
`ω` is its degree-zero part and `T_R(z) = z(1 - R⁻¹(z)1)`, then `R = R'`.

Catalogue: qt-thm-w-uniqueness-of-the-r-matrix-in-teleman-s-classifi
First proved or stated (we believe): Teleman (2012), The structure of 2D semi-simple field theories. -/
theorem rMatrix_unique_of_isSemisimple :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
        F.IsSemisimple → F.IsEven → ∀ (R R' : RMatrix F.pairing)
          (Θ Θ' : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ →
          M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) →
          M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ' →
          M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(F.omega g n)) → R = R' :=
  sorry

/-- **Givental's conjecture.**  Two cohomological field theories with flat unit and even classes
on the same `(V, η, 1)`, homogeneous for the same grading with operator `μ`, weight `δ` and
vector `r`, of which one is semisimple and which agree in genus zero, agree in every genus.

Catalogue: qt-thm-w-givental-s-conjecture-a-homogeneous-semisimple-c
First proved or stated (we believe): Teleman (2012), The structure of 2D semi-simple field theories. -/
theorem omega_eq_of_isHomogeneous_of_genusZero_eq :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (F F' : UnitalCohFT M V) (grading : ℂ → Submodule ℂ V) (μ : Module.End ℂ V) (δ : ℂ) (r : V),
        F'.pairing = F.pairing → F'.unit = F.unit → IsGradingOperator grading μ →
        F.IsEven → F'.IsEven → F.IsHomogeneous μ δ r → F'.IsHomogeneous μ δ r →
        F.IsSemisimple → (∀ n, 3 ≤ n → F.omega 0 n = F'.omega 0 n) →
        ∀ g n, 2 < 2 * g + n → F.omega g n = F'.omega g n :=
  sorry

end UnitalCohFT
