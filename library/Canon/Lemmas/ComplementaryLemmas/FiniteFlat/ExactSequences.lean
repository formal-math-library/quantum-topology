import Canon.AlgebraicGeometry.Spectral.FiniteFlat.Exact
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.GroupHomomorphisms
import Canon.Lemmas.ComplementaryLemmas.GroupAlgebra.Exact
import Canon.Lemmas.ComplementaryLemmas.GroupAlgebra.Free
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.FlatQuotients
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.GroupFunctors

/-!
# Projective spectra and pullback squares
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry.Spectral AlgebraicGeometry
open ComplementaryLemmas.GroupQuotients ComplementaryLemmas.NerveGroupFunctors ComplementaryLemmas.NerveInclusions
open ComplementaryLemmas.NerveMonoids ComplementaryLemmas.SpecialFunctor MonoidalCategory
open CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.FiniteFlat

section Kernel

variable (P : Operad.EInfinityPair.{u}) {R : CommRingCat.{u}} {G₁ G G₂ : Over (Spec R)} [GrpObj G₁]
  [IsCommMonObj G₁] [GrpObj G] [IsCommMonObj G] [GrpObj G₂] [IsCommMonObj G₂]
  (h₁ : projectiveSpectra R G₁) (hG : projectiveSpectra R G) (h₂ : projectiveSpectra R G₂)

/-- The trivial group scheme is finite flat. -/
theorem projectiveSpectra_unit : projectiveSpectra R (𝟙_ (Over (Spec R))) :=
  (projectiveSpectra R).prop_of_isTerminal _ isTerminalTensorUnit

variable {i : G₁ ⟶ G} {p : G ⟶ G₂} [IsMonHom i] [IsMonHom p]

end Kernel

section Diagonalizable

variable (P : Operad.EInfinityPair.{u}) (R : CommRingCat.{u}) {K M N : Type u} [CommGroup K]
  [CommGroup M] [CommGroup N] {ψ : K →* M} {φ : M →* N}

/-- The kernel of a map of diagonalizable group schemes. -/
theorem isPullback_specHom (hφ : Function.Surjective φ) (h : Function.MulExact ψ φ) :
    IsPullback (specHom (R := R) (A := .of (MonoidAlgebra R M)) (B := .of (MonoidAlgebra R N))
        (MonoidAlgebra.mapDomainBialgHom R φ)) (toUnit _)
      (specHom (R := R) (A := .of (MonoidAlgebra R K)) (B := .of (MonoidAlgebra R M))
        (MonoidAlgebra.mapDomainBialgHom R ψ)) η := by
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (GroupAlgebra.isPushout_of_mulExact (R := R) hφ h)
  exact IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext h.w) h

end Diagonalizable

end ComplementaryLemmas.FiniteFlat
