/-
The universal rank two Frobenius system as `U(2)`-equivariant cohomology of the projective line.
-/
import Canon.Khovanov.RankTwoComplex
import Canon.Khovanov.RankTwoFrobenius
import Canon.Khovanov.RankTwoGrading
import Canon.Khovanov.UniversalFrobenius.Equivariant.LinkHomology
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# The universal rank two system is equivariant cohomology

The universal rank two Frobenius system is the `U(2)`-equivariant cohomology of the projective
line over that of a point.
-/

open AlgebraicTopology MulAction DirectSum Diagram CategoryTheory
open scoped LinearAlgebra.Projectivization QuadraticAlgebra

namespace KhovanovB

/-- Khovanov's identification of the universal rank two Frobenius system `(R, A, ε)` with the
`U(2)`-equivariant cohomology of a point and of `ℂP^1`.  The Chern classes `c₁`, `c₂` of the
defining representation, the first Chern class `q` of the quotient of `ℂ^2` by the tautological
line and the integration `π!` along the fibre exist and are unique, and there are isomorphisms of
graded rings `φ : R ≃ H^*(BU(2))` and `ψ : A ≃ H^*_{U(2)}(ℂP^1)` with `φ h = c₁`, `φ t = -c₂`,
`ψ X = q`, which carry the inclusion of `R` in `A` to the pull-back and `ε` to `π!`.  So the
equivariant system `(H^*(BU(2)), H^*_{U(2)}(ℂP^1), π!)` is, with its comultiplication, the rank two
system of `φ h`, `φ t`, and the link homology of `(R, A, ε)` agrees, with the
bidegrees, with that of the equivariant system, and so with the one that is built from any other
presentation of it: by a class `u` of degree `2` with `π! u = 1` and `u² = π^* t' + π^* h' u`, for
the grading by the degrees of cohomology.
Moreover `A` is the graded ring `H^*(BU(1) × BU(1))`, and it is the polynomial ring on `X` and
`Y = h - X`, in which `R` is the ring of symmetric polynomials, with `h` and `-t` the elementary
ones; `BU(1)` is the base of Milnor's bundle of the circle.

Catalogue: qt-thm-w-the-universal-rank-two-frobenius-system-is-u-2-e
First proved or stated (we believe): Khovanov (2006), Link homology and Frobenius extensions. -/
theorem universalRankTwo_equivariantCohomology :
    let R := MvPolynomial (Fin 2) ℤ
    let A := QuadraticAlgebra R (MvPolynomial.X 1) (MvPolynomial.X 0)
    let B := MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)
    let E := borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))
    let T := MilnorJoin.Base Circle × MilnorJoin.Base Circle
    let HB := ⨁ n, singularCohomologyB ℤ B ℤ n
    let HE := ⨁ n, singularCohomologyB ℤ E ℤ n
    let π : HB →+* HE := equivariantPullback (ℙ ℂ (Fin 2 → ℂ))
    let F := HE →+ HB
    (∃! c : singularCohomologyB ℤ B ℤ 2 × singularCohomologyB ℤ B ℤ 4,
      IsUnitaryChernClasses c.1 c.2) ∧
    (∃! q, IsQuotientChernClass q) ∧ (∃! f : F, IsFibreIntegration f) ∧
    ∀ (c₁ : singularCohomologyB ℤ B ℤ 2) (c₂ : singularCohomologyB ℤ B ℤ 4) q (f : F),
      IsUnitaryChernClasses c₁ c₂ → IsQuotientChernClass q → IsFibreIntegration f →
      let ιB := DirectSum.of fun k => singularCohomologyB ℤ B ℤ k
      let ιE := DirectSum.of fun k => singularCohomologyB ℤ E ℤ k
      ∃ (φ : R ≃+* HB) (ψ : A ≃+* HE),
        φ (MvPolynomial.X 0) = ιB 2 c₁ ∧
        φ (MvPolynomial.X 1) = -ιB 4 c₂ ∧
        ψ ω = ιE 2 q ∧
        (∀ (n : ℕ) r, r ∈ universalGrading n ↔ ∃ y, φ r = ιB n y) ∧
        (∀ (n : ℕ) a, a ∈ (id (universalAlgebraGrading n) : Submodule ℤ A) ↔
            ∃ y, ψ a = ιE n y) ∧
        (∃ (χ : A ≃+* ⨁ n, singularCohomologyB ℤ T ℤ n) (P : R ≃+* A),
          (∀ (n : ℕ) a, a ∈ (id (universalAlgebraGrading n) : Submodule ℤ A) ↔
            ∃ y, χ a = DirectSum.of (fun k => singularCohomologyB ℤ T ℤ k) n y) ∧
          P (MvPolynomial.X 0) = ω ∧
          P (MvPolynomial.X 1) = algebraMap R A (MvPolynomial.X 0) - ω ∧
          P (MvPolynomial.esymm (Fin 2) ℤ 1) = algebraMap R A (MvPolynomial.X 0) ∧
          P (MvPolynomial.esymm (Fin 2) ℤ 2) = -algebraMap R A (MvPolynomial.X 1) ∧
          ∀ s, (MvPolynomial.IsSymmetric s) ↔ ∃ r, P s = algebraMap R A r) ∧
        (∀ r, ψ (algebraMap _ _ r) = π (φ r)) ∧
        (∀ a, f (ψ a) = φ (rankTwoCounit (MvPolynomial.X 0) (MvPolynomial.X 1) a)) ∧
        Nonempty (rankTwoFrobenius (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) ≅
          EquivariantFrobeniusSystem) ∧
        (∀ (u : HE) (h' t' : HB),
          (∃ y, u = ιE 2 y) → f u = 1 → u * u = π t' + π h' * u →
          ∀ (𝒢 : ℤ → Submodule ℤ HB) [GradedRing 𝒢],
            (∀ (n : ℕ) b, b ∈ 𝒢 n ↔ ∃ y, b = ιB n y) →
            ∃ (hh : h' ∈ 𝒢 2) (ht : t' ∈ 𝒢 4), ∀ (D : PD) (o : D.Orientation)
              (σ : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ)
              (hσ : IsSignAssignment D σ) (i : ℤ),
              ∃ η : (rankTwoComplex (MvPolynomial.X 0) (MvPolynomial.X 1) D o σ hσ).homology i ≃+
                  (rankTwoComplex h' t' D o σ hσ).homology i,
                (∀ r x, η (r • x) = φ r • η x) ∧
                  ∀ (hH : MvPolynomial.X 0 ∈ universalGrading 2)
                    (hT : MvPolynomial.X 1 ∈ universalGrading 4) (j : ℤ) x,
                    x ∈ rankTwoHomologyPart (MvPolynomial.X 0) (MvPolynomial.X 1) universalGrading
                        hH hT D o σ hσ i j ↔
                      η x ∈ rankTwoHomologyPart h' t' 𝒢 hh ht D o σ hσ i j) ∧
        ∀ (D : PD) (o : D.Orientation)
          (σ : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ)
          (hσ : IsSignAssignment D σ) (i : ℤ),
          ∃ η : (rankTwoComplex (MvPolynomial.X 0) (MvPolynomial.X 1) D o σ hσ).homology i ≃+
              EquivariantFrobeniusSystem.linkHomology D o σ hσ i,
            (∀ r x, η (r • x) = φ r • η x) ∧
              ∀ (hH : MvPolynomial.X 0 ∈ universalGrading 2)
                (hT : MvPolynomial.X 1 ∈ universalGrading 4) (j : ℤ) x,
                x ∈ rankTwoHomologyPart (MvPolynomial.X 0) (MvPolynomial.X 1) universalGrading
                    hH hT D o σ hσ i j ↔
                  η x ∈ EquivariantFrobeniusSystem.linkHomologyPart D o σ hσ i j := sorry

end KhovanovB
