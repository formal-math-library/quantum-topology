/-
Proof that the universal rank two Frobenius system is equivariant cohomology.
-/
import Canon.Khovanov.UniversalFrobenius.Equivariant.Statements
import Canon.Lemmas.FurtherTheory.FibreIntegration.SystemComparison
import Canon.Lemmas.FurtherTheory.FibreIntegration.UnitaryRingIso
import Canon.Lemmas.Khovanov.Equivariant.PointRing
import Canon.Lemmas.Khovanov.Equivariant.ProjectiveLine
import Canon.Lemmas.Khovanov.Equivariant.SymmetricPolynomials
import Canon.Lemmas.Khovanov.Equivariant.TorusQuotient

/-!
# The universal rank two system is equivariant cohomology: proof

`H^*(BU(2)) = ℤ[c₁, c₂]` and `H^*_{U(2)}(ℂP^1) = ℤ[c₁, q]` with `c₂ = (c₁ - q) q`, so the second
ring is free over the first on `1` and `q`; integration along the fibre is the coefficient of `q`.

## Main results

* `KhovanovB.universalRankTwo_equivariantCohomology_proved`.
-/

open AlgebraicTopology MulAction DirectSum Diagram CategoryTheory FurtherTheory
open scoped LinearAlgebra.Projectivization QuadraticAlgebra

namespace KhovanovB

/-- **The universal rank two Frobenius system is the `U(2)`-equivariant cohomology of the
projective line over that of a point.**

Route: the ring `R_5`, the cohomology of `BU(2)` as polynomials in the two Chern classes, is
`KhovanovB.bijective_evenEval_chern`, from the punctured plane
(`KhovanovB.bijective_aeval_detEuler`). The ring `A_5`, the cohomology of the projective bundle as
polynomials in `c₁` and the class `q` of the quotient, with `c₂ = (c₁ - q) q`, is
`KhovanovB.bijective_evenEval_projectiveLine` with
`KhovanovB.map_borelProjection_chernTwo_eq_cup`. The total space is `BU(1) × BU(1)` up to homotopy
by `KhovanovB.nonempty_homotopyEquiv_borelSpace_torus`, and `R_5` the symmetric polynomials in
`A_5` by `KhovanovB.exists_polynomial_ringEquiv_universal`. The graded ring isomorphisms are
`FurtherTheory.exists_equivariant_ringEquiv`, and integration along the fibre, the coefficient of
`q`, is `FurtherTheory.existsUnique_isFibreIntegration`. The comultiplication is that of the rank
two system, as the counit determines it (`FurtherTheory.exists_rankTwoFrobenius_iso`). The link
homology is carried over by `FurtherTheory.exists_linkHomologyEquiv`, and to other presentations by
`FurtherTheory.exists_presentationEquiv`.

Departures: the source quotes the two rings from the Grassmannian of planes and from
`BU(1) × BU(1)`; here both come from Gysin sequences, of the defining representation and of the
quotient line bundle, and the ring of `BU(1) × BU(1)` is deduced from them. -/
theorem universalRankTwo_equivariantCohomology_proved :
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
                  η x ∈ EquivariantFrobeniusSystem.linkHomologyPart D o σ hσ i j := by
  intro R A B E T HB HE π F
  have hB := bijective_evenEval_chern bijective_aeval_detEuler
  have hP := bijective_evenEval_projectiveLine
  have hrel := map_borelProjection_chernTwo_eq_cup
  have hQ : IsQuotientChernClass quotientEuler := (isQuotientChernClass_iff _).2 rfl
  refine ⟨⟨(chernOne, chernTwo), (isUnitaryChernClasses_iff _ _).2 ⟨rfl, rfl⟩, fun c hc => ?_⟩,
    ⟨quotientEuler, hQ, fun q hq => (isQuotientChernClass_iff q).1 hq⟩,
    existsUnique_isFibreIntegration hQ,
    fun c₁ c₂ q f hc hq hf => ?_⟩
  · obtain ⟨h₁, h₂⟩ := (isUnitaryChernClasses_iff _ _).1 hc
    exact Prod.ext h₁ h₂
  obtain ⟨rfl, rfl⟩ := (isUnitaryChernClasses_iff _ _).1 hc
  obtain rfl := (isQuotientChernClass_iff q).1 hq
  intro ιB ιE
  obtain ⟨φ, ψ, h₀, h₁, h₂, hφ, hψ, hπ, hε⟩ := exists_equivariant_ringEquiv hB hP hrel
  obtain ⟨g⟩ := nonempty_homotopyEquiv_borelSpace_torus
  obtain ⟨P, hPsym⟩ := exists_polynomial_ringEquiv_universal
  let M := singularCohomologyRingMap ℤ g.invFun
  have hM : ∀ w, singularCohomologyRingMap ℤ g.toFun (M w) = w := fun w => by
    rw [singularCohomologyRingMap_map,
      singularCohomologyRingMap_eq_of_homotopic ℤ g.left_inv, singularCohomologyRingMap_id]
    rfl
  let χ : A ≃+* ⨁ n, singularCohomologyB ℤ T ℤ n := ψ.trans
    (RingEquiv.ofBijective M.toRingHom (singularCohomologyRingMap_bijective ℤ g.symm))
  have hχ : ∀ (n : ℕ) a, a ∈ (id (universalAlgebraGrading n) : Submodule ℤ A) ↔
      ∃ y, χ a = DirectSum.of (fun k => singularCohomologyB ℤ T ℤ k) n y := fun n a => by
    refine (hψ n a).trans ⟨fun ⟨y, hy⟩ => ⟨singularCohomologyB.map ℤ ℤ n g.invFun y,
      (congrArg M hy).trans (singularCohomologyRingMap_of ℤ g.invFun n y)⟩,
      fun ⟨y, hy⟩ => ⟨singularCohomologyB.map ℤ ℤ n g.toFun y, ?_⟩⟩
    exact (hM (ψ a)).symm.trans ((congrArg (singularCohomologyRingMap ℤ g.toFun) hy).trans
      (singularCohomologyRingMap_of ℤ g.toFun n y))
  obtain ⟨e₀, e₁⟩ := map_parameters φ ψ hπ
    (h₂.trans EquivariantFrobeniusSystem.X_eq.symm)
  refine ⟨φ, ψ, h₀, h₁, h₂, hφ, hψ, ⟨χ, P, hχ, hPsym⟩, hπ, hε f hQ hf,
    ?_, fun u h' t' hu hfu hrel 𝒢 _ h𝒢 => ?_, fun D o σ hσ i => ?_⟩
  · rw [e₀, e₁]
    exact ⟨exists_rankTwoFrobenius_iso.choose⟩
  · exact exists_presentationEquiv φ ψ hφ hψ hπ (hε f hQ hf)
      ((hφ 2 _).2 ⟨_, h₀⟩) ((hφ 4 _).2 ⟨_, h₁.trans (map_neg _ _).symm⟩) hu hfu hrel 𝒢 h𝒢
  exact exists_linkHomologyEquiv φ ψ hφ hπ
    (h₂.trans EquivariantFrobeniusSystem.X_eq.symm) D o σ hσ i

end KhovanovB
