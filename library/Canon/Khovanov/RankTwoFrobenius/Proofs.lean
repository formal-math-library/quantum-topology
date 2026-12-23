/-
Universality of Khovanov's rank two Frobenius system: proof.
-/
import Canon.Khovanov.RankTwoFrobenius.Statements
import Canon.Lemmas.Frobenius.QuadraticBaseChange
import Canon.Lemmas.Frobenius.RankTwoExistence

/-!
# Proof of the universality of `F₅`

A splitting element `X` of a free algebra of rank two satisfies `X² = h X + t`, which gives the
homomorphism from `ℤ[h, t]`; nondegeneracy of the functional gives the unit of the twist; and a
Frobenius structure is determined by its counit.
-/

open scoped TensorProduct

open CategoryTheory Coalgebra

namespace KhovanovB

universe u v

/-- **Universality of Khovanov's rank two Frobenius system `F₅`.**

Route: the source passes through its system `F₄`: it reads `h`, `t` and the values of `ε` off a
splitting element and twists by an explicit unit.  Here `F₄` is left out: a basis is moved to
one of the form `1`, `X` and the unit is the element that represents the coordinate of `X`
(`RankTwoFrobenius.exists_algEquiv_twist`); the algebra is then a base change along
`h ↦ h'`, `t ↦ t'` (`RankTwoFrobenius.exists_baseChange_twist`).  The comultiplication exists by
the dual basis of `ε` and is unique (`FrobeniusAlgebra.existsUnique_comul_of_bijective`), so an
isomorphism of algebras that respects the counit is one of Frobenius algebras
(`FrobeniusAlgebra.exists_bialgHom_of_algEquiv`). -/
theorem exists_baseChange_twist_universalRankTwo_proved (R : Type u) [CommRing R] :
    (∀ (A : Type v) [CommRing A] [Algebra R A] (ε : A →ₗ[R] R),
      Nonempty (Module.Basis (Fin 2) R A) →
      Function.Bijective (fun a : A => ε ∘ₗ LinearMap.mulLeft R a) →
        (∃! Δ : A →ₗ[R] A ⊗[R] A, ∃ C : Coalgebra R A,
          C.comul = Δ ∧ C.counit = ε ∧ @FrobeniusAlgebra R A _ _ _ C) ∧
        ∃ ψ : MvPolynomial (Fin 2) ℤ →+* R,
          letI := ψ.toAlgebra
          ∃ φ : R ⊗[MvPolynomial (Fin 2) ℤ]
              QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 0)
                ≃ₐ[R] A,
            ∃ y : Aˣ, ∀ a : A,
              ε a = TensorProduct.AlgebraTensorModule.rid (MvPolynomial (Fin 2) ℤ) R R
                ((rankTwoCounit (MvPolynomial.X 0) (MvPolynomial.X 1)).baseChange R
                  (φ.symm (y * a)))) ∧
    ∀ F : CommFrobAlgCat.{u, u} R, Nonempty (Module.Basis (Fin 2) R F.carrier) →
      ∃ (ψ : MvPolynomial (Fin 2) ℤ →+* R)
        (y : (universalRankTwo.toSystem.baseChange ψ).carrierˣ),
        Nonempty
          (F ≅
            (universalRankTwo.toSystem.baseChange ψ).twist y) := by
  have hU : ∀ h' t' : R, ∃ ψ : MvPolynomial (Fin 2) ℤ →+* R,
      ψ universalH = h' ∧ ψ universalT = t' :=
    fun h' t' => ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) ![h', t'], by simp, by simp⟩
  refine ⟨fun A _ _ ε hb hε => ?_, fun F hF => ?_⟩
  · obtain ⟨b⟩ := hb
    exact ⟨FrobeniusAlgebra.existsUnique_comul_of_bijective b ε hε,
      RankTwoFrobenius.exists_baseChange_twist universalH universalT hU ⟨b⟩ ε hε⟩
  · obtain ⟨ψ, φ, y, hy⟩ := RankTwoFrobenius.exists_baseChange_twist universalH universalT hU hF
      (counit : F.carrier →ₗ[R] R) FrobeniusAlgebra.bijective_counit_mulLeft
    let := ψ.toAlgebra
    let y' : (universalRankTwo.toSystem.baseChange ψ).carrierˣ :=
      Units.map φ.symm.toAlgHom.toRingHom.toMonoidHom y
    refine ⟨ψ, y', ?_⟩
    let e :
        ((universalRankTwo.toSystem.baseChange ψ).twist y').carrier
          ≃ₐ[R]
        F.carrier := φ
    have h : ∀ a, (counit (e a) : R) = counit a := by
      intro (a : R ⊗[MvPolynomial (Fin 2) ℤ]
        QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH)
      show (counit (φ a) : R) =
        counit (R := R)
          (A := (universalRankTwo.toSystem.baseChange ψ).carrier)
          (φ.symm y * a)
      rw [hy, map_mul, φ.symm_apply_apply]
      generalize φ.symm y * a = x
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
      | tmul s z =>
        show (QuadraticAlgebra.imₗ _ _ z : MvPolynomial (Fin 2) ℤ) • s = _
        rfl
      | add x z hx hz => rw [map_add, map_add, hx, hz]; exact (map_add _ x z).symm
    obtain ⟨f, -⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv e h
    obtain ⟨g, hgf, hfg⟩ := FrobeniusAlgebra.exists_bialgHom_inverse f
    exact ⟨{ hom := g, inv := f, hom_inv_id := hfg, inv_hom_id := hgf }⟩

end KhovanovB
