/-
Universality of Khovanov's rank two Frobenius system: statement.
-/
import Canon.Frobenius.BaseChange
import Canon.Frobenius.Twist
import Canon.Khovanov.UniversalSystem

/-!
# Universality of the rank two Frobenius system

Every rank two Frobenius system is a twist of a base change of the system `F₅` over `ℤ[h, t]`.
A system is given by an algebra `A` over `R`, free on two elements, and a nondegenerate functional
`ε`, which determines the comultiplication, or by a commutative Frobenius algebra.
-/

open scoped TensorProduct

open CategoryTheory

namespace KhovanovB

universe u v

/-- **Universality of Khovanov's rank two Frobenius system `F₅`.**  Let `U = ℤ[h, t]`, let
`A_U = U[X]/(X² - hX - t)` with `ε_U 1 = 0`, `ε_U X = 1`, and let `R` be a commutative ring.

1. For a commutative `R`-algebra `A`, free of rank two as a module, and a functional `ε` for which
   `a ↦ (b ↦ ε (a b))` is a bijection from `A` onto its dual there is exactly one
   comultiplication making `A` a Frobenius algebra with counit `ε`; and there are a homomorphism
   `ψ : U → R`, an isomorphism of `R`-algebras `φ : R ⊗ A_U → A` and a unit `y` of `A` with
   `ε a = (id ⊗ ε_U) (φ⁻¹ (y a))`.
2. Every commutative Frobenius algebra over `R` that is free of rank two as a module is
   isomorphic, as a Frobenius algebra, to a twist of a base change of `F₅`.

Catalogue: qt-thm-w-universality-of-khovanov-s-rank-two-frobenius-sy

First proved or stated (we believe): Khovanov (2006), Link homology and Frobenius extensions.
See more: khovanov-link-homology-frobenius p.4

Convention: `h` is the variable `0` and `t` the variable `1`; rank two is read as free of rank two; in the second part the unit is taken in the base change, that is, carried along `φ`, and the algebra lies in the universe of `R`. -/
theorem exists_baseChange_twist_universalRankTwo (R : Type u) [CommRing R] :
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
          (F ≅ (universalRankTwo.toSystem.baseChange ψ).twist y) :=
  sorry

end KhovanovB
