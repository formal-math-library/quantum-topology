/-
Khovanov, Lee and Bar-Natan complexes as specialisations of the universal complex: statement.
-/
import Canon.Frobenius.BaseChange
import Canon.Khovanov.Homology
import Canon.Khovanov.Lee
import Canon.Khovanov.RankTwoComplex
import Canon.Khovanov.RankTwoFrobenius
import Canon.Khovanov.UniversalSystem
import Canon.Topology.Knot.Khovanov.CubeComplex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Specialisations of the universal complex

The complex of the system `F₅` over `ℤ[h, t]` goes under a change of rings to the complex of the
images of `h` and `t`; the values `(0, 0)`, `(0, 1)` and `(h, 0)` give the complexes of Khovanov,
Lee and Bar-Natan.
-/

open CategoryTheory DirectSum
open scoped TensorProduct ChangeOfRings

namespace KhovanovB

/-- **Khovanov, Lee and Bar-Natan complexes as specialisations of the universal complex.**  Let
`D` be an oriented diagram with its crossings in the order of their numbers, `σ` the signs
`Khovanov.CubeEdge.sign` of the edges of its cube, and `C(D; h, t)` the complex of
`A = S[X]/(X² - hX - t)`, the universal one being over `ℤ[h, t]`.  It is the total complex of the
cube of the tensor powers of `A`, with the maps `m` and `Δ` on its edges
(`Checks.TensorCube.nonempty_cubeComplex_iso`).  Then `σ` is a sign assignment, and:

1. for a homomorphism `φ : ℤ[h, t] → S` the base change of `F₅` is the system of `φ h`, `φ t`
   with `1 ⊗ X` going to `X`, and, for `σ` and for any other sign assignment, the extension of
   scalars of the universal complex is `C(D; φ h, φ t)`, with `1 ⊗` a generator going to that
   generator;
2. at `(0, 0)` over `ℤ` the differential is Khovanov's, and the cohomology of the base-changed
   complex in place `i` is `⊕_j H^{i,j}`;
3. at `(0, 1)` over `ℤ` and over `ℚ` the differential is Lee's, and the cohomology of the
   base-changed complex over `ℚ` in place `i` is Lee homology in degree `i`;
4. at `t = 0` over `ℤ[h]` the base-changed complex is Bar-Natan's `C(D; h, 0)`, and setting
   `h = 1` in it, over `ℤ` or `ℤ/2`, gives `C(D; 1, 0)`.

Catalogue: qt-thm-w-khovanov-lee-and-bar-natan-complexes-as-speciali

First proved or stated (we believe): Khovanov (2006), Link homology and Frobenius extensions.
See more: lawson-lipshitz-sarkar-burnside p.80

Convention: a tensor power of `A` is given by its basis of labellings of the circles; in `ℤ[h, t]` the variable `0` is `h` and `1` is `t`; rings lie in `Type`; Bar-Natan's complex is by definition the one of `(h, 0)`, and its homology the homology of that complex; quantum gradings are left out. -/
theorem nonempty_extendScalars_rankTwoComplex_iso (D : Diagram.PD) (o : D.Orientation) :
    ∃ hσ : IsSignAssignment D fun (s : Fin D.numCrossings → Bool) (c : Fin D.numCrossings) =>
        ((Khovanov.CubeEdge.ofTail s c).sign : ℤ),
      let σ : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ :=
        fun s c => ((Khovanov.CubeEdge.ofTail s c).sign : ℤ)
      let C := rankTwoComplex (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) D o σ
        hσ
      (∀ (S : Type) [CommRing S] (φ : MvPolynomial (Fin 2) ℤ →+* S),
        (letI := φ.toAlgebra
         ∃ e : universalRankTwo.toSystem.baseChange φ ≅
            rankTwoFrobenius (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)),
          e.hom ((1 : S) ⊗ₜ[MvPolynomial (Fin 2) ℤ]
            (QuadraticAlgebra.omega : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1)
              (MvPolynomial.X 0))) =
            (QuadraticAlgebra.omega :
              QuadraticAlgebra S (φ (MvPolynomial.X 1)) (φ (MvPolynomial.X 0)))) ∧
        ∀ (σ' : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ)
            (hσ' : IsSignAssignment D σ'),
          ∃ e : ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (rankTwoComplex (MvPolynomial.X 0) (MvPolynomial.X 1) D o σ' hσ') ≅
              rankTwoComplex (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) D o σ' hσ',
            ∀ (i : ℤ) (x : {x : EnhancedState D //
                (Khovanov.cubeHeight (X := Fin D.numCrossings) x.state : ℤ) = i +
                  (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}),
              (e.hom.f i).hom ((1 : S) ⊗ₜ[MvPolynomial (Fin 2) ℤ, φ]
                (fun v => if v = x then 1 else 0 : {x : EnhancedState D //
                  (Khovanov.cubeHeight (X := Fin D.numCrossings) x.state : ℤ) = i +
                    (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card} →
                      MvPolynomial (Fin 2) ℤ)) =
                fun v => if v = x then 1 else 0) ∧
      ((∀ x y, rankTwoIncidence (0 : ℤ) 0 D σ hσ x y = differential ℤ D (Pi.single x 1) y) ∧
        ∀ φ : MvPolynomial (Fin 2) ℤ →+* ℤ, φ (MvPolynomial.X 0) = 0 →
          φ (MvPolynomial.X 1) = 0 → ∀ i,
            Nonempty ((((ModuleCat.extendScalars φ).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj C).homology i ≃ₗ[ℤ] ⨁ j : ℤ, homology ℤ D o i j)) ∧
      ((∀ x y, ((rankTwoIncidence (0 : ℤ) 1 D σ hσ x y : ℤ) : ℚ) =
            leeDifferential D (Pi.single x 1) y ∧
          rankTwoIncidence (0 : ℚ) 1 D σ hσ x y = leeDifferential D (Pi.single x 1) y) ∧
        ∀ φ : MvPolynomial (Fin 2) ℤ →+* ℚ, φ (MvPolynomial.X 0) = 0 →
          φ (MvPolynomial.X 1) = 1 → ∀ i,
            Nonempty ((((ModuleCat.extendScalars φ).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj C).homology i ≃ₗ[ℚ] leeHomologyDegree D o i)) ∧
      ∀ φ : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ, φ (MvPolynomial.X 0) = Polynomial.X →
        φ (MvPolynomial.X 1) = 0 →
          Nonempty (((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj C ≅
            rankTwoComplex Polynomial.X 0 D o σ hσ) ∧
          Nonempty (((ModuleCat.extendScalars
            (Polynomial.evalRingHom (1 : ℤ))).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (rankTwoComplex Polynomial.X 0 D o σ hσ) ≅
              rankTwoComplex (1 : ℤ) 0 D o σ hσ) ∧
          Nonempty (((ModuleCat.extendScalars
            (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 2)) 1)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (rankTwoComplex Polynomial.X 0 D o σ hσ) ≅
                rankTwoComplex (1 : ZMod 2) 0 D o σ hσ) :=
  sorry

end KhovanovB
