/-
Khovanov's rank two Frobenius systems as commutative Frobenius algebras.
-/
import Canon.Frobenius.Category
import Canon.Khovanov.RankTwo
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Module

/-!
# Rank two Frobenius systems as Frobenius algebras

The counit and the comultiplication of the algebra `A = R[X]/(X² - hX - t)` make it a commutative
Frobenius algebra.

## Main definitions

* `KhovanovB.rankTwoFrobenius h t`: the commutative Frobenius algebra.
* `KhovanovB.universalH`, `KhovanovB.universalT`: the variables of `ℤ[h, t]`, over which it is
  Khovanov's system `F₅`.
-/

open scoped TensorProduct QuadraticAlgebra

namespace KhovanovB

universe u

variable {R : Type u} [CommRing R] (h t : R)

/-- Two linear maps on `A` are equal when they agree at `1` and at `X`. -/
theorem rankTwo_linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : QuadraticAlgebra R t h →ₗ[R] M} (h₁ : f 1 = g 1) (h₂ : f ω = g ω) : f = g := by
  refine LinearMap.ext fun z => ?_
  have hz : z = z.re • 1 + z.im • ω := by ext <;> simp
  rw [hz, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h₁, h₂]

theorem rankTwoCounit_one : rankTwoCounit h t 1 = 0 := rfl

theorem rankTwoCounit_omega : rankTwoCounit h t ω = 1 := rfl

theorem rankTwoComul_one :
    rankTwoComul h t 1 = (1 : QuadraticAlgebra R t h) ⊗ₜ[R] ω +
      ω ⊗ₜ[R] (1 : QuadraticAlgebra R t h) -
      h • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h)) := by
  simp [rankTwoComul]

theorem rankTwoComul_omega :
    rankTwoComul h t ω = (ω : QuadraticAlgebra R t h) ⊗ₜ[R] ω +
      t • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h)) := by
  simp [rankTwoComul]

/-- The coalgebra of the counit and the comultiplication of the rank two algebra. -/
noncomputable abbrev rankTwoCoalgebra : Coalgebra R (QuadraticAlgebra R t h) where
  comul := rankTwoComul h t
  counit := rankTwoCounit h t
  coassoc := rankTwo_linearMap_ext h t
    (by
      simp [rankTwoComul_one, rankTwoComul_omega, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.smul_tmul']
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.add_tmul,
        TensorProduct.sub_tmul, map_smul, map_sub, map_add, TensorProduct.assoc_tmul]
      module)
    (by
      simp [rankTwoComul_one, rankTwoComul_omega, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.tmul_sub, TensorProduct.smul_tmul']
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.add_tmul,
        TensorProduct.sub_tmul, map_smul, map_sub, map_add, TensorProduct.assoc_tmul]
      module)
  rTensor_counit_comp_comul := rankTwo_linearMap_ext h t
    (by simp [rankTwoComul_one, rankTwoCounit_one, rankTwoCounit_omega, map_sub])
    (by simp [rankTwoComul_omega, rankTwoCounit_one, rankTwoCounit_omega])
  lTensor_counit_comp_comul := rankTwo_linearMap_ext h t
    (by simp [rankTwoComul_one, rankTwoCounit_one, rankTwoCounit_omega, map_sub])
    (by simp [rankTwoComul_omega, rankTwoCounit_one, rankTwoCounit_omega])

/-- The rank two algebra with its coalgebra satisfies the Frobenius law. -/
theorem rankTwoCoalgebra_frobenius :
    @FrobeniusAlgebra R (QuadraticAlgebra R t h) _ _ _ (rankTwoCoalgebra h t) := by
  let _ := rankTwoCoalgebra h t
  have hc : (Coalgebra.comul :
      QuadraticAlgebra R t h →ₗ[R] _) = rankTwoComul h t := rfl
  constructor
  all_goals
    rw [hc]
    refine TensorProduct.ext (rankTwo_linearMap_ext h t ?_ ?_)
    all_goals
      refine rankTwo_linearMap_ext h t ?_ ?_
      all_goals
        simp [rankTwoComul_one, rankTwoComul_omega, QuadraticAlgebra.omega_mul_omega_eq_add,
          TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
          TensorProduct.tmul_sub, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        try simp only [← TensorProduct.smul_tmul']
        try module

/-- The rank two Frobenius system with parameters `h` and `t` over the commutative ring `R`: the
algebra `A = R[X]/(X² - hX - t)`, free on `1` and `X`, with its product and unit, the counit
`ε 1 = 0`, `ε X = 1` and the comultiplication `Δ 1 = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)`,
`Δ X = X ⊗ X + t (1 ⊗ 1)`, as a commutative Frobenius algebra over `R`.

See more: khovanov-link-homology-frobenius p.4
Convention: the underlying Frobenius system at any two elements of any commutative ring, any base change of the source's over `ℤ[h, t]`; degrees need graded parameters: those of the source, `h` 2, `t` 4, `X` 2, are the separate notions `KhovanovB.universalGrading`, `KhovanovB.universalAlgebraGrading`. -/
noncomputable def rankTwoFrobenius : CommFrobAlgCat R :=
  letI := rankTwoCoalgebra h t
  { carrier := QuadraticAlgebra R t h
    frobenius := rankTwoCoalgebra_frobenius h t }

/-- The variable `h` of `ℤ[h, t]`. -/
noncomputable abbrev universalH : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0

/-- The variable `t` of `ℤ[h, t]`. -/
noncomputable abbrev universalT : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1

end KhovanovB
