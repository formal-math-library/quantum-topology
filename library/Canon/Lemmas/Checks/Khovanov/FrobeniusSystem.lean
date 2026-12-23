/-
Frobenius systems in the sense of Khovanov, and the rank two one.
-/
import Canon.Khovanov.RankTwoFrobenius
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.RankTwoExistence
import Mathlib.RingTheory.AdjoinRoot

/-!
# Frobenius systems

Khovanov calls an inclusion of commutative rings `R → A` with an `R`-linear map `ε` and a map `Δ` of
`A`-bimodules, coassociative and cocommutative with `(ε ⊗ 1) Δ = 1`, a Frobenius system.  The
library has commutative Frobenius algebras, with the Frobenius law.  The two are the same when the
unit map is injective.  On the ring `R[X] / (X² - h X - t)` there is one Frobenius system with
`ε 1 = 0` and `ε X = 1`, the rank two system of the library.

## Main definitions

* `Checks.FrobeniusSystem.IsFrobeniusSystem`: the conditions of Khovanov.

## Main results

* `Checks.FrobeniusSystem.isFrobeniusSystem_iff`: comparison with `FrobeniusAlgebra`.
* `Checks.FrobeniusSystem.isFrobeniusSystem_quotient_iff`: the rank two system.
-/

open TensorProduct Polynomial
open scoped QuadraticAlgebra

noncomputable section

namespace Checks.FrobeniusSystem

open KhovanovB

universe u v

section Axioms

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- A Frobenius system: an inclusion of commutative rings `R → A` with an `R`-linear map `ε` and a
coassociative and cocommutative map `Δ` of `A`-bimodules for which `(ε ⊗ 1) Δ = 1`. -/
structure IsFrobeniusSystem (ε : A →ₗ[R] R) (Δ : A →ₗ[R] A ⊗[R] A) : Prop where
  /-- The ring `R` is included in `A`. -/
  injective : Function.Injective (algebraMap R A)
  /-- `Δ` is linear for the left action of `A`. -/
  mul_left : ∀ a x, Δ (a * x) = (a ⊗ₜ 1) * Δ x
  /-- `Δ` is linear for the right action of `A`. -/
  mul_right : ∀ x a, Δ (x * a) = Δ x * (1 ⊗ₜ a)
  /-- `Δ` is coassociative. -/
  coassoc : (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ
  /-- `Δ` is cocommutative. -/
  cocomm : (TensorProduct.comm R A A).toLinearMap ∘ₗ Δ = Δ
  /-- `ε` is a counit. -/
  counit : (TensorProduct.lid R A).toLinearMap ∘ₗ ε.rTensor A ∘ₗ Δ = LinearMap.id

/-- **Frobenius systems are commutative Frobenius algebras** whose unit map is injective. -/
theorem isFrobeniusSystem_iff {ε : A →ₗ[R] R} {Δ : A →ₗ[R] A ⊗[R] A} :
    IsFrobeniusSystem ε Δ ↔ Function.Injective (algebraMap R A) ∧ ∃ C : Coalgebra R A,
      C.counit = ε ∧ C.comul = Δ ∧ @FrobeniusAlgebra R A _ _ _ C := by
  have hl : ∀ a (z : A ⊗[R] A), (LinearMap.mulLeft R a).rTensor A z = (a ⊗ₜ 1) * z := fun a z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  have hr : ∀ a (z : A ⊗[R] A), (LinearMap.mulRight R a).lTensor A z = z * (1 ⊗ₜ a) := fun a z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  constructor
  · intro H
    have hc : ∀ z : A ⊗[R] A, ε.lTensor A (TensorProduct.comm R A A z) =
        TensorProduct.comm R R A (ε.rTensor A z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    have h1 : ∀ x, ε.rTensor A (Δ x) = 1 ⊗ₜ x := fun x =>
      (TensorProduct.lid R A).injective (by simpa using LinearMap.congr_fun H.counit x)
    have h2 : ∀ x, ε.lTensor A (Δ x) = x ⊗ₜ 1 := fun x => by
      have h := LinearMap.congr_fun H.cocomm x
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
      rw [← h, hc, h1, TensorProduct.comm_tmul]
    refine ⟨H.injective, ⟨{
      comul := Δ
      counit := ε
      coassoc := H.coassoc
      rTensor_counit_comp_comul := LinearMap.ext h1
      lTensor_counit_comp_comul := LinearMap.ext h2 }, rfl, rfl, ?_⟩⟩
    refine @FrobeniusAlgebra.mk R A _ _ _ (_) ?_ ?_
    · refine TensorProduct.ext' fun a x => (H.mul_left a x).trans ?_
      exact ((FrobeniusAlgebra.mul_rTensor_assoc_symm_tmul a (Δ x)).trans (hl a _)).symm
    · refine TensorProduct.ext' fun a x => (H.mul_right a x).trans ?_
      exact ((FrobeniusAlgebra.mul_lTensor_assoc_tmul (Δ a) x).trans (hr x _)).symm
  · rintro ⟨hi, C, rfl, rfl, hC⟩
    exact {
      injective := hi
      mul_left := fun a x => by rw [FrobeniusAlgebra.comul_mul_eq_mulLeft, hl]
      mul_right := fun a x => by rw [FrobeniusAlgebra.comul_mul_eq_mulRight, hr]
      coassoc := C.coassoc
      cocomm := FrobeniusAlgebra.isCocomm.comm_comp_comul
      counit := by
        rw [C.rTensor_counit_comp_comul]
        ext a
        simp }

end Axioms

section RankTwo

variable {R : Type u} [CommRing R] (h t : R)

/-- The ring `R[X] / (X² - h X - t)`. -/
abbrev QuotientRing : Type u :=
  AdjoinRoot (X ^ 2 - C h * X - C t : R[X])

/-- The class of `X` in `R[X] / (X² - h X - t)`. -/
abbrev root : QuotientRing h t :=
  AdjoinRoot.root _

/-- The square of the class of `X`. -/
theorem root_mul_root : root h t * root h t = t • 1 + h • root h t := by
  have h0 := AdjoinRoot.eval₂_root (X ^ 2 - C h * X - C t : R[X])
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C] at h0
  rw [Algebra.smul_def, Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq]
  linear_combination h0

/-- The ring `R[X] / (X² - h X - t)` is the quadratic algebra, with `X` going to `ω`. -/
def quotientEquiv : QuotientRing h t ≃ₐ[R] QuadraticAlgebra R t h :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) ω (by
      ext <;> simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]))
    (QuadraticAlgebra.lift ⟨root h t, root_mul_root h t⟩)
    (QuadraticAlgebra.algHom_ext (by simp))
    (AdjoinRoot.algHom_ext (by simp))

/-- The class of `X` goes to `ω`. -/
theorem quotientEquiv_root : quotientEquiv h t (root h t) = ω := by
  simp [quotientEquiv]

variable {h t}

/-- **The rank two Frobenius system.**  On the ring `R[X] / (X² - h X - t)` there is exactly one
Frobenius system with `ε 1 = 0` and `ε X = 1`, and it is the one of `KhovanovB.rankTwoCounit` and
`KhovanovB.rankTwoComul`. -/
theorem isFrobeniusSystem_quotient_iff {ε : QuotientRing h t →ₗ[R] R}
    {Δ : QuotientRing h t →ₗ[R] QuotientRing h t ⊗[R] QuotientRing h t} :
    IsFrobeniusSystem ε Δ ∧ ε 1 = 0 ∧ ε (root h t) = 1 ↔
      (∀ a, ε a = rankTwoCounit h t (quotientEquiv h t a)) ∧
        ∀ a, TensorProduct.map (quotientEquiv h t).toLinearMap (quotientEquiv h t).toLinearMap
          (Δ a) = rankTwoComul h t (quotientEquiv h t a) := by
  let φ := quotientEquiv h t
  have hε : (∀ a, ε a = rankTwoCounit h t (φ a)) ↔ ε 1 = 0 ∧ ε (root h t) = 1 := by
    refine ⟨fun H => ⟨?_, ?_⟩, fun ⟨h0, h1⟩ a => ?_⟩
    · rw [H, map_one, rankTwoCounit_one]
    · rw [H, quotientEquiv_root, rankTwoCounit_omega]
    · have := rankTwo_linearMap_ext h t (f := ε ∘ₗ φ.symm.toLinearMap) (g := rankTwoCounit h t)
        (by simpa [rankTwoCounit_one] using h0) (by
          rw [rankTwoCounit_omega, ← quotientEquiv_root]
          simpa [φ] using h1)
      rw [← this]
      simp
  let _ := rankTwoCoalgebra h t
  have := rankTwoCoalgebra_frobenius h t
  constructor
  · rintro ⟨H, h0⟩
    obtain ⟨-, C, rfl, rfl, hC⟩ := isFrobeniusSystem_iff.1 H
    have hε' := hε.2 h0
    exact ⟨hε', fun a => (FrobeniusAlgebra.comul_algEquiv φ (fun a => (hε' a).symm) a).symm⟩
  · rintro ⟨hε', hΔ⟩
    have hb : Function.Bijective fun a : QuotientRing h t => ε ∘ₗ LinearMap.mulLeft R a := by
      have hc := FrobeniusAlgebra.bijective_counit_mulLeft (R := R) (A := QuadraticAlgebra R t h)
      refine ⟨fun a b hab => φ.injective (hc.1 (LinearMap.ext fun z => ?_)), fun g => ?_⟩
      · obtain ⟨x, rfl⟩ := φ.surjective z
        have := LinearMap.congr_fun hab x
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hε', map_mul] at this
        exact this
      · obtain ⟨b, hb⟩ := hc.2 (g ∘ₗ φ.symm.toLinearMap)
        refine ⟨φ.symm b, LinearMap.ext fun x => (hε' _).trans ?_⟩
        rw [LinearMap.mulLeft_apply, map_mul, show quotientEquiv h t (φ.symm b) = b from
          φ.apply_symm_apply b]
        exact (LinearMap.congr_fun hb (φ x)).trans (congrArg g (φ.symm_apply_apply x))
    obtain ⟨_, ⟨C, rfl, rfl, hC⟩, -⟩ := FrobeniusAlgebra.existsUnique_comul_of_bijective
      ((QuadraticAlgebra.basis t h).map φ.symm.toLinearEquiv) ε hb
    refine ⟨isFrobeniusSystem_iff.2 ⟨?_, C, rfl, ?_, hC⟩, hε.1 hε'⟩
    · exact fun x y hxy => QuadraticAlgebra.algebraMap_injective (R := R) (a := t) (b := h)
        ((φ.commutes x).symm.trans ((congrArg φ hxy).trans (φ.commutes y)))
    · refine LinearMap.ext fun a =>
        (TensorProduct.congr φ.toLinearEquiv φ.toLinearEquiv).injective ?_
      exact (FrobeniusAlgebra.comul_algEquiv φ (fun a => (hε' a).symm) a).symm.trans (hΔ a).symm

end RankTwo

end Checks.FrobeniusSystem
