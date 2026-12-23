/-
Tests for the rank two Frobenius systems.
-/
import Canon.Khovanov.RankTwo
import Canon.Khovanov.RankTwoFrobenius
import Canon.Khovanov.FrobeniusAlgebra

/-!
# Tests for the rank two Frobenius systems

The values of the four structure maps, nondegeneracy of the trace, the genus one element
`m (Δ 1) = 2X - h`, and the comparison with Khovanov's algebra of dual numbers at `h = t = 0`.
-/

namespace KhovanovB

namespace RankTwoSanity

open scoped TensorProduct QuadraticAlgebra DualNumber

universe u

variable {R : Type u} [CommRing R] (h t : R)

/-- Value. The product: `X * X = h X + t`. -/
theorem omega_mul_omega :
    (ω : QuadraticAlgebra R t h) * ω = h • ω + t • 1 := by
  rw [QuadraticAlgebra.omega_mul_omega_eq_add, add_comm]

/-- Value. The counit is `r + s X ↦ s`. -/
theorem counit_apply (r s : R) :
    rankTwoCounit h t (r • 1 + s • ω) = s := by
  simp [rankTwoCounit]

/-- Value. The counit kills `1` and takes `X` to `1`. -/
theorem counit_values : rankTwoCounit h t 1 = 0 ∧ rankTwoCounit h t ω = 1 :=
  ⟨rfl, rfl⟩

/-- Value. The comultiplication at `1` and at `X`. -/
theorem comul_values :
    rankTwoComul h t 1 = (1 : QuadraticAlgebra R t h) ⊗ₜ[R] ω +
        ω ⊗ₜ[R] (1 : QuadraticAlgebra R t h) -
        h • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h)) ∧
      rankTwoComul h t ω = (ω : QuadraticAlgebra R t h) ⊗ₜ[R] ω +
        t • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h)) :=
  ⟨rankTwoComul_one h t, rankTwoComul_omega h t⟩

/-- Property. The product after the comultiplication at `1` is `2X - h`. -/
theorem mul'_comul_one :
    LinearMap.mul' R _ (rankTwoComul h t 1) =
      (2 : R) • (ω : QuadraticAlgebra R t h) - h • 1 := by
  rw [rankTwoComul_one]
  ext <;> simp
  ring

/-- Property. The counit is nondegenerate: the trace form `(a, b) ↦ ε (a b)` identifies `A` with
its dual. -/
theorem bijective_trace_form :
    Function.Bijective fun a : QuadraticAlgebra R t h =>
      (rankTwoCounit h t ∘ₗ LinearMap.mulLeft R a : Module.Dual R (QuadraticAlgebra R t h)) := by
  refine ⟨fun a b hab => ?_, fun f => ⟨⟨f ω - h * f 1, f 1⟩, ?_⟩⟩
  · have h1 := LinearMap.congr_fun hab 1
    have h2 := LinearMap.congr_fun hab ω
    simp [rankTwoCounit] at h1 h2
    ext
    · rw [h1] at h2
      simpa using h2
    · exact h1
  · refine rankTwo_linearMap_ext h t ?_ ?_ <;> simp [rankTwoCounit]

/-- Property. The comultiplication commutes with multiplication on either tensor factor: on the
level of `1`, `(X ⊗ 1) Δ 1 = (1 ⊗ X) Δ 1 = Δ X`. -/
theorem comul_omega_eq_mul :
    ((ω : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h)) * rankTwoComul h t 1 =
        rankTwoComul h t ω ∧
      ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (ω : QuadraticAlgebra R t h)) * rankTwoComul h t 1 =
        rankTwoComul h t ω := by
  constructor <;>
  · simp [rankTwoComul_one, rankTwoComul_omega, QuadraticAlgebra.omega_mul_omega_eq_add, mul_add,
      mul_sub, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.smul_tmul']
    try simp only [← TensorProduct.smul_tmul']
    try module

/-- The identification of `A` at `h = t = 0` with the dual numbers, `X ↦ ε`. -/
noncomputable def toDualNumber : QuadraticAlgebra R (0 : R) 0 →ₐ[R] R[ε] :=
  QuadraticAlgebra.lift ⟨(ε : R[ε]), by simp⟩

/-- Give-back. At `h = t = 0` the system is Khovanov's: `X ↦ ε` is an isomorphism of algebras
that carries the counit and the comultiplication to those of the dual numbers. -/
theorem specialize_khovanov :
    Function.Bijective (toDualNumber (R := R)) ∧
      (∀ a, counit R (toDualNumber a) = rankTwoCounit (0 : R) 0 a) ∧
      ∀ a, comul R (toDualNumber a) =
        TensorProduct.map (toDualNumber (R := R)).toLinearMap toDualNumber.toLinearMap
          (rankTwoComul (0 : R) 0 a) := by
  have key : ∀ a : QuadraticAlgebra R (0 : R) 0,
      toDualNumber a = a.re • (1 : R[ε]) + a.im • (ε : R[ε]) := fun a => rfl
  refine ⟨⟨fun a b hab => ?_, fun x => ⟨⟨x.fst, x.snd⟩, ?_⟩⟩, fun a => ?_, fun a => ?_⟩
  · rw [key, key] at hab
    have h1 := congrArg TrivSqZeroExt.fst hab
    have h2 := congrArg TrivSqZeroExt.snd hab
    simp at h1 h2
    exact QuadraticAlgebra.ext h1 h2
  · rw [key]
    ext <;> simp
  · rw [key]
    simp [counit, rankTwoCounit]
  · have : comul R ∘ₗ (toDualNumber (R := R)).toLinearMap =
        TensorProduct.map toDualNumber.toLinearMap toDualNumber.toLinearMap ∘ₗ
          rankTwoComul (0 : R) 0 :=
      rankTwo_linearMap_ext 0 0 (by simp [rankTwoComul_one, key, comul])
        (by simp [rankTwoComul_omega, key, comul])
    exact LinearMap.congr_fun this a

/-- Non-example. With `h` not zero the comultiplication differs from that of Khovanov: its part
at `1 ⊗ 1` is `-h`. -/
theorem comul_one_ne :
    rankTwoComul (1 : ℤ) 0 1 ≠
      (1 : QuadraticAlgebra ℤ 0 1) ⊗ₜ[ℤ] ω + ω ⊗ₜ[ℤ] (1 : QuadraticAlgebra ℤ 0 1) := by
  intro e
  have := congrArg ((TensorProduct.lid ℤ ℤ).toLinearMap ∘ₗ
    TensorProduct.map (QuadraticAlgebra.reₗ 0 1) (QuadraticAlgebra.reₗ 0 1)) e
  simp [rankTwoComul_one] at this

end RankTwoSanity

end KhovanovB
