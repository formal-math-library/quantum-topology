import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Indecomposable
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The dimension of a group with positively graded functions

In characteristic zero the functions are polynomials in the minimal generators, so the Krull
dimension of the functions and the dimension of the tangent space at the unit both are the number
of generators.

## Main results

* `PositiveGradedBialgebra.Generators.ringKrullDim_eq`: the Krull dimension.
* `PositiveGradedBialgebra.Generators.finrank_pointDerivation`: the dimension of the Lie algebra.
-/

noncomputable section

universe v w

namespace PositiveGradedBialgebra.Generators

open HopfAlgebra

variable {k : Type*} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H}
  [GradedAlgebra 𝒜] {I : Type*} [Finite I] (G : Generators (k := k) 𝒜 I)

include G in
/-- The Krull dimension of the functions is the number of generators. -/
theorem ringKrullDim_eq [CharZero k] (hA : IsPositiveGrading deg 𝒜) :
    ringKrullDim H = Nat.card I := by
  rw [← ringKrullDim_eq_of_ringEquiv (G.aevalEquiv hA).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- The values of a point derivation on the generators. -/
def pointDerivationValues : PointDerivation k H →ₗ[k] (I → k) :=
  LinearMap.pi fun i => LinearMap.applyₗ (G.elem i) ∘ₗ PointDerivation.toForm k H

/-- The point derivations are the families of values on the generators. -/
theorem pointDerivationValues_bijective (hA : IsPositiveGrading deg 𝒜) :
    Function.Bijective G.pointDerivationValues := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro ξ hξ
    refine PointDerivation.ext fun a => ?_
    obtain ⟨P, rfl⟩ := G.aeval_surjective hA a
    rw [map_zero, LinearMap.zero_apply]
    induction P using MvPolynomial.induction_on with
    | C c => simp [Algebra.algebraMap_eq_smul_one, PointDerivation.toForm_one]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      have := congrFun hξ i
      simp only [pointDerivationValues, LinearMap.pi_apply, LinearMap.comp_apply,
        LinearMap.applyₗ_apply_apply, Pi.zero_apply] at this
      simp [PointDerivation.toForm_mul, hp, this]
  · classical
    cases nonempty_fintype I
    intro c
    choose ξ _ hξi hξj using G.exists_derivation_form hA
    refine ⟨∑ i, c i • ξ i, funext fun j => ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [pointDerivationValues, hξi]
    · intro i _ hij
      simp [pointDerivationValues, hξj i j (Ne.symm hij)]
    · simp

include G in
/-- The dimension of the Lie algebra is the number of generators. -/
theorem finrank_pointDerivation (hA : IsPositiveGrading deg 𝒜) :
    Module.finrank k (PointDerivation k H) = Nat.card I := by
  have : Fintype I := Fintype.ofFinite I
  rw [(LinearEquiv.ofBijective _ (G.pointDerivationValues_bijective hA)).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end PositiveGradedBialgebra.Generators
