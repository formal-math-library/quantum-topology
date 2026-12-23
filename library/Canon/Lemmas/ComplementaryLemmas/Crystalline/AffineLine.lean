/-
The first crystalline cohomology of the affine line is not zero.
-/
import Canon.Lemmas.ComplementaryLemmas.Crystalline.Affine
import Canon.Lemmas.ComplementaryLemmas.Crystalline.FunctionPower
import Mathlib.Algebra.Polynomial.Derivation

/-!
# The first crystalline cohomology of the affine line

The first crystalline cohomology of the affine line over a perfect field of characteristic `p` is
not zero: the de Rham value `t ^ (p - 1) dt` of the class of the coordinate is not exact.

## Main results

* `ComplementaryLemmas.Crystalline.nontrivial_cohomologyOne_affineLine`
-/

universe u

open AlgebraicGeometry AbelianScheme KaehlerDifferential Polynomial

noncomputable section

namespace ComplementaryLemmas.Crystalline

open DeRham

attribute [local instance] sectionsAlgebra

variable (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- The class of the coordinate of the affine line is not zero. -/
theorem mk_powerCocycle_ne_zero :
    CohomologyOne.mk p _ (powerCocycle (affineFunctions k k[X] X)) ≠ 0 := by
  refine (isDeRhamValue_powerCocycle _).mk_ne_zero (a := X ^ (p - 1)) (b := X) ?_ derivative'
    fun g hg => ?_
  · refine congrArg₂ (fun a b : Γ((affine k k[X]).left, ⊤) => a • D k _ b)
      ?_ (restrictSections_self _ le_rfl _)
    rw [map_pow]
    exact congrArg (· ^ (p - 1)) (restrictSections_self _ le_rfl _)
  · have h := congrArg (fun f => f.coeff (p - 1)) hg
    change (derivative g).coeff (p - 1) = (X ^ (p - 1) * derivative X).coeff (p - 1) at h
    rw [derivative_X, mul_one, coeff_X_pow_self, coeff_derivative, Nat.cast_pred hp.out.pos,
      sub_add_cancel, CharP.cast_eq_zero, mul_zero] at h
    exact zero_ne_one h

/-- **The first crystalline cohomology of the affine line is not zero**. -/
theorem nontrivial_cohomologyOne_affineLine : Nontrivial (CohomologyOne p (affine k k[X])) :=
  ⟨_, 0, mk_powerCocycle_ne_zero p k⟩

end ComplementaryLemmas.Crystalline
