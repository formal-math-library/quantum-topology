/-
The action of a one-parameter subgroup on an algebraic representation.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Exponential
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subgroup

/-!
# Additive one-parameter subgroups

Let `K` be an affine group over a field of characteristic zero, given by its regular functions, and
`e` a homomorphism from the additive group of the field to `K` along which regular functions are
polynomials.  In an algebraic representation of `K` the velocity `ξ` of `e` at zero acts by a
locally nilpotent endomorphism, and `e(t)` acts as the exponential of `t ξ`.

## Main definitions

* `ComplementaryLemmas.RegularFunctions.velocity`: the velocity of `e` at zero, in the Lie algebra of `K`.

## Main results

* `ComplementaryLemmas.RegularFunctions.IsAlgebraic.exists_velocity_pow_eq_zero`
* `ComplementaryLemmas.RegularFunctions.IsAlgebraic.apply_oneParameter`
-/

noncomputable section

open HopfAlgebra

namespace ComplementaryLemmas.RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K V : Type*} [Field k] [CharZero k] [Group K] [AddCommGroup V] [Module k V]
  {S : RegularFunctions k K} (e : Multiplicative k →* K)
  (he : ∀ f ∈ S.toSubalgebra, (fun t ↦ f (e t)) ∈ (additive k).toSubalgebra)

/-- The velocity at zero of a homomorphism from the additive group to `K`. -/
def velocity : PointDerivation k S.Ring :=
  differential e he ((additiveLieEquiv k).symm 1)

variable {ρ : Representation k K V} {a : PointDerivation k S.Ring → Module.End k V}
  (h : S.IsAlgebraic ρ a)
include h

/-- The velocity of an additive one-parameter subgroup is locally nilpotent on every algebraic
representation. -/
theorem IsAlgebraic.exists_velocity_pow_eq_zero (v : V) : ∃ m, (a (velocity e he) ^ m) v = 0 :=
  ((h.comp_hom e he).exists_apply_eq_sum_additive v).imp fun _ hm ↦ hm.1

/-- An additive one-parameter subgroup acts on every algebraic representation by the exponential of
its velocity. -/
theorem IsAlgebraic.apply_oneParameter (t : k) {v : V} {m : ℕ}
    (hm : (a (velocity e he) ^ m) v = 0) :
    ρ (e (Multiplicative.ofAdd t)) v =
      ∑ j ∈ Finset.range m, (t ^ j / (j.factorial : k)) • (a (velocity e he) ^ j) v :=
  (h.comp_hom e he).apply_eq_sum_additive (Multiplicative.ofAdd t) hm

end ComplementaryLemmas.RegularFunctions
