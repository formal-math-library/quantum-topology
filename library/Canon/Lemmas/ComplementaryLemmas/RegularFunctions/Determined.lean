/-
An algebraic representation of a connected group is determined by its derivative.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction

/-!
# Representations of connected groups are determined by their derivative

Let `K` be an affine algebraic group over a field of characteristic zero whose regular functions
form a domain, so that `K` is connected.  A linear map between algebraic representations of `K` is
equivariant if it commutes with their derivatives.  So two algebraic actions of `K` on a vector
space with the same derivative are equal.

## Main results

* `ComplementaryLemmas.RegularFunctions.IsAlgebraic.map_apply`
* `ComplementaryLemmas.RegularFunctions.IsAlgebraic.eq_of_derivative_eq`
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas.RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On a connected group the distributions at the unit separate the functions. -/
theorem eq_zero_of_distribution_eq_zero {k : Type*} [Field k] [CharZero k] {H : Type*}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsDomain H] {f : H}
    (h : ∀ u, (distribution k H u).ofConv f = 0) : f = 0 := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have h₀ := Ideal.iInf_pow_eq_bot_of_isDomain (RingHom.ker (Bialgebra.counitAlgHom k H))
    (RingHom.ker_ne_top _)
  exact (Submodule.mem_bot H).1
    (h₀ ▸ (Submodule.mem_iInf _).2 (mem_pow_ker_counit_of_distribution_eq_zero h))

variable {k K V W : Type*} [Field k] [CharZero k] [Group K] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {S : RegularFunctions k K} [Algebra.FiniteType k S.Ring]
  [IsDomain S.Ring]

/-- **A linear map between algebraic representations of a connected group is equivariant if it
commutes with their derivatives**, over a field of characteristic zero. -/
theorem IsAlgebraic.map_apply {ρ : Representation k K V} {σ : Representation k K W}
    {a : PointDerivation k S.Ring → Module.End k V} {b : PointDerivation k S.Ring → Module.End k W}
    (h : S.IsAlgebraic ρ a) (h' : S.IsAlgebraic σ b) {f : V →ₗ[k] W}
    (hf : ∀ ξ v, f (a ξ v) = b ξ (f v)) (x : K) (v : V) : f (ρ x v) = σ x (f v) := by
  have key (u) (v : V) : f (h.comodule.convAction (distribution k S.Ring u) v) =
      h'.comodule.convAction (distribution k S.Ring u) (f v) := by
    induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k
      (PointDerivation k S.Ring) generalizing v with
    | hr r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, _root_.map_smul]
    | hι ξ => rw [RightComodule.convAction_distribution_ι, RightComodule.convAction_distribution_ι,
        h.lieAction_comodule, h'.lieAction_comodule, hf]
    | hmul y z hy hz => rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        hy, hz]
    | hadd y z hy hz => simp only [_root_.map_add, LinearMap.add_apply, hy, hz]
  have e : f.rTensor S.Ring (h.comodule.coact v) = h'.comodule.coact (f v) :=
    eq_of_forall_lTensor (fun u ↦ (distribution k S.Ring u).ofConv)
      (fun g hg ↦ eq_zero_of_distribution_eq_zero hg) fun u ↦
        (apply_rid_lTensor _ f _).trans (key u v)
  rw [← (h.isExpansion_coact v).1 x, ← (h'.isExpansion_coact (f v)).1 x, ← e]
  exact (apply_rid_lTensor _ f _).symm

/-- **An algebraic action of a connected group is determined by its derivative**, over a field of
characteristic zero. -/
theorem IsAlgebraic.eq_of_derivative_eq {ρ ρ' : Representation k K V}
    {a : PointDerivation k S.Ring → Module.End k V} (h : S.IsAlgebraic ρ a)
    (h' : S.IsAlgebraic ρ' a) : ρ = ρ' :=
  MonoidHom.ext fun x ↦ LinearMap.ext fun v ↦
    h.map_apply h' (f := LinearMap.id) (fun _ _ ↦ rfl) x v

end ComplementaryLemmas.RegularFunctions
