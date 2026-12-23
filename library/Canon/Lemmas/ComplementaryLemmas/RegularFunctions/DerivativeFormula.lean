import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule

/-!
# A formula for the derivative of an algebraic representation

If the orbit map of a vector is a sum of products of regular functions and vectors, then the
derivative of the action on the vector is the sum of the derivatives of the functions times the
vectors.
-/

open HopfAlgebra

namespace ComplementaryLemmas.RegularFunctions

variable {k K V : Type*} [Field k] [Group K] [AddCommGroup V] [Module k V]
  {S : RegularFunctions k K} {ρ : Representation k K V}
  {a : PointDerivation k S.Ring → Module.End k V}

/-- The derivative of an algebraic representation can be read off from every expansion. -/
theorem IsAlgebraic.derivative_apply (h : S.IsAlgebraic ρ a) {x : V} {n : ℕ} {f : Fin n → S.Ring}
    {y : Fin n → V} (hx : ∀ b, ρ b x = ∑ i, S.eval b (f i) • y i) (η : PointDerivation k S.Ring) :
    a η x = ∑ i, PointDerivation.toForm k S.Ring η (f i) • y i := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ℓ ↦ ?_)
  obtain ⟨g, hg, hg'⟩ := h.hasDerivative ℓ x
  have e : g = ∑ i, ℓ (y i) • f i := Ring.ext fun b ↦ by
    rw [hg, hx, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ℓ.map_smul, _root_.map_smul (S.eval b), smul_eq_mul, smul_eq_mul, mul_comm]
  rw [map_sub, ← hg', e, map_sum, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ℓ.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

end ComplementaryLemmas.RegularFunctions
