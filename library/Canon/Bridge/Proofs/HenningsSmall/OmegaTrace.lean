/-
The quantum trace in `ω` is invariant under the adjoint action.
-/
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RMatrix

/-!
# The pivotal element `K` of `u_ζ(sl₂)`

The square of the antipode of `u_ζ(sl₂)` is the conjugation by the group-like element `K`, so the
quantum traces taken at `K`, and with them the quantum trace in `ω`, are invariant under the
adjoint action.

## Main results

* `QuantumGroup.SmallSlTwo.isPivotalElem_K`
* `QuantumGroup.SmallSlTwo.isAdInvariant_omegaTrace`
-/

noncomputable section

namespace QuantumGroup.SmallSlTwo

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)]
  [Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The element `K` is pivotal. -/
theorem isPivotalElem_K : Hopf.IsPivotalElem k (K ζ ℓ) where
  isGroupLikeElem := ⟨counit_K ζ ℓ, comul_K ζ ℓ⟩
  antipode_antipode x := by rw [antipode_antipode_eq, antipode_K]

/-- The quantum trace in `ω` is invariant under the adjoint action. -/
theorem isAdInvariant_omegaTrace : Hopf.IsAdInvariant k (omegaTrace ζ ℓ) := fun x y => by
  simp only [omegaTrace, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
    ((isPivotalElem_K ζ ℓ).isAdInvariant_quantumCharacter _) x y]
  exact Finset.sum_congr rfl fun i _ => by ring

end QuantumGroup.SmallSlTwo

end
