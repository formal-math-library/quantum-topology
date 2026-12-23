/-
The ground states of the Walker–Wang model are the states of the vectors that its terms fix.
-/
import Canon.HigherFusion.WalkerWang.Excitation
import Canon.Lemmas.HigherFusion.WalkerWang.HalfSpaceNode
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.Projection

/-!
# Vectors of the ground states

In a representation of the quasi-local algebra a unit vector gives a state.  The terms of the
Walker–Wang Hamiltonian are orthogonal projections, so all of them have value one in this state
exactly when each of them fixes the vector.

von Keyserlingk, Burnell and Simon, *Three-dimensional topological lattice models with surface
anyons*.

## Main results

* `Checks.GroundStateVectors.apply_eq_self_iff`: value one of a projection.
* `Checks.GroundStateVectors.isFrustrationFree_iff`: the vectors of the ground states.
-/

open HigherFusion.WalkerWang Quantum.Lattice
open scoped InnerProductSpace ComplexOrder

namespace Checks.GroundStateVectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An orthogonal projection has value one in the state of a unit vector exactly when it fixes the
vector. -/
theorem apply_eq_self_iff {P : H →L[ℂ] H} (hP : IsStarProjection P) {Ω : H} (hΩ : ‖Ω‖ = 1) :
    P Ω = Ω ↔ ⟪Ω, P Ω⟫_ℂ = 1 := by
  have h1 : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  refine ⟨fun h => by rw [h, h1], fun h => ?_⟩
  have hs : ⟪P Ω, Ω⟫_ℂ = 1 := by rw [← inner_conj_symm, h, map_one]
  have h2 : ⟪P Ω, P Ω⟫_ℂ = 1 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hP.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hP.isIdempotentElem.eq, h]
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℂ).1 ?_)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h, hs, h1, h2]
  norm_num

variable {M : Type} [Fintype M] [DecidableEq M] (S : HalfSpaceLattice)
  (T : FusionTheory M) (B : T.Braiding) {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}

/-- The state of a unit vector of a representation is a ground state exactly when every term of
the Hamiltonian fixes the vector. -/
theorem isFrustrationFree_iff (hι : IsQuasiLocalAlgebra (localDim T) ι)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {Ω : H} (hΩ : ‖Ω‖ = 1) {ω : A →ₗ[ℂ] ℂ}
    (hω : ∀ a, ω a = ⟪Ω, π a Ω⟫_ℂ) :
    IsFrustrationFree S T B hι ω ↔ ∀ k, π (hamiltonianTerms S T B hι k) Ω = Ω := by
  have hP : ∀ k, IsStarProjection (π (hamiltonianTerms S T B hι k)) := by
    rintro (x | P)
    · exact ((isStarProjection_vertexTerm S T x).map (ι _)).map π
    · exact ((isStarProjection_plaquetteTerm S T B P).map (ι _)).map π
  simp_rw [apply_eq_self_iff (hP _) hΩ, ← hω]
  refine and_iff_right ⟨fun a => ?_, ?_⟩
  · rw [hω, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    positivity
  · rw [hω, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]
    norm_num

end Checks.GroundStateVectors
