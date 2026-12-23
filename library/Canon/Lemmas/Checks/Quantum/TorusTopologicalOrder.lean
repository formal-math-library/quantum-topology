import Canon.Lemmas.Checks.Quantum.ReducedState
import Canon.Lemmas.LatticeDynamics.PartialTraceKernel
import Canon.Quantum.TorusTopologicalOrder

/-!
# Topological order on a torus, read on the ground states

The condition TQO-1 on a cube says that all ground states have one reduced density matrix there, so
that the cube hides the encoded state, and TQO-2 says that an operator on the cube annihilates the
ground states exactly when it annihilates the states that satisfy the terms near the cube.

## Main results

* `Checks.TorusOrder.isTopologicallyOrdered_iff`.
-/

open Quantum LatticeDynamics Matrix
open scoped ComplexOrder

namespace Checks.TorusOrder

section Subspaces

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)] {G G' : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))} {A : Finset X}

omit [∀ x, DecidableEq (L x)] in
/-- The expectation value of an operator in a vector of `G`, when its compression to `G` is a
scalar. -/
private theorem inner_eq_of_compression {O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ]
    EuclideanSpace ℂ (∀ x, L x)} {c : ℂ}
    (h : G.starProjection * O * G.starProjection = c • G.starProjection)
    {ψ : EuclideanSpace ℂ (∀ x, L x)} (hψ : ψ ∈ G) : inner ℂ ψ (O ψ) = c * inner ℂ ψ ψ := by
  have hP := Submodule.starProjection_eq_self_iff.2 hψ
  have h1 : G.starProjection (O ψ) = c • ψ := by
    simpa [hP] using DFunLike.congr_fun h ψ
  rw [← inner_smul_right, ← h1, ← Submodule.inner_starProjection_left_eq_right, hP]

/-- **All states of a subspace look alike on a set of sites** exactly when every operator on these
sites is a multiple of the identity after compression to the subspace. -/
theorem forall_reducedState_eq_iff :
    (∀ ψ ∈ G, ∀ φ ∈ G, ‖ψ‖ = 1 → ‖φ‖ = 1 → reducedState A ψ = reducedState A φ) ↔
      ∀ O, support O ⊆ (A : Set X) →
        ∃ c : ℂ, G.starProjection * O * G.starProjection = c • G.starProjection := by
  constructor
  · intro h O hO
    obtain ⟨M, rfl⟩ := mem_operatorNet.1 (mem_operatorNet_iff_support_subset.2 hO)
    rcases eq_or_ne G ⊥ with rfl | hG
    · exact ⟨0, by simp⟩
    -- the expectation value is the same in all unit vectors
    obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ w ∈ G, inner ℂ w (localOpOn A M w) = c * inner ℂ w w := by
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hG
      have hunit : ∀ w ∈ G, w ≠ 0 → ((‖w‖⁻¹ : ℝ) : ℂ) • w ∈ G ∧ ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1 :=
        fun w hw hw0 => ⟨G.smul_mem _ hw, by simp [norm_smul, hw0]⟩
      set ψ := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      refine ⟨inner ℂ ψ (localOpOn A M ψ), fun w hw => ?_⟩
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      rw [← (ReducedState.eq_reducedState_iff ψ).1 rfl M,
        ← h _ (hunit w hw hw0).1 ψ (hunit v hv hv0).1 (hunit w hw hw0).2 (hunit v hv hv0).2,
        (ReducedState.eq_reducedState_iff _).1 rfl M, map_smul, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
      have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw0
      push_cast
      field_simp
      rfl
    refine ⟨c, ContinuousLinearMap.coe_injective ((ext_inner_map _ _).1 fun x => ?_)⟩
    have h1 : ∀ y, inner ℂ (G.starProjection y) x = inner ℂ y (G.starProjection x) :=
      fun y => Submodule.inner_starProjection_left_eq_right G y x
    have h2 := h1 (G.starProjection x)
    rw [Submodule.starProjection_eq_self_iff.2 (G.starProjection_apply_mem x)] at h2
    calc inner ℂ (G.starProjection (localOpOn A M (G.starProjection x))) x
        = starRingEnd ℂ (inner ℂ (G.starProjection x) (localOpOn A M (G.starProjection x))) := by
          rw [h1, inner_conj_symm]
      _ = inner ℂ (c • G.starProjection x) x := by
          rw [hc _ (G.starProjection_apply_mem x), map_mul, inner_conj_symm, inner_smul_left, h2]
  · intro h ψ hψ φ hφ h1 h2
    refine (ReducedState.eq_reducedState_iff φ).2 fun M => ?_
    obtain ⟨c, hc⟩ := h (localOpOn A M)
      (mem_operatorNet_iff_support_subset.1 (mem_operatorNet.2 ⟨M, rfl⟩))
    rw [(ReducedState.eq_reducedState_iff ψ).1 rfl M, inner_eq_of_compression hc hψ,
      inner_eq_of_compression hc hφ, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h1, h2]

/-- Two projections have partial traces with the same kernel exactly when the same operators on the
sites of `A` annihilate their ranges. -/
theorem ker_partialTraceOut_eq_iff :
    LinearMap.ker (toLin' (partialTraceOut A G.starProjection)) =
        LinearMap.ker (toLin' (partialTraceOut A G'.starProjection)) ↔
      ∀ M, (∀ ψ ∈ G, localOpOn A M ψ = 0) ↔ ∀ ψ ∈ G', localOpOn A M ψ = 0 := by
  have key : ∀ (H : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))) M,
      (∀ ψ ∈ H, localOpOn A M ψ = 0) ↔ localOpOn A M * H.starProjection = 0 := fun H M =>
    ⟨fun h => ContinuousLinearMap.ext fun v => h _ (H.starProjection_apply_mem v), fun h ψ hψ => by
      simpa [Submodule.starProjection_eq_self_iff.2 hψ] using DFunLike.congr_fun h ψ⟩
  simp only [key]
  refine ⟨fun h M => ⟨mul_starProjection_eq_zero_of_ker_eq h,
    mul_starProjection_eq_zero_of_ker_eq h.symm⟩, fun h => ?_⟩
  obtain ⟨B, hB, hBM⟩ := exists_factor_partialTraceOut G A
  obtain ⟨B', hB', hBM'⟩ := exists_factor_partialTraceOut G' A
  simp only [hBM, hBM'] at h
  rw [hB, hB']
  ext v
  have hv : ∀ C : Matrix (∀ i : A, L i) ((∀ i : {x // x ∉ A}, L i) × ∀ x, L x) ℂ,
      v ∈ LinearMap.ker (toLin' (C * Cᴴ)) ↔
        (of fun _ => star v : Matrix (∀ i : A, L i) _ ℂ) * C = 0 := fun C => by
    rw [LinearMap.mem_ker, toLin'_apply, self_mul_conjTranspose_mulVec_eq_zero,
      ← star_eq_zero, star_mulVec, conjTranspose_conjTranspose]
    refine ⟨fun h => funext fun _ => h, fun h => ?_⟩
    rcases isEmpty_or_nonempty (∀ i : A, L i) with hE | ⟨⟨a⟩⟩
    · rw [Subsingleton.elim v 0, star_zero, zero_vecMul]
    · exact congrFun h a
  rw [hv, hv, h]

end Subspaces

variable {D L d : ℕ} [NeZero L]

/-- **Topological order in terms of the ground states.**  A model has topological order up to
`Lstar` when its terms are commuting projectors with a common ground state and, on every cube up to
this side, all ground states have the same reduced density matrix, and the operators on the cube
that annihilate them are those that annihilate the states which satisfy the terms near the cube. -/
theorem isTopologicallyOrdered_iff {r : ℕ}
    {Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
      EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)}
    {Lstar : ℝ} {R : (Fin D → ZMod L) → Finset (Fin D → ZMod L)} :
    IsTopologicallyOrdered r Q Lstar R ↔
      IsCommutingLocalProjectors R Q ∧ localGroundSpace R Q Finset.univ ≠ ⊥ ∧
      ∀ (u : Fin D → ZMod L) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) ≤ Lstar →
        (∀ ψ ∈ localGroundSpace R Q Finset.univ, ∀ φ ∈ localGroundSpace R Q Finset.univ,
          ‖ψ‖ = 1 → ‖φ‖ = 1 →
            reducedState (torusCube u ℓ) ψ = reducedState (torusCube u ℓ) φ) ∧
        ∀ M, (∀ ψ ∈ localGroundSpace R Q Finset.univ, localOpOn (torusCube u ℓ) M ψ = 0) ↔
          ∀ ψ ∈ localGroundSpace R Q ((torusCube u ℓ).biUnion (torusBall · r)),
            localOpOn (torusCube u ℓ) M ψ = 0 := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun u ℓ =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact and_congr forall_reducedState_eq_iff.symm ker_partialTraceOut_eq_iff

end Checks.TorusOrder
