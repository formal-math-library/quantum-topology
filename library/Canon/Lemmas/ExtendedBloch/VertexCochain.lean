/-
Cochains of the quotient given by the vertices of lifted simplices.
-/
import Canon.Lemmas.ExtendedBloch.CuspClass

/-!
# Cochains given by vertices

An invariant cocycle of tuples of points that vanishes on the tuples in one ball gives a linear map
on the chains of the quotient: its value on a simplex is the value on the vertices of a lift. It
vanishes on boundaries and on chains in the ends.

## Main results

* `CuspChains.BallSystem.exists_vertexValue`.
-/

noncomputable section

open Finsupp SingularSubdivision Set Topology

namespace CuspChains.BallSystem

variable {G H P M : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H] [TopologicalSpace M] (S : BallSystem G H P) (π : C(H, M))

/-- **The value on the vertices of a lift.** -/
theorem exists_vertexValue {A : Type*} [AddCommGroup A] (hπ : IsCoveringMap π)
    (hsurj : Function.Surjective π) (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) {n : ℕ}
    (V : (Fin (n + 1) → H) → A) (hV : ∀ (g : G) v, V (fun i => g • v i) = V v)
    (hV₀ : ∀ p v, (∀ i, v i ∈ S.ball p) → V v = 0)
    (hVδ : ∀ v : Fin (n + 2) → H, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • V (v ∘ i.succAbove) = 0) :
    ∃ W : SChain M n →ₗ[ℤ] A,
      (∀ e : SChain M n, (∀ τ ∈ e.support, range τ ⊆ S.ends π) → W e = 0) ∧
      (∀ b : SChain M (n + 1), W (sbdry M n b) = 0) ∧
      ∀ σ : C(Splx n, H), W (single (π.comp σ) 1) = V fun i => σ (stdSimplex.vertex i) := by
  choose L hL using fun σ : C(Splx n, M) => exists_lift π hπ hsurj σ
  have key : ∀ τ : C(Splx n, H), V (fun i => L (π.comp τ) (stdSimplex.vertex i)) =
      V fun i => τ (stdSimplex.vertex i) := fun τ => by
    obtain ⟨g, hg⟩ := exists_smul_eq_of_comp_eq π hπ hfib (hL (π.comp τ))
    rw [← hV g]
    exact congrArg V (funext fun i => DFunLike.congr_fun hg _)
  refine ⟨linearCombination ℤ fun σ => V fun i => L σ (stdSimplex.vertex i), fun e he => ?_,
    fun b => ?_, fun σ => ?_⟩
  · rw [linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    obtain ⟨p, hp⟩ := S.exists_subset_ball_of_comp π hfib (τ := L σ)
      (by rw [hL]; exact he σ hσ)
    exact smul_eq_zero_of_right _ (hV₀ p _ fun i => hp ⟨_, rfl⟩)
  · suffices h : (linearCombination ℤ fun σ => V fun i => L σ (stdSimplex.vertex i)) ∘ₗ
        sbdry M n = 0 from LinearMap.congr_fun h b
    refine schain_hom_ext fun β => ?_
    obtain ⟨β', rfl⟩ := exists_lift π hπ hsurj β
    rw [LinearMap.comp_apply, sbdry_single, map_sum, LinearMap.zero_apply,
      ← hVδ fun i => β' (stdSimplex.vertex i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, linearCombination_single, one_smul]
    refine congrArg _ ((key (β'.comp (face n i))).trans (congrArg V (funext fun j => ?_)))
    simp only [ContinuousMap.comp_apply, face, ContinuousMap.coe_mk, stdSimplex.map_vertex,
      Function.comp_apply]
  · rw [linearCombination_single, one_smul, key]

end CuspChains.BallSystem

end
