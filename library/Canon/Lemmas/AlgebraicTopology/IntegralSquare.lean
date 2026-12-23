/-
The first Steenrod square on integral relative cycles.
-/
import Canon.Lemmas.AlgebraicTopology.SteenrodSquareBockstein
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# The first Steenrod square on integral relative cycles

The first Steenrod square is the Bockstein homomorphism, so the square of a relative class modulo
two takes the value zero on every integral chain whose boundary lies in the subset.

## Main result

* `AlgebraicTopology.linearCombination_cochainCupI_self_eq_zero`.
-/

universe u

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The cup-`k` square of a relative cocycle of degree `k + 1` modulo two, which represents its
first Steenrod square, is zero on the integral chains with boundary in the subset. -/
theorem linearCombination_cochainCupI_self_eq_zero {S : Set X} {k : ℕ}
    {b : singularCochain X (ZMod 2) (k + 1)}
    (hb : b ∈ relativeCocycles (ZMod 2) X (ZMod 2) S (k + 1))
    {z : singularChain X (k + 2)}
    (hz : singularChainBoundary X (k + 2) z ∈ singularChainsIn X S (k + 1)) :
    Finsupp.linearCombination ℤ (cochainCupI k (k + 1) (k + 1) (k + 2) b b) z = 0 := by
  -- the integral lift `A` of `b`, and half of its coboundary
  obtain ⟨A, hA, hAb⟩ : ∃ A : singularCochain X ℤ (k + 1), A ∈ relativeCochains ℤ X ℤ S (k + 1) ∧
      ∀ τ, Int.castRingHom (ZMod 2) (A τ) = b τ := by
    refine ⟨fun τ => ((b τ).val : ℤ), mem_relativeCochains_iff_forall.2 fun τ hτ => ?_,
      fun τ => ?_⟩
    · rw [mem_relativeCochains_iff_forall.1 (mem_relativeCocycles_iff.1 hb).1 τ hτ]
      rfl
    · simp
  obtain ⟨Y, hY⟩ : ∃ Y : singularCochain X ℤ (k + 2),
      ∀ σ, singularCoboundary ℤ X ℤ (k + 1) A σ = 2 * Y σ := by
    refine ⟨fun σ => singularCoboundary ℤ X ℤ (k + 1) A σ / 2, fun σ => ?_⟩
    have h0 := singularCoboundary_map_apply (R := ℤ) (R' := ZMod 2) (Int.castRingHom (ZMod 2))
      (k + 1) A σ
    rw [show (fun τ => Int.castRingHom (ZMod 2) (A τ)) = b from funext hAb,
      (mem_relativeCocycles_iff.1 hb).2] at h0
    exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0.symm)).symm
  have hYz : Finsupp.linearCombination ℤ Y z = 0 := by
    have h0 := linearCombination_singularCoboundaryTo (R := ℤ) (k + 2) A z
    rw [linearCombination_eq_zero_of_mem_relativeCochains hA hz] at h0
    have h1 : singularCoboundaryTo ℤ X ℤ (k + 2) A = (2 : ℤ) • Y := funext hY
    rw [h1, linearCombination_smul_cochain] at h0
    exact (mul_eq_zero.1 h0).resolve_left two_ne_zero
  -- the reductions modulo four
  have hr : ∀ t : ℤ, ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (Int.castRingHom (ZMod 4) t) =
      Int.castRingHom (ZMod 2) t := fun t => map_intCast _ t
  have ha : (fun τ => Int.castRingHom (ZMod 4) (A τ)) ∈
      relativeCochains (ZMod 4) X (ZMod 4) S (k + 1) :=
    mem_relativeCochains_iff_forall.2 fun τ hτ => by
      rw [mem_relativeCochains_iff_forall.1 hA τ hτ, map_zero]
  have hay : ∀ σ, singularCoboundary (ZMod 4) X (ZMod 4) (k + 1)
      (fun τ => Int.castRingHom (ZMod 4) (A τ)) σ =
        2 * ((Int.castRingHom (ZMod 2) (Y σ)).cast : ZMod 4) := fun σ => by
    have hd : ∀ w : ZMod 4,
      2 * w = 2 * ((ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) w).cast : ZMod 4) := by decide
    rw [singularCoboundary_map_apply (R := ℤ), hY, ← hr, map_mul]
    exact hd _
  have h2 := congrArg (relativeCohomology.evalChain (ZMod 2) (ZMod 2) z hz)
    (steenrodSq_one_mk_castHom ha hay)
  have hb' : (fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
      (Int.castRingHom (ZMod 4) (A τ))) = b := funext fun τ => (hr (A τ)).trans (hAb τ)
  rw [steenrodSq_mk] at h2
  refine (congrArg (fun c => Finsupp.linearCombination ℤ
    (cochainCupI k (k + 1) (k + 1) (k + 2) c c) z) hb').symm.trans (h2.trans ?_)
  change Finsupp.linearCombination ℤ (fun σ => Int.castRingHom (ZMod 2) (Y σ)) z = 0
  rw [Finsupp.linearCombination_apply] at hYz ⊢
  simpa [Finsupp.sum] using congrArg (Int.castRingHom (ZMod 2)) hYz

end AlgebraicTopology
