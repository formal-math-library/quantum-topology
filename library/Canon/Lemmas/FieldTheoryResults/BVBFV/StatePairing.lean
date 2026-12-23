/-
The states of a closed polarised manifold and those of the reversed one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Nondegenerate
import Canon.Lemmas.QuantisationTheory.BVBFV.StateMembers
import Canon.Lemmas.FieldTheoryResults.BVBFV.GaussianPairing

/-!
# The states of the reversed manifold

Two states of a closed polarised manifold and of the reversed one have exactly one pairing, and only
states without principal part are paired to zero with all states.

## Main results

* `FieldTheoryResults.BVBFV.existsUnique_isGaussianPairing`
* `FieldTheoryResults.BVBFV.isPrincipalState_zero_of_forall_isGaussianPairing`
-/

open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} [Fintype ι] {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}
  {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}

/-- **Two states have exactly one pairing.** -/
theorem existsUnique_isGaussianPairing (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    {G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ}
    (hG : G ∈ stateSpace ι aPartᶜ Empty Empty.elim (-oN)) : ∃! z, IsGaussianPairing oN F G z := by
  rw [stateSpace_neg] at hG
  obtain ⟨z, hz⟩ := exists_isGaussianPairing hA hF hG
  exact ⟨z, hz, fun z' hz' => hz'.unique hA hz⟩

/-- **A state paired to zero with all states in one degree has no principal part there.** -/
theorem isPrincipalPart_zero_of_forall_isGaussianPairing (hn : 1 ≤ n) (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    (h : ∀ G ∈ stateSpace ι aPartᶜ Empty Empty.elim (-oN), ∀ z,
      IsGaussianPairing oN F G z → z k = 0)
    (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ) : IsPrincipalPart oN F [] b i e 0 := by
  refine (isPrincipalPart_zero_iff hA ((hF.2.2 [] k _).2 e)).2 fun q β hβ => by_contra fun hne => ?_
  obtain ⟨G, hG, z, hz, hp⟩ := exists_pairing_ne_zero hn hA hF β hβ fun h0 => hne
    ((congrArg (fun x : LaurentSeries ℂ => x.coeff e) h0).trans HahnSeries.coeff_zero)
  exact hz (h G (by rwa [stateSpace_neg]) z ((isGaussianPairing_iff hA hF hG).2 hp))

/-- **A state paired to zero with all states has no principal part.** -/
theorem isPrincipalState_zero_of_forall_isGaussianPairing (hn : 1 ≤ n) (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    (h : ∀ G ∈ stateSpace ι aPartᶜ Empty Empty.elim (-oN), ∀ z,
      IsGaussianPairing oN F G z → z = 0) : IsPrincipalState oN F 0 :=
  fun r k b i e => by
    obtain rfl : r = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => x.1.2.2.elim
    exact isPrincipalPart_zero_of_forall_isGaussianPairing hn hA hF
      (fun G hG z hz => congrFun (h G hG z hz) k) b i e

end FieldTheoryResults.BVBFV
