/-
The vector space of a decorated surface is that of the universal construction.
-/
import Canon.Lemmas.Checks.CGPCobordism.Proofs.GradedStateSpace

/-!
# The universal construction

## Main result

* `CGP.StateSpace.exists_pairing_mk_eq_zero_iff`: the vector space `V(S)` of a decorated surface is
  the span of the decorated cobordisms to `S` modulo the right kernel of the pairing that `Z` gives.
-/

namespace CGP

open Checks.CGPCobordism

/-- **The universal construction.**  For `r ≥ 2` not divisible by `4` there is a pairing of the
decorated cobordisms `N` from `S` to surfaces without points with the decorated cobordisms `M` from
surfaces without points to `S`, whose value is that of `Z` on the gluing `N ∘ M`, and a linear
combination of cobordisms `M` is zero in `V(S)` exactly when its pairing with every `N` is zero. -/
theorem StateSpace.exists_pairing_mk_eq_zero_iff {r : ℕ} [NeZero r] (h2 : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    (S : DecoratedSurface r) :
    ∃ p : Cofilling S → Filling S → ℂ,
      (∀ (N : Cofilling S) (M : Filling S) (X : DecoratedCobordism M.1.1 N.1.1),
        M.2.IsGluing N.2 X → X.IsValue (p N M)) ∧
      ∀ x : Filling S →₀ ℂ, StateSpace.mk x = 0 ↔ ∀ N, (x.sum fun M a => a * p N M) = 0 := by
  have key : ∀ (N : Cofilling S) (x : Filling S →₀ ℂ), valueForm N.1.2 N.2 (StateSpace.mk x) =
      x.sum fun M a => a * valueForm N.1.2 N.2 (@StateSpace.of r _ S M.1.1 M.1.2 M.2) := by
    intro N x
    rw [StateSpace.mk, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun M _ => map_smul _ _ _
  refine ⟨fun N M => valueForm N.1.2 N.2 (@StateSpace.of r _ S M.1.1 M.1.2 M.2),
    fun N M X hX => ?_, fun x => ⟨fun h N => ?_, fun h => ?_⟩⟩
  · have := M.1.2
    exact valueForm_of h2 h4 N.1.2 N.2 hX
  · rw [← key N x, h, map_zero]
  · by_contra hx
    obtain ⟨F, hF, N, hN⟩ := exists_valueForm_ne_zero h2 h4 hx
    exact hN ((key ⟨⟨F, hF⟩, N⟩ x).trans (h ⟨⟨F, hF⟩, N⟩))

end CGP
