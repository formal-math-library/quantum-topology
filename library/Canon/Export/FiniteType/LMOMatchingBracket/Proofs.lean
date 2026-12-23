import Canon.Bridge.Proofs.Export.FiniteType.MatchingBracketValue
import Canon.Export.FiniteType.LMOMatchingBracket.Statements
import Canon.LMO.Universal.Proofs

/-!
# Proof of the value of the LMO invariant on brackets of matchings

A bracket is moved, modulo the next step of the filtration, to the configuration on which the
leading value is known.

## Main results

* `Export.component_lmo_matchingBracket_proved`
-/

open scoped Manifold

namespace Export

open Jacobi

/-- The part of degree `n` of the LMO invariant vanishes on the step `2 n + 1` of the filtration
and sends a bracket of a matching of `2 n` Y-graphs, which exists for every matching, to the graph
of the matching.

Route: existence and uniqueness of values and their finite type are
`LMO.omegaSeries_universal_proved`; the value on brackets is the older
`linearCombination_lmo_matchingBracket` argument: `exists_isMatchingBracket`
gives the bracket, and `exists_turned_surgerySum` moves it modulo the step `2 n + 1` to a
configuration valued by
`component_map_surgerySum_matching` (the older `linearCombination_lmo_insertionProduct_slots` with
`leadingValue_neg_one_one`). -/
theorem component_lmo_matchingBracket_proved (n : ℕ) :
    ∃ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      (∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        LMO.IsValue M z ↔ z = Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1))) ∧
      Manifold3.yFiltration ℚ (2 * n + 1) ≤
        LinearMap.ker (GradedCompletion.component (Space.degreePart ℚ) n ∘ₗ Z) ∧
      ∀ (τ : Equiv.Perm (Fin (2 * n) × Fin 3)) (hτ : Function.Involutive τ)
        (hne : ∀ a, τ a ≠ a), (∃ x, IsMatchingBracket τ x) ∧ ∀ x, IsMatchingBracket τ x →
          GradedCompletion.component (Space.degreePart ℚ) n (Z x) = matchingClass ℚ τ hτ hne := by
  obtain ⟨hv, ⟨Z, hZ⟩, hfin⟩ := LMO.omegaSeries_universal_proved
  have hvan : Manifold3.yFiltration ℚ (2 * n + 1) ≤
      LinearMap.ker (GradedCompletion.component (Space.degreePart ℚ) n ∘ₗ Z) := by
    intro x hx
    have h : (GradedCompletion.degreeGE (Space.degreePart ℚ) (2 * n / 2 + 1)).mkQ (Z x) = 0 :=
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ((hfin Z hZ (2 * n)).1 f).2 hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact GradedCompletion.mem_degreeGE.1 h n (by omega)
  refine ⟨Z, fun M hM z => ⟨fun hz => (hZ M hM z hz).symm, ?_⟩, hvan,
    fun τ hτ hne => ⟨exists_isMatchingBracket ⟨hτ, hne⟩,
      fun x hx => component_map_isMatchingBracket hZ hvan hτ hne hx⟩⟩
  rintro rfl
  obtain ⟨z, hz⟩ := hv M hM
  rwa [← hZ M hM z hz] at hz

end Export
