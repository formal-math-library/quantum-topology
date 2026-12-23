import Canon.Bridge.Proofs.Export.FiniteType.MatchingBracketSpan
import Canon.Export.FiniteType.YFiltrationLeSpanMatchingBracket.Statements

/-!
# Proof that brackets of matchings span the graded pieces

Every matching has a bracket, congruent up to a sign to the configuration of the matching.

## Main results

* `Export.yFiltration_eq_span_matchingBrackets_proved`
-/

namespace Export

/-- Brackets of matchings exist, lie in their step and span it modulo the next.

Route: existence by `exists_isMatchingBracket`, membership by
`mem_yFiltration_of_isMatchingBracket`, spanning by `yFiltration_eq_span_image_sup`, which rests
on the older theorem `yGraphFiltration_le_span_matchingBracket` with its two assumptions proved
(`insertion_respectsWeight`, `map_yFiltration_eq_span_presentedInsertionSums`) through
`presentedSum_matching_mk`; the quotient form is its image under the quotient map. -/
theorem yFiltration_eq_span_matchingBrackets_proved (n : ℕ) :
    (∀ τ : Equiv.Perm (Fin n × Fin 3), Function.Involutive τ → (∀ a, τ a ≠ a) →
      ∃ x, IsMatchingBracket τ x) ∧
    (∀ (τ : Equiv.Perm (Fin n × Fin 3)) (x : Manifold3.HomologySphereClass →₀ ℚ),
      IsMatchingBracket τ x → x ∈ Manifold3.yFiltration ℚ n) ∧
    ∀ b : Equiv.Perm (Fin n × Fin 3) → (Manifold3.HomologySphereClass →₀ ℚ),
      (∀ τ : Equiv.Perm (Fin n × Fin 3), Function.Involutive τ → (∀ a, τ a ≠ a) →
        IsMatchingBracket τ (b τ)) →
        Manifold3.yFiltration ℚ n =
            Submodule.span ℚ (b '' {τ : Equiv.Perm (Fin n × Fin 3) |
              Function.Involutive τ ∧ ∀ a, τ a ≠ a}) ⊔
              Manifold3.yFiltration ℚ (n + 1) ∧
          (Manifold3.yFiltration ℚ n).map (Manifold3.yFiltration ℚ (n + 1)).mkQ =
            Submodule.span ℚ ((fun τ => (Manifold3.yFiltration ℚ (n + 1)).mkQ (b τ)) ''
              {τ : Equiv.Perm (Fin n × Fin 3) | Function.Involutive τ ∧ ∀ a, τ a ≠ a}) := by
  refine ⟨fun τ h h' => exists_isMatchingBracket ⟨h, h'⟩,
    fun τ x h => mem_yFiltration_of_isMatchingBracket h, fun b hb => ?_⟩
  have h := yFiltration_eq_span_image_sup fun τ hτ => hb τ hτ.1 hτ.2
  refine ⟨h, ?_⟩
  conv_lhs => rw [h, Submodule.map_sup, Submodule.map_span, Submodule.mkQ_map_self, sup_bot_eq,
    Set.image_image]

end Export
