/-
Brackets of matchings span the graded pieces of the filtration by Y-graphs.
-/
import Canon.Export.FiniteType.MatchingBracket

/-!
# Matchings and the graded pieces of the filtration by Y-graphs

Modulo the next step, the step `n` of the filtration is spanned by one bracket for each matching
of the legs of `n` Y-graphs.
-/

namespace Export

/-- **Matched Y-graph brackets span the graded pieces.** A perfect matching of the `3 n` legs of
`n` Y-graphs is a fixed-point-free involution of them. Every matching has a bracket, each of
these lies in the step `F_n` of the filtration by Y-graphs, and for any choice `b τ` of a bracket
for each matching `τ`,

* `F_n` is contained in the span of the `b τ` plus `F_{n+1}`, and is equal to it;
* equivalently, the images of the `b τ` span the quotient `F_n / F_{n+1}`.

Catalogue: qt-thm-w-export-ygraphfiltration-le-span-matchingbracket
Convention: that brackets of inserted Y-graphs span `F_n` and that insertions respect weights are theorems, so neither is assumed; the quotient is the image of `F_n` in the quotient of the whole space by `F_{n+1}`. -/
theorem yFiltration_eq_span_matchingBrackets (n : ℕ) :
    (∀ τ : Equiv.Perm (Fin n × Fin 3), Function.Involutive τ → (∀ a, τ a ≠ a) →
      ∃ x, IsMatchingBracket τ x) ∧
    (∀ (τ : Equiv.Perm (Fin n × Fin 3)) (x : Manifold3.HomologySphereClass →₀ ℚ),
      IsMatchingBracket τ x → x ∈ Manifold3.yFiltration ℚ n) ∧
    ∀ b : Equiv.Perm (Fin n × Fin 3) → (Manifold3.HomologySphereClass →₀ ℚ),
      (∀ τ : Equiv.Perm (Fin n × Fin 3), Function.Involutive τ → (∀ a, τ a ≠ a) →
        IsMatchingBracket τ (b τ)) →
        Manifold3.yFiltration ℚ n =
            Submodule.span ℚ (b '' {τ : Equiv.Perm (Fin n × Fin 3) | Function.Involutive τ ∧ ∀ a, τ a ≠ a}) ⊔
              Manifold3.yFiltration ℚ (n + 1) ∧
          (Manifold3.yFiltration ℚ n).map (Manifold3.yFiltration ℚ (n + 1)).mkQ =
            Submodule.span ℚ ((fun τ => (Manifold3.yFiltration ℚ (n + 1)).mkQ (b τ)) ''
              {τ : Equiv.Perm (Fin n × Fin 3) | Function.Involutive τ ∧ ∀ a, τ a ≠ a}) :=
  sorry

end Export
