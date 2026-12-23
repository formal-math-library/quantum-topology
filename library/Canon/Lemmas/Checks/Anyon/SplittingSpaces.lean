/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.Anyon.Diagrams

/-!
# The pentagon and the hexagon equations on splitting spaces

F-symbols and R-symbols for fusion rules without multiplicities are always the matrix entries of
linear maps between splitting spaces, which are lines or zero. The pentagon equation holds exactly
when the pentagon diagram of these maps commutes, and the hexagon equations hold exactly when there
are exchange maps with which both hexagon diagrams commute.

## Main results

* `Checks.Anyon.exists_pentagon_iff_diagram`
* `Checks.Anyon.exists_hexagon_iff_diagram`
-/

open Anyon

open scoped TensorProduct

namespace Checks.Anyon

variable {M : Type*} {N : M → M → M → Prop} {R : M → M → M → ℂ} {V : M → M → M → Type*}
  [∀ a b c, NormedAddCommGroup (V a b c)] [∀ a b c, InnerProductSpace ℂ (V a b c)]
  {v : ∀ a b c, V a b c}

/-- Exchange maps with given R-symbols exist. -/
theorem exists_exchange (hv : IsSplittingBasis N v)
    (hR : ∀ a b c, N a b c → N b a c ∧ R a b c ≠ 0) :
    ∃ ρ : ∀ a b c, V a b c ≃ₗ[ℂ] V b a c,
      ∀ a b c, N a b c → ρ a b c (v a b c) = R a b c • v b a c := by
  have key (a b c : M) : ∃ ρ : V a b c ≃ₗ[ℂ] V b a c,
      N a b c → ρ (v a b c) = R a b c • v b a c := by
    by_cases h : N a b c
    · have h' := hR a b c h
      have hn {a b c : M} (h : N a b c) : v a b c ≠ 0 :=
        norm_ne_zero_iff.1 ((hv a b c).2.1 h ▸ one_ne_zero)
      let e {a b c : M} (h : N a b c) : ℂ ≃ₗ[ℂ] V a b c :=
        LinearEquiv.toSpanNonzeroSingleton ℂ _ (v a b c) (hn h) ≪≫ₗ .ofTop _ (hv a b c).1
      have he {a b c : M} (h : N a b c) (z : ℂ) : e h z = z • v a b c := rfl
      refine ⟨(e h).symm ≪≫ₗ .smulOfNeZero ℂ ℂ _ h'.2 ≪≫ₗ e h'.1, fun _ => ?_⟩
      have h₁ : (e h).symm (v a b c) = 1 :=
        (e h).symm_apply_eq.2 ((he h 1).trans (one_smul _ _)).symm
      simp [h₁, he]
    · have hs {a b c : M} (h : ¬ N a b c) : Subsingleton (V a b c) :=
        (Submodule.subsingleton_iff ℂ).1 <| subsingleton_of_bot_eq_top <| by
          rw [← (hv a b c).1, (hv a b c).2.2 h, Submodule.span_zero_singleton]
      have := hs h
      have := hs fun h' => h (hR b a c h').1
      exact ⟨0, fun h' => (h h').elim⟩
  exact ⟨fun a b c => (key a b c).choose, fun a b c => (key a b c).choose_spec⟩

variable [Fintype M] [∀ a b c, Decidable (N a b c)]

/-- **The pentagon equation.** F-symbols are the matrix entries of associativity maps between
splitting spaces, and they satisfy the pentagon equation if and only if the pentagon diagram of
these maps commutes. -/
theorem exists_pentagon_iff_diagram (F : M → M → M → M → M → M → ℂ) :
    ∃ (v : ∀ a b c, line (N a b c))
      (Φ : ∀ a b c u e f, line (N a b e) ⊗[ℂ] line (N e c u) →ₗ[ℂ]
        line (N a f u) ⊗[ℂ] line (N b c f)),
      IsSplittingBasis N v ∧ IsAssociativity N F v Φ ∧
        (Pentagon N F ↔ ∀ x y z w u p q s t : M,
          pentagonUpper Φ x y z w u p q s t = ∑ r, pentagonLower Φ x y z w u p q r s t) := by
  obtain ⟨v, Φ, hv, hΦ⟩ := exists_isAssociativity N F
  exact ⟨v, Φ, hv, hΦ, pentagon_iff_diagram hv hΦ⟩

/-- **The hexagon equations.** F-symbols are the matrix entries of associativity maps between
splitting spaces. R-symbols satisfy the hexagon equations with them if and only if they are the
matrix entries of exchange maps with which the two hexagon diagrams commute, the one of the
counterclockwise exchanges and the one of their inverses. -/
theorem exists_hexagon_iff_diagram (F : M → M → M → M → M → M → ℂ) :
    ∃ (v : ∀ a b c, line (N a b c))
      (Φ : ∀ a b c u e f, line (N a b e) ⊗[ℂ] line (N e c u) →ₗ[ℂ]
        line (N a f u) ⊗[ℂ] line (N b c f)),
      IsSplittingBasis N v ∧ IsAssociativity N F v Φ ∧ ∀ R : M → M → M → ℂ,
        Hexagon N F R ↔ ∃ ρ : ∀ a b c, line (N a b c) ≃ₗ[ℂ] line (N b a c),
          (∀ a b c, N a b c → ρ a b c (v a b c) = R a b c • v b a c) ∧
          (∀ x y z u p q : M, hexagonUpper Φ (fun a b c => (ρ a b c).toLinearMap) x y z u p q =
            ∑ r, hexagonLower Φ (fun a b c => (ρ a b c).toLinearMap) x y z u p q r) ∧
          ∀ x y z u p q : M, hexagonUpper Φ (fun a b c => (ρ b a c).symm.toLinearMap) x y z u p q =
            ∑ r, hexagonLower Φ (fun a b c => (ρ b a c).symm.toLinearMap) x y z u p q r := by
  obtain ⟨v, Φ, hv, hΦ⟩ := exists_isAssociativity N F
  refine ⟨v, Φ, hv, hΦ, fun R => ⟨fun h => ?_, fun ⟨ρ, hρ, h⟩ =>
    (hexagon_iff_diagram hv hΦ ρ hρ).2 h⟩⟩
  obtain ⟨ρ, hρ⟩ := exists_exchange hv h.1
  exact ⟨ρ, hρ, (hexagon_iff_diagram hv hΦ ρ hρ).1 h⟩

end Checks.Anyon
