/-
Irreducible representations in `SL₂(ℂ)` are those without a common eigenvector.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.TraceKernel
import Canon.Lemmas.Goldman.Product.AbsolutelyIrreducible

/-!
# Irreducible representations in `SL₂(ℂ)`

## Main results

* `ComparisonTheorems.GoldmanBracket.isAbsolutelyIrreducible_toGL_iff`: a representation in `SL₂(ℂ)` is
  irreducible exactly when its values have no common eigenvector.
-/

open Goldman Matrix

namespace ComparisonTheorems.GoldmanBracket

/-- A representation in `SL₂(ℂ)` is irreducible exactly when its values have no common
eigenvector. -/
theorem isAbsolutelyIrreducible_toGL_iff {π : Type*} [Group π]
    (φ : π →* SpecialLinearGroup (Fin 2) ℂ) :
    IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp φ) ↔
      ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (φ γ).1 *ᵥ v = t • v := by
  rw [isAbsolutelyIrreducible_iff_span]
  refine ⟨?_, fun h => ⟨two_pos, span_range_eq_top h⟩⟩
  rintro ⟨-, h⟩ ⟨v, hv, hφ⟩
  have hall : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, ∃ t : ℂ, X *ᵥ v = t • v := fun X => by
    have hX : X ∈ Submodule.span ℂ (Set.range fun γ => (φ γ).1) := h ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨γ, rfl⟩ := hX
      exact hφ γ
    | zero => exact ⟨0, by rw [zero_mulVec, zero_smul]⟩
    | add X Y _ _ hX hY =>
      obtain ⟨s, hs⟩ := hX
      obtain ⟨t, ht⟩ := hY
      exact ⟨s + t, by rw [add_mulVec, hs, ht, add_smul]⟩
    | smul r X _ hX =>
      obtain ⟨s, hs⟩ := hX
      exact ⟨r * s, by rw [smul_mulVec, hs, smul_smul]⟩
  obtain ⟨s, hs⟩ := hall !![0, 1; 0, 0]
  obtain ⟨t, ht⟩ := hall !![0, 0; 1, 0]
  have h1 : v 1 = s * v 0 := by simpa [mulVec, dotProduct] using congrFun hs 0
  have h2 : 0 = s * v 1 := by simpa [mulVec, dotProduct, -zero_eq_mul] using congrFun hs 1
  have h3 : v 0 = t * v 1 := by simpa [mulVec, dotProduct] using congrFun ht 1
  have h4 : v 1 = 0 := mul_self_eq_zero.1 (by linear_combination v 1 * h1 - v 0 * h2)
  exact hv (funext fun i => by fin_cases i <;> simp [h3, h4])

end ComparisonTheorems.GoldmanBracket
