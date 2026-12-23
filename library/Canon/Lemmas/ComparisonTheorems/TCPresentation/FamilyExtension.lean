/-
Families with prescribed values along an injective map.
-/
import Mathlib.Data.Set.Function

/-!
# Families with prescribed values along an injective map

* `ComparisonTheorems.TCPresentation.exists_extend_of_injective`
-/

namespace ComparisonTheorems.TCPresentation

/-- A family with prescribed values along an injective map. -/
theorem exists_extend_of_injective {Q X : Type*} {W : X → Type*} (hW : ∀ x, Nonempty (W x))
    {ι : Q → X} (hι : Function.Injective ι) (w₀ : ∀ q, W (ι q)) :
    ∃ w : ∀ x, W x, ∀ q, w (ι q) = w₀ q := by
  have key : ∀ x, ∃ y : W x, ∀ q (h : ι q = x), y = h ▸ w₀ q := by
    intro x
    by_cases h : ∃ q, ι q = x
    · obtain ⟨q, rfl⟩ := h
      exact ⟨w₀ q, fun q' h' => by obtain rfl := hι h'; rfl⟩
    · exact ⟨(hW x).some, fun q h' => absurd ⟨q, h'⟩ h⟩
  choose w hw using key
  exact ⟨w, fun q => hw _ q rfl⟩

end ComparisonTheorems.TCPresentation
