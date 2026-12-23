import Mathlib.Data.Set.Image
import Mathlib.Order.GaloisConnection.Basic

/-!
A map of sets whose direct image on truth-valued sheaves, `s ↦ {y | φ⁻¹(y) ⊆ s}`, has a right adjoint.
-/

namespace ComplementaryLemmas

variable {α β : Type*} {φ : α → β} {r : Set β → Set α}

/-- If `s ↦ {y | φ⁻¹(y) ⊆ s}` has a right adjoint, then `φ` is bijective: the fibres are not empty
since `∅` goes to `∅`, and they have no two points since the whole is the union of its points. -/
theorem bijective_of_kernImage_gc (h : GaloisConnection (Set.kernImage φ) r) :
    Function.Bijective φ := by
  constructor
  · intro x x' hx
    by_contra hne
    have hw (w : α) : Set.kernImage φ {w} ⊆ {φ x}ᶜ := by
      rintro z hz rfl
      exact hne ((hz rfl : x = w).trans (hz hx.symm : x' = w).symm)
    have hu : Set.kernImage φ Set.univ ⊆ {φ x}ᶜ :=
      (h _ _).2 fun w _ => (h _ _).1 (hw w) (Set.mem_singleton w)
    exact hu (fun _ _ => Set.mem_univ _) rfl
  · intro y
    by_contra hy
    have he : Set.kernImage φ ∅ ⊆ {y}ᶜ := (h _ _).2 (Set.empty_subset _)
    exact he (fun x hx => hy ⟨x, hx⟩) rfl

/-- If `s ↦ {y | φ⁻¹(y) ⊆ s}` has a right adjoint, then it is the image. -/
theorem kernImage_eq_image (h : GaloisConnection (Set.kernImage φ) r) (s : Set α) :
    Set.kernImage φ s = φ '' s := by
  obtain ⟨hi, hs⟩ := bijective_of_kernImage_gc h
  ext y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨fun hy => ⟨x, hy rfl, rfl⟩, fun ⟨x', hx', e⟩ x'' e' => hi (e.trans e'.symm) ▸ hx'⟩

end ComplementaryLemmas
