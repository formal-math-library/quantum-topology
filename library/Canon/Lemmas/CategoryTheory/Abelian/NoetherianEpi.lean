import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-!
# Epimorphisms from a noetherian object to itself

## Main results

* `CategoryTheory.isIso_of_epi_of_isNoetherianObject`: they are isomorphisms.
-/

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

/-- An epimorphism from a noetherian object to itself is an isomorphism. -/
theorem isIso_of_epi_of_isNoetherianObject {X : C} [IsNoetherianObject X] (f : X ⟶ X) [Epi f] :
    IsIso f := by
  let φ : End X := f
  have hφ (n : ℕ) : Epi (φ ^ n : End X) := by
    induction n with
    | zero => exact inferInstanceAs (Epi (𝟙 X))
    | succ n ih =>
      rw [pow_succ]
      exact epi_comp (C := C) f (φ ^ n : End X)
  have hle (n : ℕ) : kernelSubobject (φ ^ n : End X) ≤ kernelSubobject (φ ^ (n + 1) : End X) := by
    rw [pow_succ']
    exact kernelSubobject_comp_le (φ ^ n : End X) f
  obtain ⟨n, hn⟩ := monotone_chain_condition_of_isNoetherianObject
    ⟨fun n ↦ kernelSubobject (φ ^ n : End X), monotone_nat_of_le_succ hle⟩
  have : Mono f := (Preadditive.mono_iff_cancel_zero f).2 fun A a ha ↦ by
    have := hφ n
    obtain ⟨B, π, _, x, hx⟩ :=
      (epi_iff_surjective_up_to_refinements (φ ^ n : End X)).1 inferInstance a
    have h₁ : x ≫ (φ ^ (n + 1) : End X) = 0 := by
      rw [pow_succ']
      change x ≫ (φ ^ n : End X) ≫ f = 0
      rw [← Category.assoc, ← hx, Category.assoc, ha, comp_zero]
    have h₂ : (kernelSubobject (φ ^ n : End X)).Factors x :=
      Eq.mpr (congrArg (Subobject.Factors · x) (hn (n + 1) n.le_succ))
        (kernelSubobject_factors _ _ h₁)
    rw [← cancel_epi π, comp_zero, hx]
    exact (kernelSubobject_factors_iff _ _).1 h₂
  exact isIso_of_mono_of_epi f

end CategoryTheory
