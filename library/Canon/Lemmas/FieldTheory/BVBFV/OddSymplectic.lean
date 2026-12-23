/-
Dual vectors for odd symplectic forms.
-/
import Canon.FieldTheory.BVBFV.OddSymplectic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dual vectors for odd symplectic forms

An odd symplectic form identifies `V (-1 - g)` with the dual of `V g`.
-/

open Module

universe u

namespace BVBFV

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- For an odd symplectic form the map of `V h` to the linear forms on `V g` is injective when
`g + h = -1`. -/
theorem IsOddSymplectic.flip_injective {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
    (hb : IsOddSymplectic b) {g h : ℤ} (hgh : g + h = -1) :
    Function.Injective (b g h).flip := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine hb.2.2.2.2 h w fun k v => ?_
  rcases eq_or_ne k g with rfl | hk
  · rw [hb.2.2.2.1]; exact LinearMap.congr_fun hw v
  · rw [hb.2.2.1 h k (by omega)]; rfl

/-- For an odd symplectic form every linear form is represented, by one vector only. -/
theorem IsOddSymplectic.dualVector_spec {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
    (hb : IsOddSymplectic b) (g : ℤ) (φ : V g →ₗ[ℝ] ℝ) :
    (∀ v, b g (-1 - g) v (dualVector b g φ) = φ v) ∧
      ∀ w, (∀ v, b g (-1 - g) v w = φ v) → w = dualVector b g φ := by
  have := hb.1 g
  have := hb.1 (-1 - g)
  have hi := hb.flip_injective (g := g) (h := -1 - g) (by omega)
  have hi' := hb.flip_injective (g := -1 - g) (h := g) (by omega)
  have h1 := LinearMap.finrank_le_finrank_of_injective hi
  have h2 := LinearMap.finrank_le_finrank_of_injective hi'
  rw [Subspace.dual_finrank_eq] at h1 h2
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]; omega)).1 hi
  obtain ⟨w, hw⟩ := hs φ
  have hspec : ∀ v, b g (-1 - g) v (dualVector b g φ) = φ v :=
    Classical.epsilon_spec (p := fun w => ∀ v, b g (-1 - g) v w = φ v)
      ⟨w, fun v => LinearMap.congr_fun hw v⟩
  exact ⟨hspec, fun w' hw' => hi (LinearMap.ext fun v => (hw' v).trans (hspec v).symm)⟩

end BVBFV
