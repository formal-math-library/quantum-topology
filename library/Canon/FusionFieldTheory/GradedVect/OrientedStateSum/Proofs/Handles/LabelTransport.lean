/-
Labels of a circle moved along a linear equivalence.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LocalEquations
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Moving the labels of a circle

Let a linear equivalence carry an object `j` to `s`. A selected map `σ : j ⟶ b` with its
retraction, fixed by loops of `b` and universal among the maps they fix, goes to such a map out of
`s`, spanning all maps from `s`. An object without maps from `j` goes to one without maps from
`s`.

## Main results

* `FusionFieldTheory.Handles.hom_eq_zero_of_map`: labels without maps.
* `FusionFieldTheory.Handles.exists_selected_map`: **the selected map and its loops.**
-/

open CategoryTheory

namespace FusionFieldTheory.Handles

variable {C : Type*} [Category C] [Preadditive C] {D : Type*} [Category D] [Preadditive D]
  (T : C ⥤ D) [T.Full] {j : C} {s : D} (e : T.obj j ≅ s)

include e in
/-- An object without maps from `j` goes to one without maps from `s`. -/
theorem hom_eq_zero_of_map [T.Additive] {b : C} (h : ∀ v : j ⟶ b, v = 0) (x : s ⟶ T.obj b) :
    x = 0 := by
  obtain ⟨v, hv⟩ := T.map_surjective (e.hom ≫ x)
  rw [h v, T.map_zero] at hv
  rwa [eq_comm, Preadditive.IsIso.comp_left_eq_zero] at hv

variable [T.Faithful] {k : Type*} [Field k] [Linear k C] [Linear k D] [T.Additive] [T.Linear k]
  {G : Type*} {b : C} {A : G → (b ⟶ b)} {σ : j ⟶ b} {r : b ⟶ j}

include e in
/-- **The selected map and its loops.** A selected map with the retraction and the loops gives
those of the image. -/
theorem exists_selected_map [Mul G] (hσ : σ ≠ 0) (hfac : ∀ v : j ⟶ b, ∃ ρ : j ⟶ j, ρ ≫ σ = v)
    (hr : σ ≫ r = 𝟙 j) (hline : ∀ v : b ⟶ j, ∃ a : k, v = a • r)
    (hfix : ∀ g, σ ≫ A g = σ) (hmul : ∀ g h, A g ≫ A h = A (g * h))
    (huniq : ∀ τ : b ⟶ b, (∀ g, τ ≫ A g = τ) → ∃ ρ : b ⟶ j, ρ ≫ σ = τ) :
    ∃ (σ' : s ⟶ T.obj b) (r' : T.obj b ⟶ s), σ' ≠ 0 ∧ σ' ≫ r' = 𝟙 s ∧
      (∀ x : s ⟶ T.obj b, ∃ a : k, x = a • σ') ∧ (∀ x : T.obj b ⟶ s, ∃ a : k, x = a • r') ∧
      (∀ g, σ' ≫ T.map (A g) = σ') ∧ (∀ g h, T.map (A g) ≫ T.map (A h) = T.map (A (g * h))) ∧
      ∀ τ : T.obj b ⟶ T.obj b, (∀ g, τ ≫ T.map (A g) = τ) →
        ∃ ρ : T.obj b ⟶ s, ρ ≫ σ' = τ := by
  refine ⟨e.inv ≫ T.map σ, T.map r ≫ e.hom, ?_, ?_, fun x => ?_, fun x => ?_, fun g => ?_,
    fun g h => by rw [← T.map_comp, hmul], fun τ hτ => ?_⟩
  · rw [ne_eq, Preadditive.IsIso.comp_left_eq_zero, ← T.map_zero]
    exact fun h => hσ (T.map_injective h)
  · rw [Category.assoc, ← T.map_comp_assoc, hr, T.map_id, Category.id_comp, e.inv_hom_id]
  · obtain ⟨v, hv⟩ := T.map_surjective (e.hom ≫ x)
    obtain ⟨ρ, rfl⟩ := hfac v
    obtain ⟨a, rfl⟩ := exists_eq_smul_id hr hline ρ
    refine ⟨a, ?_⟩
    rw [← cancel_epi e.hom, ← hv, Linear.comp_smul, e.hom_inv_id_assoc, Linear.smul_comp,
      Category.id_comp, T.map_smul]
  · obtain ⟨v, hv⟩ := T.map_surjective (x ≫ e.inv)
    obtain ⟨a, rfl⟩ := hline v
    refine ⟨a, ?_⟩
    rw [← cancel_mono e.inv, ← hv, Linear.smul_comp, Category.assoc, e.hom_inv_id,
      Category.comp_id, T.map_smul]
  · rw [Category.assoc, ← T.map_comp, hfix]
  · obtain ⟨τ', rfl⟩ := T.map_surjective τ
    obtain ⟨ρ, hρ⟩ := huniq τ' fun g => T.map_injective (by rw [T.map_comp, hτ])
    exact ⟨T.map ρ ≫ e.hom, by simp [← hρ]⟩

end FusionFieldTheory.Handles
