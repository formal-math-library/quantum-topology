/-
The functor that recognises the empty cobordism.
-/
import Canon.BarNatan.Bracket.DiskCob3
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Data.ZMod.Defs

/-!
# The empty cobordism

Two cobordisms on top of each other are empty exactly when both are empty.  So the function that is
`1` at the empty cobordism and `0` at all others is a functor to a preadditive category.

## Main definitions

* `BarNatan.DiskCob3.emptyFunctor n B`: this functor, with values modulo `n`.
-/

open Set CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {S S' S'' : DiskCob3 B}

open Classical in
/-- `1` for the class of the empty cobordism, and `0` for all other morphisms. -/
def emptyCoeff (n : ℕ) (f : S ⟶ S') : ZMod n := if ∃ h, f = homMk ∅ h then 1 else 0

open Classical in
theorem emptyCoeff_homMk (n : ℕ) {C : Set (ℂ × ℝ)} (hC : IsCobordism S S' C) :
    emptyCoeff n (homMk C hC) = if C = ∅ then 1 else 0 := by
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h, h'⟩
    obtain ⟨H, -, -, -, h1⟩ := homMk_eq_homMk.1 h'
    exact image_eq_empty.1 h1
  · rintro rfl
    exact ⟨hC, rfl⟩

theorem emptyCoeff_comp (n : ℕ) (f : S ⟶ S') (g : S' ⟶ S'') :
    emptyCoeff n (f ≫ g) = emptyCoeff n g * emptyCoeff n f := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  obtain ⟨D, hD, rfl⟩ := exists_eq_homMk g
  simp only [homMk_comp_homMk, emptyCoeff_homMk, stack_eq, union_empty_iff, image_eq_empty]
  split_ifs <;> simp_all

/-- The functor that takes the empty cobordism to `1` and all other cobordisms to `0`. -/
def emptyFunctor (n : ℕ) (B : Set ℂ) :
    DiskCob3 B ⥤ Idempotents.Karoubi (SingleObj (ZMod n)) where
  obj S := ⟨SingleObj.star _, emptyCoeff n (𝟙 S), by
    rw [SingleObj.comp_as_mul, ← emptyCoeff_comp, Category.id_comp]⟩
  map {S S'} f := ⟨emptyCoeff n f, by
    show emptyCoeff n (𝟙 S') * emptyCoeff n f * emptyCoeff n (𝟙 S) = emptyCoeff n f
    rw [← emptyCoeff_comp, ← emptyCoeff_comp, Category.id_comp, Category.comp_id]⟩
  map_id _ := rfl
  map_comp f g := Idempotents.Karoubi.hom_ext _ _ (emptyCoeff_comp n f g)

theorem emptyFunctor_map_eq_zero (n : ℕ) {C : Set (ℂ × ℝ)} (hC : IsCobordism S S' C) (h : C ≠ ∅) :
    (emptyFunctor n B).map (homMk C hC) = 0 := by
  classical
  exact Idempotents.Karoubi.hom_ext _ _ ((emptyCoeff_homMk n hC).trans (if_neg h))

end BarNatan.DiskCob3
