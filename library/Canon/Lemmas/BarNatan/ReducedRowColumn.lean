/-
Entries of a reduced map in the rows and columns that the homotopies leave alone.
-/
import Canon.Lemmas.BarNatan.ReducedEntry

/-!
# Rows and columns free of the homotopies

The entry of `(1 - h D) ι (1 - D' h')` in a row where `h` vanishes and a column where `h'`
vanishes is the entry of `ι`.

## Main results

* `BarNatan.reducedHom_apply_of_row_col`.
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {S S' : Type} [Fintype S] [Fintype S']
  {X : S → C} {Y : S' → C}

/-- If `h` has no entry out of `s` and `h'` none into `t`, the entry of
`(1 - h D) ι (1 - D' h')` from `s` to `t` is that of `ι`. -/
theorem reducedHom_apply_of_row_col (D h : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩)
    (D' h' : (⟨S', Y⟩ : Mat_ C) ⟶ ⟨S', Y⟩) (ι : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩) {s : S} {t : S'}
    (hs : ∀ u, h s u = 0) (ht : ∀ u, h' u t = 0) : reducedHom D h D' h' ι s t = ι s t := by
  have h1 : ∀ M : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩, (h ≫ M) s t = 0 := fun M => by
    rw [Mat_.comp_apply]
    exact Finset.sum_eq_zero fun u _ => by rw [hs, Limits.zero_comp]
  have h2 : (ι ≫ D' ≫ h') s t = 0 := by
    rw [← Category.assoc, Mat_.comp_apply]
    exact Finset.sum_eq_zero fun u _ => by rw [ht, Limits.comp_zero]
  have e : reducedHom D h D' h' ι =
      ι - ι ≫ D' ≫ h' - h ≫ (D ≫ ι ≫ (𝟙 _ - D' ≫ h')) := by
    unfold reducedHom
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc]
    abel
  rw [e]
  change ι s t - (ι ≫ D' ≫ h') s t - (h ≫ (D ≫ ι ≫ (𝟙 _ - D' ≫ h'))) s t = ι s t
  rw [h1, h2, sub_zero, sub_zero]

end BarNatan
