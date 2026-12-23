import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Retracts in the pseudo-abelian completion

## Main results

* `CategoryTheory.Idempotents.Karoubi.exists_retract_of_sums`: if every finite family of objects of
  a preadditive category lies as orthogonal retracts in one object, then every object of the
  pseudo-abelian completion is a retract of an object of the category.
-/

namespace CategoryTheory.Idempotents.Karoubi

variable {D : Type*} [Category* D] [Preadditive D]

theorem exists_retract_of_sums
    (h : ∀ (ι : Type) [Fintype ι] (V : ι → D), ∃ (W : D) (i : ∀ j, V j ⟶ W) (r : ∀ j, W ⟶ V j),
      (∀ j, i j ≫ r j = 𝟙 _) ∧ ∀ j j', j ≠ j' → i j ≫ r j' = 0) (Y : Karoubi (Mat_ D)) :
    ∃ (W : D) (i : Y ⟶ (Mat_.embedding D ⋙ toKaroubi _).obj W)
      (r : (Mat_.embedding D ⋙ toKaroubi _).obj W ⟶ Y), i ≫ r = 𝟙 Y := by
  obtain ⟨W, i, r, h, h'⟩ := h Y.X.ι Y.X.X
  let i' : Y.X ⟶ (Mat_.embedding D).obj W := fun j _ => i j
  let r' : (Mat_.embedding D).obj W ⟶ Y.X := fun _ j => r j
  have hi : i' ≫ r' = 𝟙 Y.X := by
    ext j j'
    refine (Fintype.sum_unique fun _ : PUnit => i j ≫ r j').trans ?_
    rcases eq_or_ne j j' with rfl | hj
    · rw [Mat_.id_apply_self, h]
    · rw [Mat_.id_apply_of_ne _ _ _ hj, h' _ _ hj]
  refine ⟨W, decompId_i Y ≫ (toKaroubi _).map i', (toKaroubi _).map r' ≫ decompId_p Y, ?_⟩
  rw [Category.assoc, ← Category.assoc ((toKaroubi _).map i'), ← Functor.map_comp, hi,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact (decompId Y).symm

end CategoryTheory.Idempotents.Karoubi
