import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Subcategories closed under retracts are idempotent complete

If `F : C ⥤ D` is fully faithful, idempotents split in `D` and the essential image of `F` is
closed under retracts, then idempotents split in `C`. For the inclusion of the homotopy category
of a full subcategory, this is how a subcategory of coherent objects cut out by a support
condition is seen to be idempotent complete. Conversely, if idempotents split in `C`, the essential
image is closed under retracts.

* `CategoryTheory.Functor.isIdempotentComplete_of_essImage_retract`: the statement.
* `CategoryTheory.Functor.essImage_of_retract`: the converse.
-/

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

/-- A category fully faithfully embedded in an idempotent complete one, with essential image
closed under retracts, is idempotent complete. -/
theorem isIdempotentComplete_of_essImage_retract [F.Full] [F.Faithful] [IsIdempotentComplete D]
    (h : ∀ (Y : D) (X : C), Retract Y (F.obj X) → F.essImage Y) : IsIdempotentComplete C := by
  refine ⟨fun A p hp => ?_⟩
  obtain ⟨Y, i, e, hie, hei⟩ :=
    IsIdempotentComplete.idempotents_split (F.obj A) (F.map p) (by rw [← F.map_comp, hp])
  obtain ⟨B, ⟨φ⟩⟩ := h Y A { i := i, r := e, retract := hie }
  refine ⟨B, F.preimage (φ.hom ≫ i), F.preimage (e ≫ φ.inv),
    F.map_injective ?_, F.map_injective ?_⟩
  · simp [reassoc_of% hie]
  · simp [hei]

/-- A retract of a value of a fully faithful functor out of an idempotent complete category is a
value. -/
theorem essImage_of_retract [F.Full] [F.Faithful] [IsIdempotentComplete C] {X : C} {Y : D}
    (h : Retract Y (F.obj X)) : F.essImage Y := by
  obtain ⟨Z, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split X (F.preimage (h.r ≫ h.i))
    (F.map_injective (by simp))
  have hF : F.map e ≫ F.map i = h.r ≫ h.i := by rw [← F.map_comp, hei, F.map_preimage]
  refine ⟨Z, ⟨F.map i ≫ h.r, h.i ≫ F.map e, ?_, ?_⟩⟩
  · rw [Category.assoc, ← reassoc_of% hF, ← F.map_comp_assoc, hie, ← F.map_comp, hie]
    simp
  · rw [Category.assoc, reassoc_of% hF]
    simp

end CategoryTheory.Functor
