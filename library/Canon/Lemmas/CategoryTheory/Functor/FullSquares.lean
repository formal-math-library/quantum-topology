import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Functors that are full on the maps out of an object

In a square of functors, one side is full on the maps out of an object if the opposite side is.
-/

namespace CategoryTheory.Functor

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']

/-- In a square with an essentially surjective functor `E` and a full functor `E'`, if `P` is full
on the maps out of an object, the opposite functor `P'` is full on those out of its value. -/
theorem exists_map_eq_of_comp_iso {E : A ⥤ A'} {P : A ⥤ B} {P' : A' ⥤ B'} {E' : B ⥤ B'}
    (i : E ⋙ P' ≅ P ⋙ E') [E.EssSurj] [E'.Full] {a : A}
    (h : ∀ {v : A} (η : P.obj a ⟶ P.obj v), ∃ ζ, P.map ζ = η) {a' v : A'} (j : a' ≅ E.obj a)
    (η : P'.obj a' ⟶ P'.obj v) : ∃ ζ, P'.map ζ = η := by
  let e := E.objObjPreimageIso v
  obtain ⟨ζ, hζ⟩ := h (E'.preimage (i.inv.app a ≫ P'.map j.inv ≫ η ≫ P'.map e.inv ≫ i.hom.app _))
  refine ⟨j.hom ≫ E.map ζ ≫ e.hom, ?_⟩
  have h' : P'.map (E.map ζ) = P'.map j.inv ≫ η ≫ P'.map e.inv := by
    rw [← cancel_mono (i.hom.app _)]
    exact (i.hom.naturality ζ).trans (by simp [hζ])
  rw [P'.map_comp, P'.map_comp, h', Category.assoc, Category.assoc, ← P'.map_comp_assoc,
    ← P'.map_comp, j.hom_inv_id, e.inv_hom_id, P'.map_id, P'.map_id, Category.id_comp,
    Category.comp_id]

end CategoryTheory.Functor
