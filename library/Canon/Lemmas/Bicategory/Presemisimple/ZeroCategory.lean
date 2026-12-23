/-
A category all of whose objects are zero objects is semisimple.
-/
import Canon.CategoryTheory.Linear.Semisimple

/-!
# Categories of zero objects are semisimple

A nonempty preadditive category all of whose objects are zero objects is a semisimple category
in the sense of `CategoryTheory.IsSemisimpleCategory`: every object is the direct sum of the
empty family of simple objects, there are no simple objects, every finite family has any object
as its direct sum, and the only idempotents are identities.  A semisimple category is never
empty, since it has a zero object.

## Main results

* `CategoryTheory.isSemisimpleCategory_of_forall_isZero`: a nonempty preadditive category of
  zero objects is semisimple.
* `CategoryTheory.IsSemisimpleCategory.nonempty`: a semisimple category has an object.
-/

namespace CategoryTheory

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a preadditive category all of whose objects are zero objects, any object is a direct sum
of any finite family of objects. -/
theorem exists_bicone_of_forall_isZero (h : ∀ X : C, IsZero X) {J : Type*} [Finite J]
    (f : J → C) (X : C) : ∃ b : Bicone f, Nonempty b.IsBilimit ∧ b.pt = X := by
  classical
  have := Fintype.ofFinite J
  let b : Bicone f :=
    { pt := X
      π := fun _ => 0
      ι := fun _ => 0
      ι_π := fun j j' => (h (f j)).eq_of_src _ _ }
  exact ⟨b, ⟨isBilimitOfTotal b ((h X).eq_of_src _ _)⟩, rfl⟩

/-- A nonempty preadditive category all of whose objects are zero objects is semisimple. -/
theorem isSemisimpleCategory_of_forall_isZero [Nonempty C] (h : ∀ X : C, IsZero X) :
    IsSemisimpleCategory C where
  isSemisimpleObject X := by
    obtain ⟨b, hb, rfl⟩ := exists_bicone_of_forall_isZero h (fun i : Fin 0 => i.elim0) X
    exact ⟨0, _, b, fun i => i.elim0, hb, ⟨Iso.refl _⟩⟩
  comp_ne_zero {X} _ _ _ _ _ _ _ := absurd (h X) (Simple.not_isZero X)
  out n := ⟨fun f => by
    obtain ⟨b, ⟨hb⟩, -⟩ := exists_bicone_of_forall_isZero h f (Classical.arbitrary C)
    exact HasBiproduct.mk ⟨b, hb⟩⟩
  idempotents_split X p _ := ⟨X, 𝟙 X, 𝟙 X, Category.id_comp _, (h X).eq_of_src _ _⟩

open ZeroObject in
/-- A semisimple category has an object. -/
theorem IsSemisimpleCategory.nonempty (h : IsSemisimpleCategory C) : Nonempty C :=
  have := h.toHasFiniteBiproducts
  ⟨(0 : C)⟩

end CategoryTheory
