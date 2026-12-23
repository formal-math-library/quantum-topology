import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.PUnit

universe v₁ v₂ u₁ u₂

open CategoryTheory

namespace AnyonBasicFurtherChecks

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The base library's data-valued `CategoryTheory.Functor.FullyFaithful F` has a witness exactly
when `F` is bijective on every hom-set, which is the source's definition of a fully faithful
functor (Milne, p. 267). The backward direction builds the `preimage` field from the inverse
of the bijection. Choice: the source quantifies over objects `a, a'` of `A`; here `X Y : C`,
in any universes of objects and morphisms.
Catalogue: nt-def-fully-faithful-functor. -/
theorem nonempty_fullyFaithful_iff_map_bijective (F : C ⥤ D) :
    Nonempty F.FullyFaithful ↔
      ∀ X Y : C, Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  constructor
  · rintro ⟨hF⟩ X Y
    exact hF.map_bijective X Y
  · intro h
    exact ⟨{ preimage := fun {X Y} f => (Equiv.ofBijective _ (h X Y)).symm f
             map_preimage := fun {X Y} f => (Equiv.ofBijective _ (h X Y)).apply_symm_apply f
             preimage_map := fun {X Y} f => (Equiv.ofBijective _ (h X Y)).symm_apply_apply f }⟩

/-- The data of `CategoryTheory.Functor.FullyFaithful F` adds nothing to the passage's predicate:
its `preimage` is the inverse of the bijection `F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)`.
Catalogue: nt-def-fully-faithful-functor. -/
theorem fullyFaithful_preimage_eq (F : C ⥤ D) (hF : F.FullyFaithful) {X Y : C}
    (f : F.obj X ⟶ F.obj Y) :
    hF.preimage f = (Equiv.ofBijective _ (hF.map_bijective X Y)).symm f := by
  apply (Equiv.ofBijective _ (hF.map_bijective X Y)).injective
  simp

/-- The base library's `CategoryTheory.Functor.Full` (surjectivity clause) and
`CategoryTheory.Functor.Faithful` (injectivity clause) together are the passage's notion: their
conjunction holds exactly when `CategoryTheory.Functor.FullyFaithful F` has a witness.
Catalogue: nt-def-fully-faithful-functor. -/
theorem nonempty_fullyFaithful_iff_full_and_faithful (F : C ⥤ D) :
    Nonempty F.FullyFaithful ↔ F.Full ∧ F.Faithful := by
  constructor
  · rintro ⟨hF⟩
    exact ⟨hF.full, hF.faithful⟩
  · rintro ⟨_, _⟩
    exact ⟨.ofFullyFaithful F⟩

/-- A value: the functor `Discrete Bool ⥤ Discrete PUnit` is not fully faithful, since
`Hom(true, false)` is empty while `Hom(⋆, ⋆)` is not: `CategoryTheory.Functor.FullyFaithful`
is not inhabited at every functor. Catalogue: nt-def-fully-faithful-functor. -/
theorem not_nonempty_fullyFaithful_star_discreteBool :
    ¬ Nonempty (Functor.star (Discrete Bool)).FullyFaithful := by
  rw [nonempty_fullyFaithful_iff_map_bijective]
  intro h
  obtain ⟨f, -⟩ := (h ⟨true⟩ ⟨false⟩).2 (𝟙 _)
  simpa using Discrete.eq_of_hom f

/-- A value: the identity functor is fully faithful, by the passage's criterion.
Catalogue: nt-def-fully-faithful-functor. -/
theorem nonempty_fullyFaithful_id : Nonempty (𝟭 C).FullyFaithful :=
  (nonempty_fullyFaithful_iff_map_bijective (𝟭 C)).2 fun _ _ => Function.bijective_id

end AnyonBasicFurtherChecks
