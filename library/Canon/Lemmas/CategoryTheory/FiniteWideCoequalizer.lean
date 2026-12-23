/-
Wide coequalizers of finite families of parallel morphisms.
-/
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers

/-!
# Wide coequalizers of finite families

The indexing category of the wide coequalizer of a finite family of parallel morphisms is a
finite category, so a category with finite colimits has these wide coequalizers.

* `CategoryTheory.Limits.hasWideCoequalizer_of_hasFiniteColimits`: in a category with finite
  colimits, every finite family of parallel morphisms has a wide coequalizer.
* `CategoryTheory.Limits.wideCoequalizer.isIso_π_of_forall_eq_id`: the wide coequalizer of a
  family of identities is the object itself.
-/

namespace CategoryTheory.Limits

open WalkingParallelFamily

universe v u

/-- The morphisms between two objects of the indexing category of a finite family of parallel
morphisms are finitely many: the identities and one morphism for each index. -/
theorem WalkingParallelFamily.finite_hom {J : Type} [Finite J] (X Y : WalkingParallelFamily J) :
    Finite (X ⟶ Y) := by
  let f : WalkingParallelFamily.Hom J X Y → Option J := fun h =>
    match h with
    | .id _ => none
    | .line j => some j
  refine Finite.of_injective f ?_
  intro a b hab
  cases a <;> cases b <;> simp_all [f]

/-- The indexing category of a finite family of parallel morphisms is a finite category. -/
@[instance_reducible]
noncomputable def WalkingParallelFamily.finCategory {J : Type} [Finite J] :
    FinCategory (WalkingParallelFamily J) where
  fintypeObj := ⟨{zero, one}, by rintro (_ | _) <;> simp⟩
  fintypeHom X Y :=
    haveI := WalkingParallelFamily.finite_hom X Y
    Fintype.ofFinite _

variable {C : Type u} [Category.{v} C]

/-- In a category with finite colimits every finite family of parallel morphisms has a wide
coequalizer. -/
instance hasWideCoequalizer_of_hasFiniteColimits [HasFiniteColimits C] {J : Type} [Finite J]
    {X Y : C} (f : J → (X ⟶ Y)) : HasWideCoequalizer f :=
  letI := WalkingParallelFamily.finCategory (J := J)
  inferInstanceAs (HasColimit (parallelFamily f))

/-- The wide coequalizer of a nonempty family of identities is the object itself: the
projection is an isomorphism. -/
theorem wideCoequalizer.isIso_π_of_forall_eq_id {J : Type*} [Nonempty J] {X : C}
    (f : J → (X ⟶ X)) [HasWideCoequalizer f] (hf : ∀ j, f j = 𝟙 X) :
    IsIso (wideCoequalizer.π f) := by
  refine ⟨wideCoequalizer.desc (𝟙 X) (fun j₁ j₂ => by rw [hf j₁, hf j₂]), ?_, ?_⟩
  · exact wideCoequalizer.π_desc _ _
  · apply wideCoequalizer.hom_ext
    rw [wideCoequalizer.π_desc_assoc, Category.comp_id, Category.id_comp]

end CategoryTheory.Limits
