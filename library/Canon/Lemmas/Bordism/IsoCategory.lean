import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The groupoid of isomorphisms of a symmetric monoidal category
-/

universe v u

open CategoryTheory MonoidalCategory

namespace AdditionalLemmas

/-- The objects of `C`, with the isomorphisms alone as morphisms. -/
def IsoCat (C : Type u) : Type u := C

namespace IsoCat

variable {C : Type u} [Category.{v} C]

instance : Category.{v} (IsoCat C) where
  Hom A B := @Iso C _ A B
  id A := Iso.refl (C := C) A
  comp f g := Iso.trans (C := C) f g
  id_comp := Iso.refl_trans (C := C)
  comp_id := Iso.trans_refl (C := C)
  assoc := Iso.trans_assoc (C := C)

/-- An isomorphism is one among isomorphisms. -/
def mk {A B : C} (e : A ≅ B) : @Iso (IsoCat C) _ A B :=
  ⟨e, e.symm, e.self_symm_id, e.symm_self_id⟩

variable [MonoidalCategory C]

instance : MonoidalCategory (IsoCat C) where
  tensorObj A B := tensorObj (C := C) A B
  whiskerLeft A _ _ f := whiskerLeftIso (C := C) A f
  whiskerRight f A := whiskerRightIso (C := C) f A
  tensorHom f g := tensorIso (C := C) f g
  tensorUnit := 𝟙_ C
  associator A B D := mk (associator (C := C) A B D)
  leftUnitor A := mk (leftUnitor (C := C) A)
  rightUnitor A := mk (rightUnitor (C := C) A)
  tensorHom_def f g := Iso.ext (C := C) (tensorHom_def f.hom g.hom)
  id_tensorHom_id A B := Iso.ext (C := C) (id_tensorHom_id (C := C) A B)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    Iso.ext (C := C) (tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
  whiskerLeft_id A B := Iso.ext (C := C) (whiskerLeft_id (C := C) A B)
  id_whiskerRight A B := Iso.ext (C := C) (id_whiskerRight (C := C) A B)
  associator_naturality f₁ f₂ f₃ :=
    Iso.ext (C := C) (associator_naturality f₁.hom f₂.hom f₃.hom)
  leftUnitor_naturality f := Iso.ext (C := C) (leftUnitor_naturality f.hom)
  rightUnitor_naturality f := Iso.ext (C := C) (rightUnitor_naturality f.hom)
  pentagon A B D E := Iso.ext (C := C) (pentagon (C := C) A B D E)
  triangle A B := Iso.ext (C := C) (triangle (C := C) A B)

instance [SymmetricCategory C] : SymmetricCategory (IsoCat C) where
  braiding A B := mk (C := C) (BraidedCategory.braiding (C := C) A B)
  braiding_naturality_right A _ _ f :=
    Iso.ext (C := C) (BraidedCategory.braiding_naturality_right (C := C) A f.hom)
  braiding_naturality_left f A :=
    Iso.ext (C := C) (BraidedCategory.braiding_naturality_left f.hom A)
  hexagon_forward A B D := Iso.ext (C := C) (BraidedCategory.hexagon_forward (C := C) A B D)
  hexagon_reverse A B D := Iso.ext (C := C) (BraidedCategory.hexagon_reverse (C := C) A B D)
  symmetry A B := Iso.ext (C := C) (SymmetricCategory.symmetry (C := C) A B)

end IsoCat

end AdditionalLemmas
