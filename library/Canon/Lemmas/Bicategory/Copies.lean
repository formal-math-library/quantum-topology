/-
Sums of copies of a 2-category.
-/
import Canon.Bicategory.Graded
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Sums of copies of a 2-category

The sum of copies of a 2-category `C`, one copy for every element of `ι`, has the objects of all
copies; the 1-morphisms and the 2-morphisms between two objects of the same copy are those of `C`,
and there are no 1-morphisms between different copies.

* `CategoryTheory.Bicategory.Copies n F`: the part of this sum on the objects `F b` of the copy
  `n b`, for all `b`. It is strict, linear or graded if `C` is.
-/

universe w v u u₁ u₂ uk

namespace CategoryTheory.Bicategory

/-- The sum of copies of the 2-category `C`, one copy for every element of `ι`, with the objects
named by the elements of `B`: the element `b` names the object `F b` of the copy `n b`. -/
structure Copies {B : Type u₁} {ι : Type u₂} {C : Type u} (n : B → ι) (F : B → C) where
  /-- The name of the object. -/
  as : B

namespace Copies

variable {B : Type u₁} {ι : Type u₂} {C : Type u} [Bicategory.{w, v} C] {n : B → ι} {F : B → C}

/-- A 1-morphism between two objects of a sum of copies of `C` is a 1-morphism of `C`, and both
objects lie in the same copy. -/
@[ext]
structure Hom (a b : Copies n F) where
  /-- The 1-morphism of `C`. -/
  hom : F a.as ⟶ F b.as
  /-- The copies agree. -/
  index : n a.as = n b.as

/-- The 2-morphisms are those of `C`. -/
instance (a b : Copies n F) : Category (Hom a b) where
  Hom f g := f.hom ⟶ g.hom
  id f := 𝟙 f.hom
  comp η θ := η ≫ θ

/-- An isomorphism of 1-morphisms of `C` as one of the sum of copies. -/
def isoMk {a b : Copies n F} {f g : Hom a b} (e : f.hom ≅ g.hom) : f ≅ g where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- The sum of copies, with the compositions of `C`. -/
instance : Bicategory (Copies n F) where
  Hom := Hom
  id a := ⟨𝟙 (F a.as), rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, f.index.trans g.index⟩
  whiskerLeft f _ _ η := f.hom ◁ η
  whiskerRight η h := η ▷ h.hom
  associator f g h := isoMk (α_ f.hom g.hom h.hom)
  leftUnitor f := isoMk (λ_ f.hom)
  rightUnitor f := isoMk (ρ_ f.hom)
  whiskerLeft_id _ _ := whiskerLeft_id _ _
  whiskerLeft_comp _ _ _ _ _ _ := whiskerLeft_comp _ _ _
  id_whiskerLeft _ := id_whiskerLeft _
  comp_whiskerLeft _ _ _ _ _ := comp_whiskerLeft _ _ _
  id_whiskerRight _ _ := id_whiskerRight _ _
  comp_whiskerRight _ _ _ := comp_whiskerRight _ _ _
  whiskerRight_id _ := whiskerRight_id _
  whiskerRight_comp _ _ _ := whiskerRight_comp _ _ _
  whisker_assoc _ _ _ _ _ := whisker_assoc _ _ _
  whisker_exchange _ _ := whisker_exchange _ _
  pentagon _ _ _ _ := pentagon _ _ _ _
  triangle _ _ := triangle _ _

/-- An identity along an equality in `C` is one in the sum of copies. -/
theorem eq_eqToIso {a b : Copies n F} {f g : a ⟶ b} (h : f = g) {e : f.hom ≅ g.hom}
    (he : e = eqToIso (congrArg Hom.hom h)) : isoMk e = eqToIso h := by
  subst h he
  rfl

/-- The sum of copies of a strict 2-category is strict. -/
instance [Strict C] : Strict (Copies n F) where
  id_comp f := Hom.ext (Strict.id_comp f.hom)
  comp_id f := Hom.ext (Strict.comp_id f.hom)
  assoc f g h := Hom.ext (Strict.assoc f.hom g.hom h.hom)
  leftUnitor_eqToIso f := eq_eqToIso _ (Strict.leftUnitor_eqToIso f.hom)
  rightUnitor_eqToIso f := eq_eqToIso _ (Strict.rightUnitor_eqToIso f.hom)
  associator_eqToIso f g h := eq_eqToIso _ (Strict.associator_eqToIso f.hom g.hom h.hom)

section Linear

variable [∀ a b : C, Preadditive (a ⟶ b)]

/-- The sums of 2-morphisms are those of `C`. -/
instance (a b : Copies n F) : Preadditive (a ⟶ b) where
  homGroup f g := inferInstanceAs (AddCommGroup (f.hom ⟶ g.hom))
  add_comp f g h := Preadditive.add_comp f.hom g.hom h.hom
  comp_add f g h := Preadditive.comp_add f.hom g.hom h.hom

/-- The degrees of 2-morphisms are those of `C`. -/
instance [Grading C] : Grading (Copies n F) where
  whiskerLeft_add f := LocallyPreadditive.whiskerLeft_add (B := C) f.hom
  add_whiskerRight η θ h := LocallyPreadditive.add_whiskerRight (B := C) η θ h.hom
  deg f g := Grading.deg f.hom g.hom
  isInternal f g := Grading.isInternal f.hom g.hom
  id_mem f := Grading.id_mem f.hom
  comp_mem := Grading.comp_mem
  whiskerLeft_mem f := Grading.whiskerLeft_mem f.hom
  whiskerRight_mem h := Grading.whiskerRight_mem h.hom
  associator_hom_mem f g h := Grading.associator_hom_mem f.hom g.hom h.hom
  leftUnitor_hom_mem f := Grading.leftUnitor_hom_mem f.hom
  rightUnitor_hom_mem f := Grading.rightUnitor_hom_mem f.hom

variable {k : Type uk} [CommRing k] [∀ a b : C, Linear k (a ⟶ b)]

/-- The scalars on 2-morphisms are those of `C`. -/
instance (a b : Copies n F) : Linear k (a ⟶ b) where
  homModule f g := inferInstanceAs (Module k (f.hom ⟶ g.hom))
  smul_comp f g h := Linear.smul_comp f.hom g.hom h.hom
  comp_smul f g h := Linear.comp_smul f.hom g.hom h.hom

/-- The sum of copies of a linear 2-category is linear. -/
instance [BicategoryLinear k C] : BicategoryLinear k (Copies n F) where
  whiskerLeft_add f := BicategoryLinear.whiskerLeft_add (B := C) k f.hom
  whiskerLeft_smul f := BicategoryLinear.whiskerLeft_smul (B := C) f.hom
  add_whiskerRight η θ h := BicategoryLinear.add_whiskerRight (B := C) k η θ h.hom
  smul_whiskerRight r η h := BicategoryLinear.smul_whiskerRight (B := C) r η h.hom

end Linear

end Copies

end CategoryTheory.Bicategory
