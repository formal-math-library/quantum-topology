/-
The bicategory with one object, one 1-morphism and one 2-morphism, in arbitrary universes.
-/
import Canon.Bicategory.GradedAdditive
import Canon.CategoryTheory.Bicategory.Linear.Basic

/-!
# The zero bicategory

`ZeroBicat` has one object, one 1-morphism and one 2-morphism, the zero of the zero group.  Its
universes are arbitrary, so that it can stand next to any bicategory.  It is linear over every
field, it is graded additive for its only grading, and the constant pseudofunctor to it from
any bicategory is graded, additive and linear.  Two pseudofunctors to it are equal.
-/

namespace CategoryTheory.Bicategory

universe w v u w' v' u' w'' v'' u'' uk

/-- The type with one element, the object of the zero bicategory.  The universes `v₁` and `w₁`
of the 1-morphisms and of the 2-morphisms are recorded in the type. -/
def ZeroBicat.{w₁, v₁, u₁} : Type u₁ :=
  (fun (_ : Type v₁) (_ : Type w₁) => PUnit.{u₁ + 1}) PUnit PUnit

namespace ZeroBicat

/-- The 1-morphisms of the zero bicategory: one between any two objects. -/
def Hom (_ _ : ZeroBicat.{w, v, u}) : Type v :=
  PUnit.{v + 1}

/-- The category of 1-morphisms of the zero bicategory: one 2-morphism between any two
1-morphisms. -/
instance homCategory (a b : ZeroBicat.{w, v, u}) : Category.{w} (Hom a b) where
  Hom _ _ := PUnit.{w + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The zero bicategory: one 1-morphism and one 2-morphism. -/
instance bicategory : Bicategory.{w, v} ZeroBicat.{w, v, u} where
  Hom a b := Hom a b
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  homCategory a b := homCategory a b
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  leftUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The 2-morphisms of the zero bicategory form the zero group. -/
instance homGroup {a b : ZeroBicat.{w, v, u}} (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  (inferInstance : AddCommGroup PUnit.{w + 1})

/-- The category of 1-morphisms of the zero bicategory is preadditive. -/
instance homPreadditive (a b : ZeroBicat.{w, v, u}) : Preadditive (a ⟶ b) where
  homGroup f g := homGroup f g
  add_comp _ _ _ _ _ _ := rfl
  comp_add _ _ _ _ _ _ := rfl

variable (k : Type uk) [Field k]

/-- The category of 1-morphisms of the zero bicategory is linear over every field. -/
instance homLinear (a b : ZeroBicat.{w, v, u}) : Linear k (a ⟶ b) where
  homModule _ _ := (inferInstance : Module k PUnit.{w + 1})
  smul_comp _ _ _ _ _ _ := rfl
  comp_smul _ _ _ _ _ _ := rfl

/-- The grading of the zero bicategory: its 2-morphism has every degree. -/
@[instance_reducible]
def grading : Grading ZeroBicat.{w, v, u} where
  whiskerLeft_add _ _ _ _ _ := rfl
  add_whiskerRight _ _ _ := rfl
  deg _ _ _ := ⊤
  isInternal _ _ :=
    ⟨fun _ _ _ => DFinsupp.ext fun _ => Subtype.ext (Subsingleton.elim (α := PUnit.{w + 1}) _ _),
      fun _ => ⟨0, rfl⟩⟩
  id_mem _ := AddSubgroup.mem_top _
  comp_mem _ _ := AddSubgroup.mem_top _
  whiskerLeft_mem _ _ _ _ _ _ := AddSubgroup.mem_top _
  whiskerRight_mem _ _ := AddSubgroup.mem_top _
  associator_hom_mem _ _ _ := AddSubgroup.mem_top _
  leftUnitor_hom_mem _ := AddSubgroup.mem_top _
  rightUnitor_hom_mem _ := AddSubgroup.mem_top _

/-- The zero bicategory is graded additive: its 1-morphism is a zero object and a direct sum
of itself with itself. -/
theorem isAdditive : (grading : Grading ZeroBicat.{w, v, u}).IsAdditive where
  hasZeroObject _ _ := ⟨⟨PUnit.unit, (Limits.IsZero.iff_id_eq_zero _).2 rfl⟩⟩
  exists_bicone f _ :=
    ⟨{ pt := f, fst := PUnit.unit, snd := PUnit.unit, inl := PUnit.unit, inr := PUnit.unit
       inl_fst := rfl, inl_snd := rfl, inr_fst := rfl, inr_snd := rfl },
      ⟨Limits.isBinaryBilimitOfTotal _ rfl⟩, ⟨0, AddSubgroup.mem_top _⟩,
      ⟨0, AddSubgroup.mem_top _⟩, ⟨0, AddSubgroup.mem_top _⟩, ⟨0, AddSubgroup.mem_top _⟩⟩

/-- The object of the zero bicategory. -/
def star : ZeroBicat.{w, v, u} :=
  PUnit.unit

/-- The 1-morphism of the zero bicategory. -/
def mor : star.{w, v, u} ⟶ star :=
  PUnit.unit

variable (C : Type u') [Bicategory.{w', v'} C]

/-- The constant pseudofunctor from a bicategory to the zero bicategory. -/
def const : Pseudofunctor C ZeroBicat.{w, v, u} where
  obj _ := star
  map _ := mor
  map₂ _ := 𝟙 mor
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ _ := rfl
  map₂_whisker_right _ _ := rfl
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

variable {C}

/-- The composite of a pseudofunctor with the constant pseudofunctor to the zero bicategory is
the constant pseudofunctor. -/
theorem comp_const {D : Type u} [Bicategory.{w, v} D] (P : Pseudofunctor C D) :
    P.comp (const.{w'', v'', u''} D) = const C :=
  rfl

variable [∀ a b : C, Preadditive (a ⟶ b)]

/-- The constant pseudofunctor to the zero bicategory is a graded additive 2-functor, for every
grading of its source. -/
theorem const_isAdditivePseudofunctor (G : Grading C) :
    G.IsAdditivePseudofunctor (grading : Grading ZeroBicat.{w, v, u}) (const C) where
  additive _ _ := ⟨rfl⟩
  map₂_mem _ := AddSubgroup.mem_top _
  mapId_hom_mem _ := AddSubgroup.mem_top _
  mapComp_hom_mem _ _ := AddSubgroup.mem_top _

/-- The constant pseudofunctor to the zero bicategory is linear on the 2-morphisms. -/
theorem const_locallyLinear [∀ a b : C, Linear k (a ⟶ b)] :
    (const.{w, v, u} C).LocallyLinear k :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end ZeroBicat

end CategoryTheory.Bicategory
