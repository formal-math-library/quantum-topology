/-
The linear structure of the category of objects with a twisted half-braiding.
-/
import Canon.TensorCat.DrinfeldCocenter
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The linear category of twisted half-braidings

The morphisms of `TensorCat.DrinfeldCocenter.ofRigid C` are added and scaled as those of `C`.

* `FieldTheoryResults.TVRT.cocentrePreadditive`, `FieldTheoryResults.TVRT.cocentreLinear`: the structures.
* `FieldTheoryResults.TVRT.cocentre_hom_ext`, `FieldTheoryResults.TVRT.cocentreHomMk`: morphisms are those of `C` that
  commute with the twisted half-braidings.
* `FieldTheoryResults.TVRT.cocentreIsoMk`: so are isomorphisms.
-/

noncomputable section

namespace FieldTheoryResults.TVRT

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.DrinfeldCocenter (ofRigid forget halfBraiding)

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Morphisms with equal underlying morphisms are equal. -/
theorem cocentre_hom_ext {X Y : ofRigid C} {f g : X ⟶ Y}
    (h : (forget C).map f = (forget C).map g) : f = g :=
  Subtype.ext h

/-- The morphism given by a morphism of `C` that commutes with the twisted half-braidings. -/
def cocentreHomMk {X Y : ofRigid C} (f : (forget C).obj X ⟶ (forget C).obj Y)
    (comm : ∀ U : C, f ▷ U ≫ (halfBraiding Y U).hom =
      (halfBraiding X U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ f) : X ⟶ Y :=
  ⟨f, comm⟩

/-- The underlying morphism of a morphism so given. -/
@[simp]
theorem forget_map_cocentreHomMk {X Y : ofRigid C} (f : (forget C).obj X ⟶ (forget C).obj Y)
    (comm : ∀ U : C, f ▷ U ≫ (halfBraiding Y U).hom =
      (halfBraiding X U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ f) :
    (forget C).map (cocentreHomMk f comm) = f :=
  rfl

/-- A morphism commutes with the twisted half-braidings. -/
@[reassoc]
theorem cocentre_comm {X Y : ofRigid C} (f : X ⟶ Y) (U : C) :
    (forget C).map f ▷ U ≫ (halfBraiding Y U).hom =
      (halfBraiding X U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ (forget C).map f :=
  f.2 U

/-- A twisted half-braiding is natural in the variable. -/
@[reassoc]
theorem halfBraiding_natural (X : ofRigid C) {U V : C} (f : U ⟶ V) :
    (forget C).obj X ◁ f ≫ (halfBraiding X V).hom =
      (halfBraiding X U).hom ≫ (fᘁ)ᘁ ▷ (forget C).obj X :=
  (show (X : C) × DrinfeldCocenter.TwistedHalfBraiding X from X).2.2.1 f

/-- The value of a twisted half-braiding at a tensor product. -/
theorem halfBraiding_mul (X : ofRigid C) (U V : C) :
    (halfBraiding X (U ⊗ V)).hom =
      (α_ _ _ _).inv ≫ (halfBraiding X U).hom ▷ V ≫ (α_ _ _ _).hom ≫
        ((Uᘁ : C)ᘁ : C) ◁ (halfBraiding X V).hom ≫ (α_ _ _ _).inv ≫
          inv (doubleDualTensorHom U V) ▷ (forget C).obj X :=
  (show (X : C) × DrinfeldCocenter.TwistedHalfBraiding X from X).2.2.2.2 U V

/-- The isomorphism given by an isomorphism of `C` that commutes with the twisted
half-braidings. -/
def cocentreIsoMk {X Y : ofRigid C} (e : (forget C).obj X ≅ (forget C).obj Y)
    (comm : ∀ U : C, e.hom ▷ U ≫ (halfBraiding Y U).hom =
      (halfBraiding X U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ e.hom) : X ≅ Y where
  hom := cocentreHomMk e.hom comm
  inv := cocentreHomMk e.inv fun U => by
    rw [← cancel_mono (((Uᘁ : C)ᘁ : C) ◁ e.hom), Category.assoc, ← comm, Category.assoc,
      inv_hom_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id]
    simp
  hom_inv_id := cocentre_hom_ext e.hom_inv_id
  inv_hom_id := cocentre_hom_ext e.inv_hom_id

instance : (forget C).Faithful where
  map_injective := cocentre_hom_ext

instance : (forget C).ReflectsIsomorphisms where
  reflects f _ :=
    ⟨(cocentreIsoMk (asIso ((forget C).map f)) fun U => cocentre_comm f U).inv,
      cocentre_hom_ext (IsIso.hom_inv_id ((forget C).map f)),
      cocentre_hom_ext (IsIso.inv_hom_id ((forget C).map f))⟩

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The morphisms of `C` that commute with two twisted half-braidings form a group. -/
def commutingHoms (X Y : ofRigid C) : AddSubgroup ((forget C).obj X ⟶ (forget C).obj Y) where
  carrier := {f | ∀ U : C, f ▷ U ≫ (halfBraiding Y U).hom =
    (halfBraiding X U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ f}
  zero_mem' U := by simp
  add_mem' {f g} hf hg U := by
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, hf U, hg U,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
  neg_mem' {f} hf U := by
    have h₁ := ((tensoringRight C).obj U).map_neg (f := f)
    have h₂ := ((tensoringLeft C).obj ((Uᘁ : C)ᘁ : C)).map_neg (f := f)
    dsimp at h₁ h₂
    rw [h₁, h₂, Preadditive.neg_comp, Preadditive.comp_neg, hf U]

/-- A morphism is its underlying morphism, which commutes with the twisted half-braidings. -/
def cocentreHomEquiv (X Y : ofRigid C) : (X ⟶ Y) ≃ commutingHoms X Y where
  toFun f := ⟨(forget C).map f, cocentre_comm f⟩
  invFun f := cocentreHomMk f.1 f.2

variable (C) in
/-- Morphisms of objects with twisted half-braidings are added as morphisms of `C`. -/
@[reducible]
def cocentrePreadditive : Preadditive (ofRigid C) where
  homGroup _ _ := (cocentreHomEquiv _ _).addCommGroup
  add_comp _ _ _ _ _ _ := cocentre_hom_ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := cocentre_hom_ext (Preadditive.comp_add ..)

attribute [local instance] cocentrePreadditive

/-- The forgetful functor is additive. -/
theorem forget_additive : (forget C).Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- A scalar multiple of a morphism of objects with twisted half-braidings. -/
def cocentreSMul {X Y : ofRigid C} (c : k) (f : X ⟶ Y) : X ⟶ Y :=
  cocentreHomMk (c • (forget C).map f) fun U => by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, cocentre_comm,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

variable (C k) in
/-- Morphisms of objects with twisted half-braidings are scaled as morphisms of `C`. -/
@[reducible]
def cocentreLinear : Linear k (ofRigid C) where
  homModule _ _ :=
    { smul := cocentreSMul
      one_smul := fun _ => cocentre_hom_ext (one_smul k _)
      mul_smul := fun c c' _ => cocentre_hom_ext (mul_smul c c' _)
      smul_zero := fun c => cocentre_hom_ext (smul_zero c)
      smul_add := fun c _ _ => cocentre_hom_ext (smul_add c _ _)
      add_smul := fun c c' _ => cocentre_hom_ext (add_smul c c' _)
      zero_smul := fun _ => cocentre_hom_ext (zero_smul k _) }
  smul_comp _ _ _ _ _ _ := cocentre_hom_ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := cocentre_hom_ext (Linear.comp_smul ..)

attribute [local instance] cocentreLinear

/-- The forgetful functor is linear. -/
theorem forget_linear : (forget C).Linear k :=
  ⟨fun _ _ => rfl⟩

end Linear

end FieldTheoryResults.TVRT
