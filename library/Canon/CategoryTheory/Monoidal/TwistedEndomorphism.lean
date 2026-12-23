import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Objects with a twisted endomorphism

Let `W` be an object of a symmetric monoidal category `C` with additive tensor product. An object
with a `W`-twisted endomorphism is a pair of an object `E` and a map `θ : E ⟶ E ⊗ W`. These pairs
form a symmetric monoidal category, in which the endomorphism of a tensor product is
`θ_E ⊗ 1 + 1 ⊗ θ_F` and the one of the unit is zero. For sheaves of modules on a scheme and
`W = Ω¹` these are the Higgs fields and the tensor product of Higgs sheaves.

## Main definitions

* `ComplementaryLemmas.TwistedEndomorphism W`: objects with a `W`-twisted endomorphism, a symmetric
  monoidal category.
* `ComplementaryLemmas.TwistedEndomorphism.forget W`: the underlying object, a linear braided functor.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object `E` of a monoidal category with a `W`-twisted endomorphism `θ : E ⟶ E ⊗ W`. -/
structure TwistedEndomorphism (W : C) where
  /-- The underlying object `E`. -/
  obj : C
  /-- The twisted endomorphism `θ`. -/
  field : obj ⟶ obj ⊗ W

namespace TwistedEndomorphism

variable {W : C}

/-- A morphism of objects with twisted endomorphisms: a map `f` with `θ_E ≫ (f ⊗ W) = f ≫ θ_F`. -/
@[ext]
structure Hom (E F : TwistedEndomorphism W) where
  /-- The underlying map. -/
  hom : E.obj ⟶ F.obj
  field_comp : E.field ≫ hom ▷ W = hom ≫ F.field

attribute [reassoc] Hom.field_comp

instance : Category (TwistedEndomorphism W) where
  Hom := Hom
  id E := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp [Hom.field_comp_assoc, Hom.field_comp]⟩

variable {E F G : TwistedEndomorphism W}

@[ext]
theorem hom_ext {f g : E ⟶ F} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp]
theorem id_hom (E : TwistedEndomorphism W) : Hom.hom (𝟙 E) = 𝟙 E.obj := rfl

@[simp]
theorem comp_hom (f : E ⟶ F) (g : F ⟶ G) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- An isomorphism of the underlying objects that commutes with the twisted endomorphisms. -/
@[simps]
def mkIso (e : E.obj ≅ F.obj) (h : E.field ≫ e.hom ▷ W = e.hom ≫ F.field) : E ≅ F where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by rw [← cancel_epi e.hom, ← reassoc_of% h]; simp⟩

variable (W) in
/-- The underlying object. -/
@[simps]
def forget : TwistedEndomorphism W ⥤ C where
  obj E := E.obj
  map f := f.hom

instance : (forget W).Faithful where
  map_injective h := hom_ext h

section Tensor

variable [SymmetricCategory C]

/-- The map `(E ⊗ W) ⊗ F ⟶ (E ⊗ F) ⊗ W` that moves `W` past `F`. -/
def past (E F W : C) : (E ⊗ W) ⊗ F ⟶ (E ⊗ F) ⊗ W :=
  (α_ E W F).hom ≫ E ◁ (β_ W F).hom ≫ (α_ E F W).inv

@[reassoc]
theorem past_natural_left {E E' : C} (f : E ⟶ E') (F W : C) :
    f ▷ W ▷ F ≫ past E' F W = past E F W ≫ f ▷ F ▷ W := by
  simp only [past, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

@[reassoc]
theorem past_natural_right {F F' : C} (f : F ⟶ F') (E W : C) :
    (E ⊗ W) ◁ f ≫ past E F' W = past E F W ≫ (E ◁ f) ▷ W := by
  simp only [past, Category.assoc]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_right, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle]

theorem past_associator (E F G W : C) :
    past E F W ▷ G ≫ past (E ⊗ F) G W ≫ (α_ E F G).hom ▷ W =
      (α_ (E ⊗ W) F G).hom ≫ past E (F ⊗ G) W := by
  simp [past, BraidedCategory.braiding_tensor_right_hom]

theorem associator_inv_past (E F G W : C) :
    (α_ E F W).inv ▷ G ≫ past (E ⊗ F) G W ≫ (α_ E F G).hom ▷ W =
      (α_ E (F ⊗ W) G).hom ≫ E ◁ past F G W ≫ (α_ E (F ⊗ G) W).inv := by
  simp [past]

theorem past_rightUnitor (E W : C) :
    past E (𝟙_ C) W ≫ (ρ_ E).hom ▷ W = (ρ_ (E ⊗ W)).hom := by
  simp [past, braiding_tensorUnit_right]

theorem past_braiding (E F W : C) :
    past E F W ≫ (β_ E F).hom ▷ W = (β_ (E ⊗ W) F).hom ≫ (α_ F E W).inv := by
  simp [past, BraidedCategory.braiding_tensor_left_hom]

theorem associator_inv_braiding (E F W : C) :
    (α_ E F W).inv ≫ (β_ E F).hom ▷ W = (β_ E (F ⊗ W)).hom ≫ past F E W := by
  rw [← cancel_mono ((β_ F E).hom ▷ W), Category.assoc, Category.assoc, past_braiding,
    ← comp_whiskerRight, SymmetricCategory.symmetry, SymmetricCategory.symmetry_assoc,
    id_whiskerRight, Category.comp_id]

variable [Preadditive C] [MonoidalPreadditive C]

/-- The twisted endomorphism `θ_E ⊗ 1 + 1 ⊗ θ_F` of `E ⊗ F`. -/
def tensorField (E F : TwistedEndomorphism W) : E.obj ⊗ F.obj ⟶ (E.obj ⊗ F.obj) ⊗ W :=
  E.field ▷ F.obj ≫ past E.obj F.obj W + E.obj ◁ F.field ≫ (α_ E.obj F.obj W).inv

instance : MonoidalCategoryStruct (TwistedEndomorphism W) where
  tensorObj E F := ⟨E.obj ⊗ F.obj, tensorField E F⟩
  tensorUnit := ⟨𝟙_ C, 0⟩
  whiskerLeft E F F' f := ⟨E.obj ◁ f.hom, by
    simp only [tensorField, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    rw [← past_natural_right, whisker_exchange_assoc, ← associator_inv_naturality_middle,
      ← MonoidalCategory.whiskerLeft_comp_assoc, f.field_comp,
      MonoidalCategory.whiskerLeft_comp_assoc]⟩
  whiskerRight {E E'} f F := ⟨f.hom ▷ F.obj, by
    simp only [tensorField, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    rw [← past_natural_left, ← comp_whiskerRight_assoc, f.field_comp, comp_whiskerRight_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_left]⟩
  associator E F G := mkIso (α_ E.obj F.obj G.obj) (by
    simp only [tensorField, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      MonoidalPreadditive.add_whiskerRight, comp_whiskerRight, past_associator,
      associator_inv_past, MonoidalPreadditive.whiskerLeft_add,
      MonoidalCategory.whiskerLeft_comp]
    rw [add_assoc]
    congr 1
    · simp
    · congr 1 <;> simp)
  leftUnitor E := mkIso (λ_ E.obj) (by simp [tensorField])
  rightUnitor E := mkIso (ρ_ E.obj) (by simp [tensorField, past_rightUnitor])

@[simp]
theorem tensor_obj (E F : TwistedEndomorphism W) : (E ⊗ F).obj = E.obj ⊗ F.obj := rfl

theorem tensor_field (E F : TwistedEndomorphism W) : (E ⊗ F).field =
    E.field ▷ F.obj ≫ past E.obj F.obj W + E.obj ◁ F.field ≫ (α_ E.obj F.obj W).inv := rfl

@[simp]
theorem unit_obj : (𝟙_ (TwistedEndomorphism W)).obj = 𝟙_ C := rfl

theorem unit_field : (𝟙_ (TwistedEndomorphism W)).field = 0 := rfl

@[simp]
theorem whiskerLeft_hom (E : TwistedEndomorphism W) (f : F ⟶ G) :
    (E ◁ f).hom = E.obj ◁ f.hom := rfl

@[simp]
theorem whiskerRight_hom (f : F ⟶ G) (E : TwistedEndomorphism W) :
    (f ▷ E).hom = f.hom ▷ E.obj := rfl

@[simp]
theorem tensorHom_hom {E' F' : TwistedEndomorphism W} (f : E ⟶ E') (g : F ⟶ F') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := (MonoidalCategory.tensorHom_def _ _).symm

@[simp]
theorem associator_hom_hom : (α_ E F G).hom.hom = (α_ E.obj F.obj G.obj).hom := rfl

@[simp]
theorem associator_inv_hom : (α_ E F G).inv.hom = (α_ E.obj F.obj G.obj).inv := rfl

@[simp]
theorem leftUnitor_hom_hom : (λ_ E).hom.hom = (λ_ E.obj).hom := rfl

@[simp]
theorem rightUnitor_hom_hom : (ρ_ E).hom.hom = (ρ_ E.obj).hom := rfl

/-- Objects with `W`-twisted endomorphisms form a monoidal category: the tensor product of `(E, θ)`
and `(F, η)` is `E ⊗ F` with `θ ⊗ 1 + 1 ⊗ η`. -/
instance : MonoidalCategory (TwistedEndomorphism W) where

instance : BraidedCategory (TwistedEndomorphism W) where
  braiding E F := mkIso (β_ E.obj F.obj) (by
    change tensorField E F ≫ _ = _ ≫ tensorField F E
    simp only [tensorField, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    rw [add_comm, past_braiding, BraidedCategory.braiding_naturality_left_assoc,
      associator_inv_braiding, BraidedCategory.braiding_naturality_right_assoc])

@[simp]
theorem braiding_hom_hom : (β_ E F).hom.hom = (β_ E.obj F.obj).hom := rfl

/-- The tensor product of objects with twisted endomorphisms is symmetric. -/
instance : SymmetricCategory (TwistedEndomorphism W) where

instance : (forget W).Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl (𝟙_ C)
    μIso := fun E F => Iso.refl (E.obj ⊗ F.obj)
    μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    associativity := fun E F G => by
      change 𝟙 (E.obj ⊗ F.obj) ▷ G.obj ≫ 𝟙 _ ≫ (α_ E.obj F.obj G.obj).hom =
        (α_ E.obj F.obj G.obj).hom ≫ E.obj ◁ 𝟙 (F.obj ⊗ G.obj) ≫ 𝟙 _
      simp
    left_unitality := fun E => by
      change (λ_ E.obj).hom = 𝟙 (𝟙_ C) ▷ E.obj ≫ 𝟙 _ ≫ (λ_ E.obj).hom
      simp
    right_unitality := fun E => by
      change (ρ_ E.obj).hom = E.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ E.obj).hom
      simp }

instance : (forget W).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

end Tensor

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

variable (E F) in
/-- The maps of the underlying objects that commute with the twisted endomorphisms. -/
def homSubgroup : AddSubgroup (E.obj ⟶ F.obj) where
  carrier := {f | E.field ≫ f ▷ W = f ≫ F.field}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change _ ≫ (f + g) ▷ W = (f + g) ≫ _
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp, hf, hg]
  neg_mem' {f} hf := by
    change _ ≫ (-f) ▷ W = (-f) ≫ _
    rw [show (-f) ▷ W = -(f ▷ W) from (tensorRight W).map_neg, Preadditive.comp_neg,
      Preadditive.neg_comp, hf]

/-- A morphism is a map of the underlying objects in `homSubgroup`. -/
@[simps]
def homEquiv : (E ⟶ F) ≃ homSubgroup E F where
  toFun f := ⟨f.hom, f.field_comp⟩
  invFun f := ⟨f.1, f.2⟩

instance : Preadditive (TwistedEndomorphism W) where
  homGroup _ _ := homEquiv.addCommGroup
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

@[simp]
theorem add_hom (f g : E ⟶ F) : (f + g).hom = f.hom + g.hom := rfl

instance : (forget W).Additive where

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

instance : Linear k (TwistedEndomorphism W) where
  homModule E F :=
    letI : SMul k (E ⟶ F) := ⟨fun c f => ⟨c • f.hom, by
      rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp, f.field_comp]⟩⟩
    Function.Injective.module k (forget W).mapAddHom (forget W).map_injective fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul _ _ _ _ _ _)

@[simp]
theorem smul_hom (c : k) (f : E ⟶ F) : (c • f).hom = c • f.hom := rfl

instance : (forget W).Linear k where

end Linear

end TwistedEndomorphism

end ComplementaryLemmas
