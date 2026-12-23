import Canon.CategoryTheory.Enriched.VCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Bicategory.CatEnriched
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for categories enriched in a monoidal category

The three laws of a `V`-category in the form with the associator and the unitors of `V` on the
right-hand side. A `V`-category with one object is a monoid object of `V`: a monoid object gives
a `V`-category on `PUnit`, the endomorphism object of any object of a `V`-category is a monoid
object, and the two constructions undo each other. A category enriched in types is a category,
and there the endomorphisms of an object are never empty.

Further: identities are unique; the natural numbers under addition as a one-object category
enriched in types, with a computed composite, and the same data with `1` as identity, which is
no enrichment; a linear category is enriched in modules; a category enriched in `Cat` is a
strict bicategory.
-/

namespace CategoryTheory.VCategory

open MonoidalCategory

universe w v u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] {C : Type u}

/-- Associativity with the associator of `V` on the right-hand side: composing the first two of
three factors first is composing the last two first, after reassociating. -/
theorem comp_whiskerRight_comp (e : VCategory V C) (w x y z : C) :
    e.comp w x y ▷ e.Hom y z ≫ e.comp w y z =
      (α_ (e.Hom w x) (e.Hom x y) (e.Hom y z)).hom ≫ e.Hom w x ◁ e.comp x y z ≫ e.comp w x z := by
  rw [← e.assoc w x y z, Iso.hom_inv_id_assoc]

/-- The left unit law: composing with the identity of `x` on the left is the left unitor. -/
theorem id_whiskerRight_comp (e : VCategory V C) (x y : C) :
    e.id x ▷ e.Hom x y ≫ e.comp x x y = (λ_ (e.Hom x y)).hom := by
  rw [← cancel_epi (λ_ (e.Hom x y)).inv, e.id_comp x y, Iso.inv_hom_id]

/-- The right unit law: composing with the identity of `y` on the right is the right unitor. -/
theorem whiskerLeft_id_comp (e : VCategory V C) (x y : C) :
    e.Hom x y ◁ e.id y ≫ e.comp x y y = (ρ_ (e.Hom x y)).hom := by
  rw [← cancel_epi (ρ_ (e.Hom x y)).inv, e.comp_id x y, Iso.inv_hom_id]

/-- A monoid object `M` of `V` is a `V`-category with one object: the object of morphisms is `M`,
composition is the multiplication and the identity is the unit of `M`. -/
@[instance_reducible]
def ofMonObj (M : V) [MonObj M] : VCategory V PUnit.{u + 1} where
  Hom _ _ := M
  id _ := MonObj.one
  comp _ _ _ := MonObj.mul
  id_comp _ _ := by rw [MonObj.one_mul, Iso.inv_hom_id]
  comp_id _ _ := by rw [MonObj.mul_one, Iso.inv_hom_id]
  assoc _ _ _ _ := by rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]

/-- In a `V`-category the object of endomorphisms of any object is a monoid object of `V`, with
composition as multiplication and the identity as unit. -/
@[instance_reducible]
def monObjEnd (e : VCategory V C) (x : C) : MonObj (e.Hom x x) where
  one := e.id x
  mul := e.comp x x x
  one_mul := id_whiskerRight_comp e x x
  mul_one := whiskerLeft_id_comp e x x
  mul_assoc := comp_whiskerRight_comp e x x x x

/-- The endomorphism monoid of the one-object `V`-category of a monoid object `M` is `M`. -/
theorem monObjEnd_ofMonObj (M : V) [inst : MonObj M] :
    monObjEnd (ofMonObj.{w, v, u} M) PUnit.unit = inst :=
  rfl

/-- A `V`-category with one object is the one-object `V`-category of its endomorphism monoid. -/
theorem ofMonObj_monObjEnd (e : VCategory V PUnit.{u + 1}) :
    @ofMonObj V _ _ (e.Hom PUnit.unit PUnit.unit) (monObjEnd e PUnit.unit) = e :=
  rfl

/-- A category enriched in types is a category on the same objects, and conversely. -/
def equivCategory (C : Type u) : VCategory (Type v) C ≃ Category.{v} C :=
  enrichedCategoryTypeEquivCategory C

/-- The category of a category enriched in types has the elements of `Hom x y` as morphisms from
`x` to `y`. -/
theorem equivCategory_hom (e : VCategory (Type v) C) (x y : C) :
    (equivCategory C e).Hom x y = e.Hom x y :=
  rfl

/-- An ordinary category, seen as enriched in types, composes by its own composition. -/
theorem equivCategory_symm_comp [𝒞 : Category.{v} C] {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    ((equivCategory C).symm 𝒞).comp x y z ⟨f, g⟩ = f ≫ g :=
  rfl

/-- In a category enriched in types no object of endomorphisms is empty: the identity picks an
element. So hom-objects that are all empty carry no enrichment as soon as there is an object. -/
theorem nonempty_hom_self (e : VCategory (Type v) C) (x : C) : Nonempty (e.Hom x x) :=
  ⟨e.id x PUnit.unit⟩

section Further

/-- Identities are unique: a morphism `j : 𝟙_ V ⟶ Hom x x` that is a left unit for the
composition of endomorphisms of `x` is the identity of `x`. -/
theorem id_unique (e : VCategory V C) (x : C) (j : 𝟙_ V ⟶ e.Hom x x)
    (hj : j ▷ e.Hom x x ≫ e.comp x x x = (λ_ (e.Hom x x)).hom) : j = e.id x := by
  have h1 : (j ⊗ₘ e.id x) ≫ e.comp x x x = (λ_ (𝟙_ V)).hom ≫ e.id x := by
    rw [tensorHom_def', Category.assoc, hj, leftUnitor_naturality]
  have h2 : (j ⊗ₘ e.id x) ≫ e.comp x x x = (λ_ (𝟙_ V)).hom ≫ j := by
    rw [tensorHom_def, Category.assoc, whiskerLeft_id_comp, rightUnitor_naturality,
      unitors_equal]
  exact (cancel_epi (λ_ (𝟙_ V)).hom).1 (h2.symm.trans h1)

/-- The natural numbers under addition, as a category with one object enriched in types. -/
@[instance_reducible]
def natAdd : VCategory Type PUnit.{1} where
  Hom _ _ := ℕ
  id _ := ↾fun _ => 0
  comp _ _ _ := ↾fun p : ℕ × ℕ => p.1 + p.2
  id_comp _ _ := by ext a; exact zero_add a
  comp_id _ _ := by ext a; exact add_zero a
  assoc _ _ _ _ := by ext ⟨a, b, c⟩; exact add_assoc a b c

/-- In `natAdd` the composite of `2` and `3` is `5`, and the identity is `0`. -/
theorem natAdd_values :
    natAdd.comp PUnit.unit PUnit.unit PUnit.unit ((2 : ℕ), (3 : ℕ)) = (5 : ℕ) ∧
      natAdd.id PUnit.unit PUnit.unit = (0 : ℕ) :=
  ⟨rfl, rfl⟩

/-- Data failing a unit law: no category with one object enriched in types has the natural
numbers as its arrows, addition as composition and `1` as identity. -/
theorem not_exists_nat_add_one :
    ¬ ∃ e : VCategory Type PUnit.{1}, ∃ φ : e.Hom PUnit.unit PUnit.unit ≃ ℕ,
      (∀ f g, φ (e.comp PUnit.unit PUnit.unit PUnit.unit (f, g)) = φ f + φ g) ∧
        φ (e.id PUnit.unit PUnit.unit) = 1 := by
  rintro ⟨e, φ, hc, hi⟩
  have h : e.comp PUnit.unit PUnit.unit PUnit.unit
      (e.id PUnit.unit PUnit.unit, e.id PUnit.unit PUnit.unit) = e.id PUnit.unit PUnit.unit :=
    @Category.id_comp PUnit (equivCategory PUnit e) PUnit.unit PUnit.unit
      (e.id PUnit.unit PUnit.unit)
  have h2 := (hc _ _).symm.trans (congrArg φ h)
  rw [hi] at h2
  exact absurd h2 (by decide)

/-- A linear category is enriched in modules: for an `R`-linear category `D` the object of
morphisms is the module of arrows, composition is the linear map out of the tensor product that
the bilinear composition of arrows induces, and the identity is the linear map `R ⟶ Hom x x`
with `1 ↦ 𝟙 x`. -/
@[instance_reducible]
noncomputable def ofLinear (R : Type u) [CommRing R] (D : Type v) [Category.{u} D]
    [Preadditive D] [Linear R D] : VCategory (ModuleCat.{u} R) D where
  Hom x y := ModuleCat.of R (x ⟶ y)
  id x := ModuleCat.ofHom (LinearMap.toSpanSingleton R (x ⟶ x) (𝟙 x))
  comp x y z := ModuleCat.ofHom (TensorProduct.lift (Linear.comp x y z))
  id_comp x y := by
    rw [Iso.inv_comp_eq, Category.comp_id]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro r f
    change (r • 𝟙 x) ≫ f = r • f
    rw [Linear.smul_comp, Category.id_comp]
  comp_id x y := by
    rw [Iso.inv_comp_eq, Category.comp_id]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro f r
    change f ≫ (r • 𝟙 y) = r • f
    rw [Linear.comp_smul, Category.comp_id]
  assoc w x y z := by
    rw [Iso.inv_comp_eq]
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro f g h
    exact Category.assoc f g h

/-- In the enrichment of a linear category, composition sends `f ⊗ g` to `f ≫ g`. -/
theorem ofLinear_comp_tmul (R : Type u) [CommRing R] (D : Type v) [Category.{u} D]
    [Preadditive D] [Linear R D] (x y z : D) (f : x ⟶ y) (g : y ⟶ z) :
    ((ofLinear R D).comp x y z).hom (f ⊗ₜ[R] g) = f ≫ g :=
  rfl

/-- In the enrichment of a linear category, the identity morphism sends `1` to `𝟙 x`. -/
theorem ofLinear_id_one (R : Type u) [CommRing R] (D : Type v) [Category.{u} D]
    [Preadditive D] [Linear R D] (x : D) : ((ofLinear R D).id x).hom (1 : R) = 𝟙 x :=
  one_smul R (𝟙 x)

/-- A category enriched in `Cat`, with the product of categories as tensor product, is a strict
bicategory (on Mathlib's copy `CatEnriched C` of its objects). -/
theorem strict_of_cat (C : Type u) [VCategory Cat.{w, v} C] :
    Bicategory.Strict (CatEnriched C) :=
  inferInstance

end Further

end CategoryTheory.VCategory
