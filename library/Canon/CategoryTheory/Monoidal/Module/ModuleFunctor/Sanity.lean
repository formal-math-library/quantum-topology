import Canon.CategoryTheory.Monoidal.Module.ModuleFunctor
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Tests for module functors

`CategoryTheory.MonoidalCategory.LeftModuleFunctor` and
`CategoryTheory.MonoidalCategory.RightModuleFunctor`: the isomorphism of a module functor is
natural and satisfies the two conditions of the source, with the associativity constraints and
with the unit constraints; at the unit object it is forced, and `F(a ⊙ m)` is isomorphic to
`a ⊙ F(m)`. The module functors are the functors with Mathlib's `Functor.LeftLinear` and
`Functor.RightLinear` structures, whose maps `μ` are the inverses of the isomorphisms. The
identity functor is a module functor on both sides. In a monoidal category acting on itself,
tensoring on the right with an object is a left module functor and tensoring on the left is a
right module functor, with the associators as isomorphisms; this holds in particular for the plane
over the rational vector spaces, whose identity functor is a module functor on both sides. A
constant functor at a nonzero vector space is the functor of no module functor. For module
categories in `Pr` the notions give back the library's `Pr.LeftModuleFunctor` and
`Pr.RightModuleFunctor`, whose functors are 1-morphisms of `Pr`.
-/

namespace CategoryTheory.ModuleFunctorSanity

open Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

universe u

/-! ### Left module functors -/

section Left

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  {M : Type (u + 1)} [Category.{u} M] {N : Type (u + 1)} [Category.{u} N]
  [MonoidalLeftAction A M] [MonoidalLeftAction A N]

/-- The isomorphism `F(a ⊙ₗ m) → a ⊙ₗ F(m)` of a left module functor is natural in the object
`a` of `A` and in the object `m` of `M`. -/
theorem δₗ_natural (F : LeftModuleFunctor A M N) {a a' : A} (f : a ⟶ a') {m m' : M}
    (g : m ⟶ m') :
    F.functor.map (f ⊵ₗ m) ≫ δₗ F.functor a' m = δₗ F.functor a m ≫ f ⊵ₗ F.functor.obj m ∧
      F.functor.map (a ⊴ₗ g) ≫ δₗ F.functor a m' = δₗ F.functor a m ≫ a ⊴ₗ F.functor.map g :=
  ⟨δₗ_naturality_left F.functor f m, δₗ_naturality_right F.functor a g⟩

/-- Condition (i) of the source for a left module functor: the two composites from
`F((a ⊗ b) ⊙ₗ m)` to `a ⊙ₗ (b ⊙ₗ F(m))` coincide. -/
theorem δₗ_assoc (F : LeftModuleFunctor A M N) (a b : A) (m : M) :
    δₗ F.functor (a ⊗ b) m ≫ (αₗ a b (F.functor.obj m)).hom =
      F.functor.map (αₗ a b m).hom ≫ δₗ F.functor a (b ⊙ₗ m) ≫ a ⊴ₗ δₗ F.functor b m :=
  δₗ_associativity F.functor a b m

/-- Condition (ii) of the source for a left module functor: the isomorphism at the unit object
followed by the unit isomorphism of `N` is `F` of the unit isomorphism of `M`. -/
theorem δₗ_unit (F : LeftModuleFunctor A M N) (m : M) :
    δₗ F.functor (𝟙_ A) m ≫ (λₗ (F.functor.obj m)).hom = F.functor.map (λₗ m).hom :=
  δₗ_unitality_hom F.functor m

/-- At the unit object the isomorphism of a left module functor is forced by the unit
isomorphisms of the two actions. -/
theorem δₗ_unit_eq (F : LeftModuleFunctor A M N) (m : M) :
    δₗ F.functor (𝟙_ A) m = F.functor.map (λₗ m).hom ≫ (λₗ (F.functor.obj m)).inv := by
  rw [← δₗ_unit F m, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A left module functor commutes with the action up to isomorphism: `F(a ⊙ₗ m)` is
isomorphic to `a ⊙ₗ F(m)`. -/
theorem nonempty_iso_actionObj_left (F : LeftModuleFunctor A M N) (a : A) (m : M) :
    Nonempty (F.functor.obj (a ⊙ₗ m) ≅ a ⊙ₗ F.functor.obj m) :=
  ⟨@asIso _ _ _ _ (δₗ F.functor a m) (F.isIso_δₗ a m)⟩

/-- The structure of a left module functor as Mathlib's `Functor.LeftLinear`: the maps `μₗ`
from `a ⊙ₗ F(m)` to `F(a ⊙ₗ m)` are the inverses of its isomorphisms. -/
@[reducible] noncomputable def leftLinear (F : LeftModuleFunctor A M N) :
    F.functor.LeftLinear A :=
  { toOplaxLeftLinear := F.oplaxLeftLinear
    μₗ := fun a m => @inv _ _ _ _ (δₗ F.functor a m) (F.isIso_δₗ a m)
    μₗ_naturality_left := fun {a a'} f m => by
      have := F.isIso_δₗ a m
      have := F.isIso_δₗ a' m
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, δₗ_naturality_left]
    μₗ_naturality_right := fun a {m m'} f => by
      have := F.isIso_δₗ a m
      have := F.isIso_δₗ a m'
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, δₗ_naturality_right]
    μₗ_associativity := fun a b m => by
      have := F.isIso_δₗ (a ⊗ b) m
      have := F.isIso_δₗ b m
      have := F.isIso_δₗ a (b ⊙ₗ m)
      rw [IsIso.inv_comp_eq, δₗ_associativity_assoc, ← MonoidalLeftAction.inv_actionHomRight,
        IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.comp_id]
    μₗ_unitality := fun m => by
      have := F.isIso_δₗ (𝟙_ A) m
      rw [IsIso.eq_inv_comp, δₗ_unitality_hom]
    μₗ_comp_δₗ := fun a m => @IsIso.inv_hom_id _ _ _ _ _ (F.isIso_δₗ a m)
    δₗ_comp_μₗ := fun a m => @IsIso.hom_inv_id _ _ _ _ _ (F.isIso_δₗ a m) }

/-- A functor with Mathlib's `Functor.LeftLinear` structure, as a left module functor with the
maps `δₗ` of the structure as isomorphisms. -/
def ofLeftLinear (G : M ⥤ N) [G.LeftLinear A] : LeftModuleFunctor A M N where
  functor := G
  isIso_δₗ := fun _ _ => inferInstance

/-- A left module functor is recovered from its functor with Mathlib's `Functor.LeftLinear`
structure. -/
theorem ofLeftLinear_leftLinear (F : LeftModuleFunctor A M N) :
    @ofLeftLinear A _ _ M _ N _ _ _ F.functor (leftLinear F) = F :=
  rfl

/-- For a functor with Mathlib's `Functor.LeftLinear` structure, the left module functor has
the same functor and the same maps `δₗ`, and the inverses of its isomorphisms are the maps `μₗ`
of the structure. -/
theorem leftLinear_ofLeftLinear (G : M ⥤ N) [G.LeftLinear A] (a : A) (m : M) :
    (ofLeftLinear G : LeftModuleFunctor A M N).functor = G ∧
      δₗ (ofLeftLinear G : LeftModuleFunctor A M N).functor a m = δₗ G a m ∧
      (leftLinear (ofLeftLinear G : LeftModuleFunctor A M N)).μₗ a m = μₗ G a m :=
  ⟨rfl, rfl, Functor.LeftLinear.inv_δₗ G a m⟩

/-- The identity functor of a category with a left action, a left module functor with
identities as isomorphisms. -/
def idLeft (A : Type (u + 1)) [Category.{u} A] [MonoidalCategory A] (M : Type (u + 1))
    [Category.{u} M] [MonoidalLeftAction A M] : LeftModuleFunctor A M M :=
  @LeftModuleFunctor.mk A _ _ M _ M _ _ _ (𝟭 M) { δₗ := fun a m => 𝟙 (a ⊙ₗ m) }
    fun a m => (inferInstance : IsIso (𝟙 (a ⊙ₗ m)))

/-- The identity left module functor is the identity functor with identity isomorphisms. -/
theorem idLeft_δₗ (a : A) (m : M) :
    (idLeft A M).functor = 𝟭 M ∧ δₗ (idLeft A M).functor a m = 𝟙 (a ⊙ₗ m) :=
  ⟨rfl, rfl⟩

end Left

/-! ### Right module functors -/

section Right

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  {M : Type (u + 1)} [Category.{u} M] {N : Type (u + 1)} [Category.{u} N]
  [MonoidalRightAction A M] [MonoidalRightAction A N]

/-- The isomorphism `F(m ⊙ᵣ a) → F(m) ⊙ᵣ a` of a right module functor is natural in the object
`m` of `M` and in the object `a` of `A`. -/
theorem δᵣ_natural (F : RightModuleFunctor A M N) {a a' : A} (f : a ⟶ a') {m m' : M}
    (g : m ⟶ m') :
    F.functor.map (m ⊴ᵣ f) ≫ δᵣ F.functor m a' = δᵣ F.functor m a ≫ F.functor.obj m ⊴ᵣ f ∧
      F.functor.map (g ⊵ᵣ a) ≫ δᵣ F.functor m' a = δᵣ F.functor m a ≫ F.functor.map g ⊵ᵣ a :=
  ⟨δᵣ_naturality_right F.functor m f, δᵣ_naturality_left F.functor g a⟩

/-- The mirror image of condition (i) of the source for a right module functor: the two
composites from `F(m ⊙ᵣ (a ⊗ b))` to `(F(m) ⊙ᵣ a) ⊙ᵣ b` coincide. -/
theorem δᵣ_assoc (F : RightModuleFunctor A M N) (m : M) (a b : A) :
    δᵣ F.functor m (a ⊗ b) ≫ (αᵣ (F.functor.obj m) a b).hom =
      F.functor.map (αᵣ m a b).hom ≫ δᵣ F.functor (m ⊙ᵣ a) b ≫ δᵣ F.functor m a ⊵ᵣ b :=
  δᵣ_associativity F.functor m a b

/-- The mirror image of condition (ii) of the source for a right module functor: the
isomorphism at the unit object followed by the unit isomorphism of `N` is `F` of the unit
isomorphism of `M`. -/
theorem δᵣ_unit (F : RightModuleFunctor A M N) (m : M) :
    δᵣ F.functor m (𝟙_ A) ≫ (ρᵣ (F.functor.obj m)).hom = F.functor.map (ρᵣ m).hom :=
  δᵣ_unitality_hom F.functor m

/-- At the unit object the isomorphism of a right module functor is forced by the unit
isomorphisms of the two actions. -/
theorem δᵣ_unit_eq (F : RightModuleFunctor A M N) (m : M) :
    δᵣ F.functor m (𝟙_ A) = F.functor.map (ρᵣ m).hom ≫ (ρᵣ (F.functor.obj m)).inv := by
  rw [← δᵣ_unit F m, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A right module functor commutes with the action up to isomorphism: `F(m ⊙ᵣ a)` is
isomorphic to `F(m) ⊙ᵣ a`. -/
theorem nonempty_iso_actionObj_right (F : RightModuleFunctor A M N) (m : M) (a : A) :
    Nonempty (F.functor.obj (m ⊙ᵣ a) ≅ F.functor.obj m ⊙ᵣ a) :=
  ⟨@asIso _ _ _ _ (δᵣ F.functor m a) (F.isIso_δᵣ m a)⟩

/-- The structure of a right module functor as Mathlib's `Functor.RightLinear`: the maps `μᵣ`
from `F(m) ⊙ᵣ a` to `F(m ⊙ᵣ a)` are the inverses of its isomorphisms. -/
@[reducible] noncomputable def rightLinear (F : RightModuleFunctor A M N) :
    F.functor.RightLinear A :=
  { toOplaxRightLinear := F.oplaxRightLinear
    μᵣ := fun m a => @inv _ _ _ _ (δᵣ F.functor m a) (F.isIso_δᵣ m a)
    μᵣ_naturality_left := fun {m m'} f a => by
      have := F.isIso_δᵣ m a
      have := F.isIso_δᵣ m' a
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, δᵣ_naturality_left]
    μᵣ_naturality_right := fun m {a a'} f => by
      have := F.isIso_δᵣ m a
      have := F.isIso_δᵣ m a'
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, δᵣ_naturality_right]
    μᵣ_associativity := fun m a b => by
      have := F.isIso_δᵣ m (a ⊗ b)
      have := F.isIso_δᵣ m a
      have := F.isIso_δᵣ (m ⊙ᵣ a) b
      rw [IsIso.inv_comp_eq, δᵣ_associativity_assoc, ← MonoidalRightAction.inv_actionHomLeft,
        IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.comp_id]
    μᵣ_unitality := fun m => by
      have := F.isIso_δᵣ m (𝟙_ A)
      rw [IsIso.eq_inv_comp, δᵣ_unitality_hom]
    μᵣ_comp_δᵣ := fun m a => @IsIso.inv_hom_id _ _ _ _ _ (F.isIso_δᵣ m a)
    δᵣ_comp_μᵣ := fun m a => @IsIso.hom_inv_id _ _ _ _ _ (F.isIso_δᵣ m a) }

/-- A functor with Mathlib's `Functor.RightLinear` structure, as a right module functor with
the maps `δᵣ` of the structure as isomorphisms. -/
def ofRightLinear (G : M ⥤ N) [G.RightLinear A] : RightModuleFunctor A M N where
  functor := G
  isIso_δᵣ := fun _ _ => inferInstance

/-- A right module functor is recovered from its functor with Mathlib's `Functor.RightLinear`
structure. -/
theorem ofRightLinear_rightLinear (F : RightModuleFunctor A M N) :
    @ofRightLinear A _ _ M _ N _ _ _ F.functor (rightLinear F) = F :=
  rfl

/-- For a functor with Mathlib's `Functor.RightLinear` structure, the right module functor has
the same functor and the same maps `δᵣ`, and the inverses of its isomorphisms are the maps `μᵣ`
of the structure. -/
theorem rightLinear_ofRightLinear (G : M ⥤ N) [G.RightLinear A] (m : M) (a : A) :
    (ofRightLinear G : RightModuleFunctor A M N).functor = G ∧
      δᵣ (ofRightLinear G : RightModuleFunctor A M N).functor m a = δᵣ G m a ∧
      (rightLinear (ofRightLinear G : RightModuleFunctor A M N)).μᵣ m a = μᵣ G m a :=
  ⟨rfl, rfl, Functor.RightLinear.inv_δᵣ G a m⟩

/-- The identity functor of a category with a right action, a right module functor with
identities as isomorphisms. -/
def idRight (A : Type (u + 1)) [Category.{u} A] [MonoidalCategory A] (M : Type (u + 1))
    [Category.{u} M] [MonoidalRightAction A M] : RightModuleFunctor A M M :=
  @RightModuleFunctor.mk A _ _ M _ M _ _ _ (𝟭 M) { δᵣ := fun m a => 𝟙 (m ⊙ᵣ a) }
    fun m a => (inferInstance : IsIso (𝟙 (m ⊙ᵣ a)))

/-- The identity right module functor is the identity functor with identity isomorphisms. -/
theorem idRight_δᵣ (m : M) (a : A) :
    (idRight A M).functor = 𝟭 M ∧ δᵣ (idRight A M).functor m a = 𝟙 (m ⊙ᵣ a) :=
  ⟨rfl, rfl⟩

end Right

/-! ### Tensoring with an object -/

/-- Tensoring on the right with an object `X` of a monoidal category `C`, a left module functor
for the action of `C` on itself by tensoring on the left; its isomorphisms are the associators
`(a ⊗ m) ⊗ X ≅ a ⊗ (m ⊗ X)`. -/
def tensorRightLeft (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C] (X : C) :
    LeftModuleFunctor C C C :=
  @LeftModuleFunctor.mk C _ _ C _ C _ _ _ (tensorRight X) { δₗ := fun a m => (α_ a m X).hom }
    fun a m => (inferInstance : IsIso (α_ a m X).hom)

/-- Tensoring on the left with an object `X` of a monoidal category `C`, a right module functor
for the action of `C` on itself by tensoring on the right; its isomorphisms are the associators
`X ⊗ (m ⊗ a) ≅ (X ⊗ m) ⊗ a`. -/
def tensorLeftRight (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C] (X : C) :
    RightModuleFunctor C C C :=
  @RightModuleFunctor.mk C _ _ C _ C _ _ _ (tensorLeft X) { δᵣ := fun m a => (α_ X m a).inv }
    fun m a => (inferInstance : IsIso (α_ X m a).inv)

/-- The left module functor `- ⊗ X` sends `m` to `m ⊗ X`, and its isomorphism at `a` and `m` is
the associator. -/
theorem tensorRightLeft_δₗ (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C]
    (X a m : C) :
    (tensorRightLeft C X).functor.obj m = m ⊗ X ∧
      δₗ (tensorRightLeft C X).functor a m = (α_ a m X).hom :=
  ⟨rfl, rfl⟩

/-- The right module functor `X ⊗ -` sends `m` to `X ⊗ m`, and its isomorphism at `m` and `a`
is the inverse associator. -/
theorem tensorLeftRight_δᵣ (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C]
    (X m a : C) :
    (tensorLeftRight C X).functor.obj m = X ⊗ m ∧
      δᵣ (tensorLeftRight C X).functor m a = (α_ X m a).inv :=
  ⟨rfl, rfl⟩

/-- Tensoring the rational vector spaces on the right with the plane, a left module functor
whose isomorphisms are the associators. -/
theorem tensorRightLeft_plane (a m : ModuleCat.{0} ℚ) :
    δₗ (tensorRightLeft (ModuleCat.{0} ℚ) (ModuleCat.of ℚ (ℚ × ℚ))).functor a m =
      (α_ a m (ModuleCat.of ℚ (ℚ × ℚ))).hom :=
  rfl

/-- Tensoring the rational vector spaces on the left with the plane, a right module functor
whose isomorphisms are the inverse associators. -/
theorem tensorLeftRight_plane (m a : ModuleCat.{0} ℚ) :
    δᵣ (tensorLeftRight (ModuleCat.{0} ℚ) (ModuleCat.of ℚ (ℚ × ℚ))).functor m a =
      (α_ (ModuleCat.of ℚ (ℚ × ℚ)) m a).inv :=
  rfl

/-- The identity functor of the rational vector spaces, which act on themselves on the left
and on the right by tensor products, is a left and a right module functor with identity
isomorphisms. -/
theorem idLeft_idRight_vect (a m : ModuleCat.{0} ℚ) :
    δₗ (idLeft (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).functor a m = 𝟙 (a ⊗ m) ∧
      δᵣ (idRight (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).functor m a = 𝟙 (m ⊗ a) :=
  ⟨rfl, rfl⟩

/-! ### Functors that are not module functors -/

/-- The constant functor at the ground field is the functor of no left module functor of
vector spaces: the zero space tensor the field would be isomorphic to the field. -/
theorem not_exists_leftModuleFunctor_const (k : Type u) [Field k] :
    ¬ ∃ F : LeftModuleFunctor (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k),
      F.functor = (Functor.const _).obj (ModuleCat.of k k) := by
  rintro ⟨F, hF⟩
  obtain ⟨e⟩ := nonempty_iso_actionObj_left F (ModuleCat.of k PUnit.{u + 1}) (ModuleCat.of k k)
  rw [hF] at e
  have hz : IsZero (ModuleCat.of k PUnit.{u + 1} ⊗ ModuleCat.of k k) :=
    have : Subsingleton (TensorProduct k PUnit.{u + 1} k) := inferInstance
    ModuleCat.isZero_of_subsingleton _
  have hk : IsZero (ModuleCat.of k k) := hz.of_iso e
  have : Subsingleton k := ModuleCat.subsingleton_of_isZero hk
  exact not_subsingleton k this

/-- The constant functor at the ground field is the functor of no right module functor of
vector spaces. -/
theorem not_exists_rightModuleFunctor_const (k : Type u) [Field k] :
    ¬ ∃ F : RightModuleFunctor (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k),
      F.functor = (Functor.const _).obj (ModuleCat.of k k) := by
  rintro ⟨F, hF⟩
  obtain ⟨e⟩ := nonempty_iso_actionObj_right F (ModuleCat.of k k) (ModuleCat.of k PUnit.{u + 1})
  rw [hF] at e
  have hz : IsZero (ModuleCat.of k k ⊗ ModuleCat.of k PUnit.{u + 1}) :=
    have : Subsingleton (TensorProduct k k PUnit.{u + 1}) := inferInstance
    ModuleCat.isZero_of_subsingleton _
  have hk : IsZero (ModuleCat.of k k) := hz.of_iso e
  have : Subsingleton k := ModuleCat.subsingleton_of_isZero hk
  exact not_subsingleton k this

/-! ### Module categories in `Pr` -/

section Pr

variable {k : Type u} [Field k] {A : Pr.{u, u, u + 1} k} [MonoidalCategory A]
  [Pr.IsTensorCategory k A] {M N : Pr.{u, u, u + 1} k}

section

variable [MonoidalLeftAction A M] [MonoidalLeftAction A N] [Pr.IsLeftModuleCategory k A M]
  [Pr.IsLeftModuleCategory k A N]

/-- For module categories in `Pr`, a left module functor of the library, whose functor is a
1-morphism of `Pr`, is a left module functor with the same functor and isomorphisms. -/
def ofPrLeft (F : Pr.LeftModuleFunctor A M N) : LeftModuleFunctor A M N :=
  @ofLeftLinear A _ _ M _ N _ _ _ F.functor F.leftLinear

/-- A left module functor between module categories in `Pr` whose functor is linear and
cocontinuous is a left module functor of the library. -/
noncomputable def toPrLeft (F : LeftModuleFunctor A M N) [F.functor.Additive]
    [F.functor.Linear k] [PreservesColimitsOfSize.{u, u} F.functor] :
    Pr.LeftModuleFunctor A M N :=
  @Pr.LeftModuleFunctor.mk k _ A _ _ M N _ _ _ _ (@Pr.Hom.mk k _ M N F.functor ‹_› ‹_› ‹_›)
    (leftLinear F)

/-- The left module functors between module categories in `Pr` whose functor is linear and
cocontinuous are those of the library: the passage to the library's notion and back gives the
module functor again. -/
theorem ofPrLeft_toPrLeft (F : LeftModuleFunctor A M N) [F.functor.Additive]
    [F.functor.Linear k] [PreservesColimitsOfSize.{u, u} F.functor] :
    ofPrLeft (toPrLeft F) = F :=
  rfl

/-- A left module functor of the library and the left module functor it gives have the same
functor and the same isomorphisms. -/
theorem ofPrLeft_δₗ (G : Pr.LeftModuleFunctor A M N) (a : A) (m : M) :
    (ofPrLeft G).functor = G.functor ∧ δₗ (ofPrLeft G).functor a m = δₗ G.functor a m :=
  ⟨rfl, rfl⟩

end

section

variable [MonoidalRightAction A M] [MonoidalRightAction A N] [Pr.IsRightModuleCategory k A M]
  [Pr.IsRightModuleCategory k A N]

/-- For module categories in `Pr`, a right module functor of the library, whose functor is a
1-morphism of `Pr`, is a right module functor with the same functor and isomorphisms. -/
def ofPrRight (F : Pr.RightModuleFunctor A M N) : RightModuleFunctor A M N :=
  @ofRightLinear A _ _ M _ N _ _ _ F.functor F.rightLinear

/-- A right module functor between module categories in `Pr` whose functor is linear and
cocontinuous is a right module functor of the library. -/
noncomputable def toPrRight (F : RightModuleFunctor A M N) [F.functor.Additive]
    [F.functor.Linear k] [PreservesColimitsOfSize.{u, u} F.functor] :
    Pr.RightModuleFunctor A M N :=
  @Pr.RightModuleFunctor.mk k _ A _ _ M N _ _ _ _ (@Pr.Hom.mk k _ M N F.functor ‹_› ‹_› ‹_›)
    (rightLinear F)

/-- The right module functors between module categories in `Pr` whose functor is linear and
cocontinuous are those of the library: the passage to the library's notion and back gives the
module functor again. -/
theorem ofPrRight_toPrRight (F : RightModuleFunctor A M N) [F.functor.Additive]
    [F.functor.Linear k] [PreservesColimitsOfSize.{u, u} F.functor] :
    ofPrRight (toPrRight F) = F :=
  rfl

/-- A right module functor of the library and the right module functor it gives have the same
functor and the same isomorphisms. -/
theorem ofPrRight_δᵣ (G : Pr.RightModuleFunctor A M N) (m : M) (a : A) :
    (ofPrRight G).functor = G.functor ∧ δᵣ (ofPrRight G).functor m a = δᵣ G.functor m a :=
  ⟨rfl, rfl⟩

end

end Pr

end CategoryTheory.ModuleFunctorSanity
