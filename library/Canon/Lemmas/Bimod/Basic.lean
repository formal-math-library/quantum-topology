import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Bimodules over an algebra of a linear monoidal category

Mathlib's `Bimod A B` is the category of bimodule objects over two monoid objects `A`, `B` of a
monoidal category `C`, and `Bimod.monBicategory` the bicategory of monoid objects and
bimodules, with the tensor product over the middle algebra as composition.

* `Bimod.bimodPreadditive`, `Bimod.bimodLinear`: when `C` is preadditive (linear over `k`) with a
  bilinear tensor product, so is `Bimod A B`; sums and scalar multiples of bimodule maps are
  those of the underlying morphisms.
* `BimodCatB A`: the monoidal category of `A`-`A`-bimodules, with tensor product `M ⊗_A N` and
  unit object `A`; it is the endomorphism category of `A` in the bicategory of bimodules.

The structures on `Bimod A B` are local instances, so that importing this file does not change
what Mathlib's type carries: a file that adds or scales maps of bimodules over two algebras
switches them on with `attribute [local instance]`. The category `BimodCatB A` carries the
preadditive and the linear structure as instances.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

theorem hom_injective (M N : Bimod A B) :
    Function.Injective (fun f : M ⟶ N => f.hom) := fun _ _ h => Bimod.hom_ext _ _ h

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

theorem whiskerLeft_neg' (X : C) {Y Z : C} (f : Y ⟶ Z) : X ◁ (-f) = -(X ◁ f) :=
  (tensorLeft X).map_neg

theorem neg_whiskerRight' {Y Z : C} (f : Y ⟶ Z) (X : C) : (-f) ▷ X = -(f ▷ X) :=
  (tensorRight X).map_neg

theorem whiskerLeft_sub' (X : C) {Y Z : C} (f g : Y ⟶ Z) : X ◁ (f - g) = X ◁ f - X ◁ g :=
  (tensorLeft X).map_sub

theorem sub_whiskerRight' {Y Z : C} (f g : Y ⟶ Z) (X : C) : (f - g) ▷ X = f ▷ X - g ▷ X :=
  (tensorRight X).map_sub

theorem whiskerLeft_nsmul' (X : C) {Y Z : C} (n : ℕ) (f : Y ⟶ Z) : X ◁ (n • f) = n • X ◁ f :=
  (tensorLeft X).map_nsmul

theorem nsmul_whiskerRight' {Y Z : C} (n : ℕ) (f : Y ⟶ Z) (X : C) : (n • f) ▷ X = n • f ▷ X :=
  (tensorRight X).map_nsmul

theorem whiskerLeft_zsmul' (X : C) {Y Z : C} (n : ℤ) (f : Y ⟶ Z) : X ◁ (n • f) = n • X ◁ f :=
  (tensorLeft X).map_zsmul

theorem zsmul_whiskerRight' {Y Z : C} (n : ℤ) (f : Y ⟶ Z) (X : C) : (n • f) ▷ X = n • f ▷ X :=
  (tensorRight X).map_zsmul

local instance homZero (M N : Bimod A B) : Zero (M ⟶ N) :=
  ⟨{ hom := 0, left_act_hom := by simp, right_act_hom := by simp }⟩

local instance homAdd (M N : Bimod A B) : Add (M ⟶ N) :=
  ⟨fun f g =>
    { hom := f.hom + g.hom
      left_act_hom := by
        simp [Preadditive.comp_add, Preadditive.add_comp, MonoidalPreadditive.whiskerLeft_add]
      right_act_hom := by
        simp [Preadditive.comp_add, Preadditive.add_comp, MonoidalPreadditive.add_whiskerRight] }⟩

local instance homNeg (M N : Bimod A B) : Neg (M ⟶ N) :=
  ⟨fun f =>
    { hom := -f.hom
      left_act_hom := by simp [whiskerLeft_neg']
      right_act_hom := by simp [neg_whiskerRight'] }⟩

local instance homSub (M N : Bimod A B) : Sub (M ⟶ N) :=
  ⟨fun f g =>
    { hom := f.hom - g.hom
      left_act_hom := by
        simp [Preadditive.comp_sub, Preadditive.sub_comp, whiskerLeft_sub']
      right_act_hom := by
        simp [Preadditive.comp_sub, Preadditive.sub_comp, sub_whiskerRight'] }⟩

local instance homNSMul (M N : Bimod A B) : SMul ℕ (M ⟶ N) :=
  ⟨fun n f =>
    { hom := n • f.hom
      left_act_hom := by
        simp [whiskerLeft_nsmul']
      right_act_hom := by
        simp [nsmul_whiskerRight'] }⟩

local instance homZSMul (M N : Bimod A B) : SMul ℤ (M ⟶ N) :=
  ⟨fun n f =>
    { hom := n • f.hom
      left_act_hom := by
        simp [whiskerLeft_zsmul']
      right_act_hom := by
        simp [zsmul_whiskerRight'] }⟩

@[simp] theorem zero_hom (M N : Bimod A B) : (0 : M ⟶ N).hom = 0 := rfl

local instance bimodAddCommGroup (M N : Bimod A B) : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup (fun f : M ⟶ N => f.hom) (hom_injective M N) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Bimodules over two algebras of a preadditive monoidal category whose tensor product is
additive in each variable form a preadditive category. -/
local instance bimodPreadditive : Preadditive (Bimod A B) where
  homGroup M N := bimodAddCommGroup M N
  add_comp _ _ _ _ _ _ := Bimod.hom_ext _ _ (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Bimod.hom_ext _ _ (Preadditive.comp_add ..)

instance forget_additive : (forget (A := A) (B := B)).Additive where
  map_add := rfl

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

local instance homSMul (M N : Bimod A B) : SMul k (M ⟶ N) :=
  ⟨fun r f =>
    { hom := r • f.hom
      left_act_hom := by
        simp [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul]
      right_act_hom := by
        simp [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.smul_whiskerRight] }⟩

/-- Bimodules over two algebras of a `k`-linear monoidal category whose tensor product is
`k`-linear in each variable form a `k`-linear category. -/
local instance bimodLinear : Linear k (Bimod A B) where
  homModule M N :=
    Function.Injective.module k
      ({ toFun := fun f : M ⟶ N => f.hom, map_zero' := rfl, map_add' := fun _ _ => rfl } :
        (M ⟶ N) →+ (M.X ⟶ N.X)) (hom_injective M N) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := Bimod.hom_ext _ _ (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Bimod.hom_ext _ _ (Linear.comp_smul ..)

instance forget_linear : (forget (A := A) (B := B)).Linear k where
  map_smul _ _ := rfl

end Preadditive

end Bimod

section BimodCatB

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The category of `A`-`A`-bimodules of an algebra `A` of a monoidal category, as a type of
its own: it carries the monoidal structure whose tensor product is `M ⊗_A N`. -/
def BimodCatB (A : Mon C) : Type (max u v) := Bimod A A

namespace BimodCatB

variable (A : Mon C)

instance category : Category.{v} (BimodCatB A) := inferInstanceAs (Category.{v} (Bimod A A))

instance preadditive [Preadditive C] [MonoidalPreadditive C] : Preadditive (BimodCatB A) :=
  inferInstanceAs (Preadditive (Bimod A A))

instance linear (k : Type w) [Semiring k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] : Linear k (BimodCatB A) :=
  inferInstanceAs (Linear k (Bimod A A))

/-- The forgetful functor from `A`-`A`-bimodules to the ambient category. -/
def forget : BimodCatB A ⥤ C := Bimod.forget (A := A) (B := A)

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.monBicategory in
/-- The monoidal category of `A`-`A`-bimodules: the tensor product is the tensor product over
`A`, the unit object is `A` itself; associator and unitors are those of the bicategory of
algebras and bimodules. -/
noncomputable instance monoidalCategory : MonoidalCategory (BimodCatB A) :=
  inferInstanceAs (MonoidalCategory (EndMonoidal (C := Mon C) A))

end BimodCatB

end BimodCatB
