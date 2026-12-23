/-
Lemmas on linear presheaves for the tests of the Day convolution extension: the Yoneda lemma for
linear presheaves and the uniqueness of Day convolutions.
-/
import Canon.CategoryTheory.Linear.FreeCocompletion
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Linear presheaves: Yoneda and uniqueness of Day convolutions

* `CategoryTheory.Linear.yonedaModuleDesc`: the morphism from a representable linear presheaf to
  a linear presheaf `F` that an element of `F` gives, with its value on the identity.
* `CategoryTheory.Linear.DayConvolution.iso`: two Day convolutions of the same two linear
  presheaves are isomorphic.
* `CategoryTheory.Linear.DayConvolution.ofIso`: a linear presheaf isomorphic to a Day convolution
  is a Day convolution.
-/

open CategoryTheory MonoidalCategory Limits Opposite

universe w

namespace CategoryTheory

namespace Linear

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]

/-- A linear presheaf sends the zero morphism to zero. -/
theorem LeftModule.map_zero_op (F : LeftModule k A) (X Y : A) :
    F.obj.map (0 : X ⟶ Y).op = 0 := by
  have h := F.property (1 : k) (0 : X ⟶ Y) 0
  rw [one_smul, one_smul, add_zero] at h
  exact left_eq_add.1 h

/-- A linear presheaf is additive on morphisms. -/
theorem LeftModule.map_add_op (F : LeftModule k A) {X Y : A} (f g : X ⟶ Y) :
    F.obj.map (f + g).op = F.obj.map f.op + F.obj.map g.op := by
  have h := F.property (1 : k) f g
  rwa [one_smul, one_smul] at h

/-- A linear presheaf commutes with multiples of morphisms. -/
theorem LeftModule.map_smul_op (F : LeftModule k A) {X Y : A} (r : k) (f : X ⟶ Y) :
    F.obj.map (r • f).op = r • F.obj.map f.op := by
  have h := F.property r f 0
  rwa [add_zero, LeftModule.map_zero_op, add_zero] at h

/-- The Yoneda lemma for linear presheaves: the morphism from the presheaf represented by `X`
to the linear presheaf `F` that sends a morphism `f : a ⟶ X` to `F(f)(s)`. -/
def yonedaModuleDesc (F : LeftModule k A) {X : A} (s : F.obj.obj (op X)) :
    (yonedaModule k A).obj X ⟶ F :=
  ObjectProperty.homMk
    { app := fun a => ModuleCat.ofHom
        { toFun := fun f : a.unop ⟶ X => (F.obj.map f.op).hom s
          map_add' := fun f g => by
            rw [LeftModule.map_add_op]
            rfl
          map_smul' := fun r f => by
            rw [LeftModule.map_smul_op]
            rfl }
      naturality := fun a b h => by
        refine ModuleCat.hom_ext (LinearMap.ext fun (f : a.unop ⟶ X) => ?_)
        change (F.obj.map (h.unop ≫ f).op).hom s = (F.obj.map h).hom ((F.obj.map f.op).hom s)
        rw [op_comp, Functor.map_comp]
        rfl }

/-- The Yoneda morphism of `s` sends the identity of `X` to `s`. -/
theorem yonedaModuleDesc_app_id (F : LeftModule k A) {X : A} (s : F.obj.obj (op X)) :
    ((yonedaModuleDesc F s).hom.app (op X)).hom (𝟙 X) = s := by
  change (F.obj.map (𝟙 X).op).hom s = s
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The Yoneda morphism of `s` sends a morphism `f` to `F(f)(s)`. -/
theorem yonedaModuleDesc_app (F : LeftModule k A) {X a : A} (s : F.obj.obj (op X)) (f : a ⟶ X) :
    ((yonedaModuleDesc F s).hom.app (op a)).hom f = (F.obj.map f.op).hom s :=
  rfl

variable [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- Two Day convolutions of the same two linear presheaves are isomorphic. -/
noncomputable def DayConvolution.iso {F G : LeftModule k A} (d d' : DayConvolution k F G) :
    d.obj ≅ d'.obj where
  hom := (d.existsUnique_desc d'.obj d'.unit).exists.choose
  inv := (d'.existsUnique_desc d.obj d.unit).exists.choose
  hom_inv_id := by
    have h1 := (d.existsUnique_desc d'.obj d'.unit).exists.choose_spec
    have h2 := (d'.existsUnique_desc d.obj d.unit).exists.choose_spec
    refine (d.existsUnique_desc d.obj d.unit).unique ?_ ?_
    · change d.unit ≫ Functor.whiskerLeft (tensor Aᵒᵖ) (_ ≫ _) = d.unit
      rw [Functor.whiskerLeft_comp, ← Category.assoc, h1, h2]
    · change d.unit ≫ Functor.whiskerLeft (tensor Aᵒᵖ) (𝟙 _) = d.unit
      rw [Functor.whiskerLeft_id', Category.comp_id]
  inv_hom_id := by
    have h1 := (d.existsUnique_desc d'.obj d'.unit).exists.choose_spec
    have h2 := (d'.existsUnique_desc d.obj d.unit).exists.choose_spec
    refine (d'.existsUnique_desc d'.obj d'.unit).unique ?_ ?_
    · change d'.unit ≫ Functor.whiskerLeft (tensor Aᵒᵖ) (_ ≫ _) = d'.unit
      rw [Functor.whiskerLeft_comp, ← Category.assoc, h2, h1]
    · change d'.unit ≫ Functor.whiskerLeft (tensor Aᵒᵖ) (𝟙 _) = d'.unit
      rw [Functor.whiskerLeft_id', Category.comp_id]

/-- A linear presheaf isomorphic to a Day convolution of two linear presheaves is a Day
convolution of them, with the universal map carried along the isomorphism. -/
def DayConvolution.ofIso {F G : LeftModule k A} (d : DayConvolution k F G) {P : LeftModule k A}
    (e : P ≅ d.obj) : DayConvolution k F G where
  obj := P
  unit := d.unit ≫ Functor.whiskerLeft (tensor Aᵒᵖ) e.inv.hom
  existsUnique_desc H α := by
    obtain ⟨β, hβ, hu⟩ := d.existsUnique_desc H α
    refine ⟨e.hom ≫ β, ?_, fun β' hβ' => ?_⟩
    · change (d.unit ≫ Functor.whiskerLeft (tensor Aᵒᵖ) e.inv.hom) ≫
        Functor.whiskerLeft (tensor Aᵒᵖ) (e.hom.hom ≫ β.hom) = α
      rw [Category.assoc, ← Functor.whiskerLeft_comp, ← Category.assoc e.inv.hom]
      change d.unit ≫ Functor.whiskerLeft (tensor Aᵒᵖ) ((e.inv ≫ e.hom).hom ≫ β.hom) = α
      rw [e.inv_hom_id]
      change d.unit ≫ Functor.whiskerLeft (tensor Aᵒᵖ) (𝟙 d.obj.obj ≫ β.hom) = α
      rw [Category.id_comp]
      exact hβ
    · have h : e.inv ≫ β' = β := by
        refine hu _ ?_
        change d.unit ≫ Functor.whiskerLeft (tensor Aᵒᵖ) (e.inv.hom ≫ β'.hom) = α
        rw [Functor.whiskerLeft_comp, ← Category.assoc]
        exact hβ'
      rw [← h, e.hom_inv_id_assoc]

end Linear

end CategoryTheory
