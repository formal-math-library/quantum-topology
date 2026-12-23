/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Category.lean
  Copyright (c) 2018 Michael Jendrusch. Authors: Michael Jendrusch, Kim Morrison, Bhavik Mehta, Jakob von Raumer
-/
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.LinearAlgebra.TensorProduct.Map


universe w v u v₁ v₂ u₁ u₂

namespace CategoryTheory

open scoped TensorProduct

/-- A differential graded category over a commutative ring `R`, homologically graded, given by its
underlying `R`-linear category: every module of morphisms `X ⟶ Y` is the direct sum of submodules
`homDeg X Y n` indexed by the degrees `n : ℤ`, and carries a differential `d` of degree `-1` with
square zero.  The identities have degree `0`, composition adds degrees, and the Leibniz rule
holds: for `f : X ⟶ Y` and `g : Y ⟶ Z` with `g` of degree `q`, the differential of `g ∘ f`, which
is written `f ≫ g`, is `(d g) ∘ f + (-1)^q g ∘ (d f)`.

See more: lurie-ha p.80
Convention: the complex of morphisms from `X` to `Y` is given by its total module `X ⟶ Y`, the direct sum of its graded pieces, so composition is given on all morphisms and is bilinear by linearity of the category. -/
class ChainDGCategory (R : outParam (Type w)) [CommRing R] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear R C] where
  homDeg : ∀ X Y : C, ℤ → Submodule R (X ⟶ Y)
  decomposition : ∀ X Y : C, DirectSum.Decomposition (homDeg X Y)
  d : ∀ X Y : C, (X ⟶ Y) →ₗ[R] (X ⟶ Y)
  d_mem : ∀ {X Y : C} {n : ℤ} {f : X ⟶ Y}, f ∈ homDeg X Y n → d X Y f ∈ homDeg X Y (n - 1)
  d_d : ∀ {X Y : C} (f : X ⟶ Y), d X Y (d X Y f) = 0
  id_mem : ∀ X : C, 𝟙 X ∈ homDeg X X 0
  comp_mem : ∀ {X Y Z : C} {p q : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z},
    f ∈ homDeg X Y p → g ∈ homDeg Y Z q → f ≫ g ∈ homDeg X Z (p + q)
  d_comp : ∀ {X Y Z : C} {q : ℤ} (f : X ⟶ Y) {g : Y ⟶ Z}, g ∈ homDeg Y Z q →
    d X Z (f ≫ g) = f ≫ d Y Z g + q.negOnePow • (d X Y f ≫ g)

namespace ChainDGCategory

variable {R : Type w} [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

instance {X Y : C} : DirectSum.Decomposition (homDeg X Y) := decomposition X Y

def closed : MorphismProperty C := fun X Y f => d X Y f = 0

def closedDegZero : MorphismProperty C := fun X Y f => f ∈ homDeg X Y 0 ∧ d X Y f = 0

instance : (closed C).IsMultiplicative where
  id_mem X := by
    show d X X (𝟙 X) = 0
    simpa only [Category.comp_id, Category.id_comp, Int.negOnePow_zero, one_smul, left_eq_add]
      using d_comp (𝟙 X) (id_mem X)
  comp_mem {X Y Z} f g (hf : d X Y f = 0) (hg : d Y Z g = 0) := by
    show d X Z (f ≫ g) = 0
    have key : ∀ g' : Y ⟶ Z, d X Z (f ≫ g') = f ≫ d Y Z g' := fun g' => by
      refine DirectSum.Decomposition.inductionOn (homDeg Y Z) ?_ (fun m => ?_)
        (fun a b ha hb => ?_) g'
      · simp only [Limits.comp_zero, map_zero]
      · simp only [d_comp f m.2, hf, Limits.zero_comp, smul_zero, add_zero]
      · rw [Preadditive.comp_add, map_add, ha, hb, map_add, Preadditive.comp_add]
    rw [key, hg, Limits.comp_zero]

instance : (closedDegZero C).IsMultiplicative where
  id_mem X := ⟨id_mem X, (closed C).id_mem X⟩
  comp_mem f g hf hg :=
    ⟨by simpa only [add_zero] using comp_mem hf.1 hg.1, (closed C).comp_mem f g hf.2 hg.2⟩

abbrev ZeroCycleCategory := WideSubcategory (closedDegZero C)

def zeroBoundaryRel : HomRel (ZeroCycleCategory C) :=
  fun X Y f g => ∃ h ∈ homDeg X.obj Y.obj 1, d X.obj Y.obj h = f.hom - g.hom

instance : Congruence (zeroBoundaryRel C) where
  equivalence :=
    { refl _ := ⟨0, zero_mem _, by rw [map_zero, sub_self]⟩
      symm := fun ⟨h, hh, e⟩ => ⟨-h, neg_mem hh, by rw [map_neg, e, neg_sub]⟩
      trans := fun ⟨h, hh, e⟩ ⟨h', hh', e'⟩ =>
        ⟨h + h', add_mem hh hh', by rw [map_add, e, e', sub_add_sub_cancel]⟩ }
  comp_left k := fun ⟨h, hh, e⟩ => ⟨k.hom ≫ h, zero_add (1 : ℤ) ▸ comp_mem k.property.1 hh,
    by rw [d_comp _ hh, k.property.2, Limits.zero_comp, smul_zero, add_zero, e,
      Preadditive.comp_sub]; rfl⟩
  comp_right k := fun ⟨h, hh, e⟩ => ⟨h ≫ k.hom, add_zero (1 : ℤ) ▸ comp_mem hh k.property.1,
    by rw [d_comp _ k.property.1, k.property.2, Limits.comp_zero, zero_add, Int.negOnePow_zero,
      one_smul, e, Preadditive.sub_comp]; rfl⟩

def quasiIso : MorphismProperty (ZeroCycleCategory C) :=
  fun _ _ f => IsIso ((Quotient.functor (zeroBoundaryRel C)).map f)

def boundaryRel : HomRel (WideSubcategory (closed C)) :=
  fun X Y f g => ∃ h, d X.obj Y.obj h = f.hom - g.hom

end ChainDGCategory

open ChainDGCategory

class DGSymmetricMonoidalCategory (R : outParam (Type w)) [CommRing R] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear R C] [ChainDGCategory R C] where
  tensorObj : C → C → C
  tensorHom : ∀ {X X' Y Y' : C},
    (X ⟶ X') →ₗ[R] (Y ⟶ Y') →ₗ[R] (tensorObj X Y ⟶ tensorObj X' Y')
  tensorHom_mem : ∀ {X X' Y Y' : C} {p q : ℤ} {f : X ⟶ X'} {g : Y ⟶ Y'},
    f ∈ homDeg X X' p → g ∈ homDeg Y Y' q → tensorHom f g ∈ homDeg _ _ (p + q)
  d_tensorHom : ∀ {X X' Y Y' : C} {p : ℤ} {f : X ⟶ X'} (g : Y ⟶ Y'), f ∈ homDeg X X' p →
    d _ _ (tensorHom f g) = tensorHom (d X X' f) g + p.negOnePow • tensorHom f (d Y Y' g)
  tensorHom_id : ∀ X Y : C, tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y)
  tensorHom_comp : ∀ {X X' X'' Y Y' Y'' : C} {p q : ℤ} {f : X ⟶ X'} (f' : X' ⟶ X'')
    (g : Y ⟶ Y') {g' : Y' ⟶ Y''}, f ∈ homDeg X X' p → g' ∈ homDeg Y' Y'' q →
    tensorHom f g ≫ tensorHom f' g' = (p * q).negOnePow • tensorHom (f ≫ f') (g ≫ g')
  associator : ∀ X Y Z : C, tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z)
  associator_mem : ∀ X Y Z : C, closedDegZero C (associator X Y Z).hom
  associator_naturality : ∀ {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
    tensorHom (tensorHom f g) h ≫ (associator X' Y' Z').hom =
      (associator X Y Z).hom ≫ tensorHom f (tensorHom g h)
  braiding : ∀ X Y : C, tensorObj X Y ≅ tensorObj Y X
  braiding_mem : ∀ X Y : C, closedDegZero C (braiding X Y).hom
  braiding_naturality : ∀ {X X' Y Y' : C} {p q : ℤ} {f : X ⟶ X'} {g : Y ⟶ Y'},
    f ∈ homDeg X X' p → g ∈ homDeg Y Y' q →
    tensorHom f g ≫ (braiding X' Y').hom = (p * q).negOnePow • ((braiding X Y).hom ≫ tensorHom g f)
  pentagon : ∀ W X Y Z : C, tensorHom (associator W X Y).hom (𝟙 Z) ≫
      (associator W (tensorObj X Y) Z).hom ≫ tensorHom (𝟙 W) (associator X Y Z).hom =
    (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom
  hexagon : ∀ X Y Z : C, (associator X Y Z).hom ≫ (braiding X (tensorObj Y Z)).hom ≫
      (associator Y Z X).hom = tensorHom (braiding X Y).hom (𝟙 Z) ≫ (associator Y X Z).hom ≫
    tensorHom (𝟙 Y) (braiding X Z).hom
  symmetry : ∀ X Y : C, (braiding X Y).hom ≫ (braiding Y X).hom = 𝟙 (tensorObj X Y)

open DGSymmetricMonoidalCategory

variable (R : Type w) [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]

namespace ChainDGCategory

variable {R C}

def gradedScale (c : ℤ → R) (X Y : C) : (X ⟶ Y) →ₗ[R] (X ⟶ Y) :=
  DirectSum.toModule R ℤ (X ⟶ Y) (fun n => c n • (homDeg X Y n).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv (homDeg X Y)).toLinearMap

variable (C) in
instance : Congruence (boundaryRel C) where
  equivalence :=
    { refl _ := ⟨0, by rw [map_zero, sub_self]⟩
      symm := fun ⟨h, e⟩ => ⟨-h, by rw [map_neg, e, neg_sub]⟩
      trans := fun ⟨h, e⟩ ⟨h', e'⟩ => ⟨h + h', by rw [map_add, e, e', sub_add_sub_cancel]⟩ }
  comp_left {X Y Z} k := fun ⟨h, e⟩ => by
    refine ⟨k.hom ≫ h, ?_⟩
    have key : ∀ h' : Y.obj ⟶ Z.obj, d X.obj Z.obj (k.hom ≫ h') = k.hom ≫ d Y.obj Z.obj h' :=
      fun h' => by
        refine DirectSum.Decomposition.inductionOn (homDeg Y.obj Z.obj) ?_ (fun m => ?_)
          (fun a b ha hb => ?_) h'
        · simp only [Limits.comp_zero, map_zero]
        · rw [d_comp k.hom m.2, show d X.obj Y.obj k.hom = 0 from k.property, Limits.zero_comp,
            smul_zero, add_zero]
        · rw [Preadditive.comp_add, map_add, ha, hb, map_add, Preadditive.comp_add]
    rw [key, e, Preadditive.comp_sub]
    rfl
  comp_right {X Y Z _ _} k := fun ⟨h, e⟩ => by
    let s := gradedScale (C := C) (fun n => ((n.negOnePow : ℤ) : R))
    refine ⟨h ≫ s Y.obj Z.obj k.hom, ?_⟩
    have hs : ∀ {n : ℤ} {f : Y.obj ⟶ Z.obj}, f ∈ homDeg Y.obj Z.obj n →
        s Y.obj Z.obj f = ((n.negOnePow : ℤ) : R) • f := fun {n f} hf => by
      obtain ⟨m, rfl⟩ : ∃ m : homDeg Y.obj Z.obj n, (m : Y.obj ⟶ Z.obj) = f := ⟨⟨f, hf⟩, rfl⟩
      simp only [s, gradedScale, LinearMap.comp_apply, LinearEquiv.coe_coe,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← DirectSum.lof_eq_of R,
        DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply]
    have key : ∀ k' : Y.obj ⟶ Z.obj, d X.obj Z.obj (h ≫ s Y.obj Z.obj k') =
        d X.obj Y.obj h ≫ k' - h ≫ s Y.obj Z.obj (d Y.obj Z.obj k') := fun k' => by
      refine DirectSum.Decomposition.inductionOn (homDeg Y.obj Z.obj) ?_ (@fun q m => ?_)
        (fun a b ha hb => ?_) k'
      · simp only [map_zero, Limits.comp_zero, sub_zero]
      · rw [hs m.2, hs (d_mem m.2), Linear.comp_smul, map_smul, d_comp h m.2, Linear.comp_smul,
          Int.negOnePow_sub, Int.negOnePow_one, smul_add, Units.smul_def,
          ← Int.cast_smul_eq_zsmul R, smul_smul]
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one,
          one_smul, mul_neg_one, Units.val_neg, Int.cast_neg, neg_smul, sub_neg_eq_add, add_comm]
      · rw [map_add, Preadditive.comp_add, map_add, ha, hb, map_add, map_add,
          Preadditive.comp_add, Preadditive.comp_add]
        abel
    rw [key, show d Y.obj Z.obj k.hom = 0 from k.property, map_zero, Limits.comp_zero, sub_zero, e,
      Preadditive.sub_comp]
    rfl

variable (R) {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]

abbrev TensorHom (x y : A × B) : Type (max v₁ v₂) := (x.1 ⟶ y.1) ⊗[R] (x.2 ⟶ y.2)

def tensorHomDeg (x y : A × B) (n : ℤ) : Submodule R (TensorHom R x y) :=
  ⨆ p : ℤ, Submodule.map₂ (TensorProduct.mk R _ _) (homDeg x.1 y.1 p) (homDeg x.2 y.2 (n - p))

def tensorD (x y : A × B) : TensorHom R x y →ₗ[R] TensorHom R x y :=
  TensorProduct.map (d x.1 y.1) LinearMap.id +
    TensorProduct.map (gradedScale (fun n => ((n.negOnePow : ℤ) : R)) x.1 y.1) (d x.2 y.2)

def tensorComp (x y z : A × B) : TensorHom R x y →ₗ[R] TensorHom R y z →ₗ[R] TensorHom R x z :=
  let e := gradedScale (fun n => if Even n then 1 else 0) y.2 z.2
  (TensorProduct.map₂ (Linear.comp x.1 y.1 z.1).flip ((Linear.comp x.2 y.2 z.2).flip ∘ₗ e) +
    TensorProduct.map₂ ((Linear.comp x.1 y.1 z.1).flip.compl₂
      (gradedScale (fun n => ((n.negOnePow : ℤ) : R)) x.1 y.1))
      ((Linear.comp x.2 y.2 z.2).flip ∘ₗ (LinearMap.id - e))).flip

variable [DGSymmetricMonoidalCategory R A] [DGSymmetricMonoidalCategory R B]

abbrev tensorProdObj (x y : A × B) : A × B := (tensorObj x.1 y.1, tensorObj x.2 y.2)

def tensorProdHom (x x' y y' : A × B) : TensorHom R x x' →ₗ[R] TensorHom R y y' →ₗ[R]
    TensorHom R (tensorProdObj R x y) (tensorProdObj R x' y') :=
  let e := gradedScale (fun n => if Even n then 1 else 0) x.2 x'.2
  TensorProduct.map₂ (tensorHom (X := x.1) (X' := x'.1) (Y := y.1) (Y' := y'.1))
      (tensorHom (X := x.2) (X' := x'.2) (Y := y.2) (Y' := y'.2) ∘ₗ e) +
    TensorProduct.map₂ ((tensorHom (X := x.1) (X' := x'.1) (Y := y.1) (Y' := y'.1)).compl₂
      (gradedScale (fun n => ((n.negOnePow : ℤ) : R)) y.1 y'.1))
      (tensorHom (X := x.2) (X' := x'.2) (Y := y.2) (Y' := y'.2) ∘ₗ (LinearMap.id - e))

end ChainDGCategory

end CategoryTheory
