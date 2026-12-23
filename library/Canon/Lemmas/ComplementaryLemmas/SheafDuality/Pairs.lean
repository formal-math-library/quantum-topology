import Canon.Lemmas.ComplementaryLemmas.FourFunctors.Families
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.VectorSpaces
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.RingTheory.Flat.Basic

/-!
# Tensor products of vector spaces, and pairs of objects

The tensor product of the triangulated category of `ℚ`-vector spaces is exact. The objects of a
triangulated category embed into the pairs of objects by `X ↦ (X, 0)`, which is adjoint on both
sides to the first member; the pairs of this form are a localizing subcategory.
-/

universe v u

open CategoryTheory Limits MonoidalCategory Pretriangulated
open scoped ZeroObject

noncomputable section

namespace ComplementaryLemmas

namespace IsExactTriangleHom

variable {X Y Z : ModuleCat.{0} ℚ} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X}

/-- Tensor products with a vector space preserve exact triangles. -/
theorem whiskerLeft (H : IsExactTriangleHom f g h) (W : ModuleCat.{0} ℚ) :
    IsExactTriangleHom (W ◁ f) (W ◁ g) (W ◁ h) :=
  ⟨LinearMap.exact_iff.1 (Module.Flat.lTensor_exact W (LinearMap.exact_iff.2 H.1)),
    LinearMap.exact_iff.1 (Module.Flat.lTensor_exact W (LinearMap.exact_iff.2 H.2.1)),
    LinearMap.exact_iff.1 (Module.Flat.lTensor_exact W (LinearMap.exact_iff.2 H.2.2))⟩

/-- Tensor products with a vector space preserve exact triangles. -/
theorem whiskerRight (H : IsExactTriangleHom f g h) (W : ModuleCat.{0} ℚ) :
    IsExactTriangleHom (f ▷ W) (g ▷ W) (h ▷ W) :=
  ⟨LinearMap.exact_iff.1 (Module.Flat.rTensor_exact W (LinearMap.exact_iff.2 H.1)),
    LinearMap.exact_iff.1 (Module.Flat.rTensor_exact W (LinearMap.exact_iff.2 H.2.1)),
    LinearMap.exact_iff.1 (Module.Flat.rTensor_exact W (LinearMap.exact_iff.2 H.2.2))⟩

/-- An identity may be appended to the third map. -/
theorem comp_id (H : IsExactTriangleHom f g h) : IsExactTriangleHom f g (h ≫ 𝟙 X) := by
  rwa [Category.comp_id]

end IsExactTriangleHom

namespace Vec

instance : SymmetricCategory Vec := inferInstanceAs (SymmetricCategory (ModuleCat.{0} ℚ))
instance : MonoidalPreadditive Vec := inferInstanceAs (MonoidalPreadditive (ModuleCat.{0} ℚ))
instance (W : Vec) : (tensorLeft W).CommShift ℤ := trivialCommShift _
instance (W : Vec) : (tensorRight W).CommShift ℤ := trivialCommShift _

instance (W : Vec) : (tensorLeft W).IsTriangulated where
  map_distinguished _ h := (IsExactTriangleHom.whiskerLeft h W).comp_id

instance (W : Vec) : (tensorRight W).IsTriangulated where
  map_distinguished _ h := (IsExactTriangleHom.whiskerRight h W).comp_id

instance (W : Vec) (J : Type) : PreservesColimitsOfShape (Discrete J) (tensorRight W) :=
  preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight W)

end Vec

namespace Family

section Vanishing

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] {I : Type} (i : I)

/-- The families that vanish at an index. -/
def vanishingAt : ObjectProperty (Family T I) := fun K => IsZero (K.obj i)

instance : (vanishingAt (T := T) i).IsClosedUnderIsomorphisms :=
  ⟨fun e h => h.of_iso ((eval T i).mapIso e.symm)⟩

instance : (vanishingAt (T := T) i).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, isZero_app i⟩
  isStableUnderShiftBy a := ⟨fun _ hX => (shiftFunctor T a).map_isZero hX⟩
  ext₂' X hX h₁ h₃ := ObjectProperty.le_isoClosure _ _
    (Triangle.isZero₂_of_isZero₁₃ (triangleAt i X) (hX i) h₁ h₃)

/-- A colimit of families that vanish at an index vanishes there. -/
instance (J : Type*) [Category* J] [DecidableEq I] :
    (vanishingAt (T := T) i).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro K ⟨p⟩
    have h : (⟨fun j => if j = i then 0 else 𝟙 _⟩ : K ⟶ K) = 𝟙 K := p.isColimit.hom_ext fun j =>
      hom_ext fun k => by
        by_cases hk : k = i
        · subst hk
          exact (p.prop_diag_obj j).eq_of_src _ _
        · simp [hk]
    exact (IsZero.iff_id_eq_zero _).2 (by
      have := congrArg (fun a => Hom.app a i) h
      simpa using this.symm)

end Vanishing

section Pair

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]

/-- The pair `(X, 0)`, as a functor. -/
def pairZero (T : Type u) [Category.{v} T] [Preadditive T] [HasZeroObject T] :
    T ⥤ Family T Bool where
  obj X := ⟨fun b => match b with
    | true => X
    | false => 0⟩
  map f := ⟨fun b => match b with
    | true => f
    | false => 𝟙 0⟩
  map_id _ := hom_ext fun b => match b with
    | true => rfl
    | false => rfl
  map_comp _ _ := hom_ext fun b => match b with
    | true => rfl
    | false => (Category.comp_id _).symm

/-- The first member is left adjoint to `X ↦ (X, 0)`. -/
def evalAdj : eval T true ⊣ pairZero T where
  unit := { app _ := ⟨fun b => match b with
              | true => 𝟙 _
              | false => 0⟩
            naturality _ _ _ := hom_ext fun b => match b with
              | true => (Category.comp_id _).trans (Category.id_comp _).symm
              | false => (isZero_zero T).eq_of_tgt _ _ }
  counit := { app X := 𝟙 X
              naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm }
  left_triangle_components _ := Category.comp_id _
  right_triangle_components _ := hom_ext fun b => match b with
    | true => Category.comp_id _
    | false => (isZero_zero T).eq_of_tgt _ _

/-- The first member is right adjoint to `X ↦ (X, 0)`. -/
def pairZeroAdj : pairZero T ⊣ eval T true where
  unit := { app X := 𝟙 X
            naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm }
  counit := { app _ := ⟨fun b => match b with
                | true => 𝟙 _
                | false => 0⟩
              naturality _ _ _ := hom_ext fun b => match b with
                | true => (Category.comp_id _).trans (Category.id_comp _).symm
                | false => (isZero_zero T).eq_of_src _ _ }
  left_triangle_components _ := hom_ext fun b => match b with
    | true => Category.comp_id _
    | false => (isZero_zero T).eq_of_src _ _
  right_triangle_components _ := Category.comp_id _

variable [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- The members of a shifted family are the shifted members. -/
def evalShift {I : Type} (i : I) (n : ℤ) :
    shiftFunctor (Family T I) n ⋙ eval T i ≅ eval T i ⋙ shiftFunctor T n :=
  Iso.refl _

instance {I : Type} (i : I) : (eval T i).CommShift ℤ where
  commShiftIso := evalShift i
  commShiftIso_zero := by
    ext K
    rw [Functor.CommShift.isoZero_hom_app]
    exact ((congrArg (· ≫ _) (shiftZero_hom_app K i)).trans (Iso.hom_inv_id_app _ _)).symm
  commShiftIso_add n m := by
    ext K
    rw [Functor.CommShift.isoAdd_hom_app]
    have key {A B : T} (e : A ≅ (shiftFunctor T m).obj B) :
        e.hom ≫ 𝟙 _ ≫ (shiftFunctor T m).map (𝟙 B) ≫ e.inv = 𝟙 A := by simp
    exact ((congrArg (· ≫ _) (shiftAdd_hom_app n m K i)).trans
      (key ((shiftFunctorAdd T n m).app (K.obj i)))).symm

instance {I : Type} (i : I) : (eval T i).IsTriangulated where
  map_distinguished X hX := isomorphic_distinguished _ (hX i) _ <|
    Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((congrArg (_ ≫ ·) ((shiftFunctor T 1).map_id _)).trans ((Category.comp_id _).trans
        ((Category.comp_id (X.mor₃.app i)).trans (Category.id_comp _).symm)))

instance : (pairZero T).CommShift ℤ := (evalAdj (T := T)).rightAdjointCommShift ℤ

instance : (evalAdj (T := T)).CommShift ℤ := (evalAdj (T := T)).commShift_of_leftAdjoint ℤ

instance : (pairZero T).IsTriangulated := (evalAdj (T := T)).isTriangulated_rightAdjoint

end Pair

end Family

end ComplementaryLemmas
