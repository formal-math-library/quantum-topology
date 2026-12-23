import Canon.Lemmas.ComplementaryLemmas.GradedVectorSpaces.Unit
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# The tensor product of graded vector spaces and the shift

The tensor product with a graded vector space on the right commutes with the shift.
-/

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.GradedVectorSpaces

variable {k : Type u} [Field k] {I : Type} [AddCommGroup I] {b : I}

/-- The identity between parts in equal degrees. -/
def partEq (X : GradedVectorSpaces k b) {s t : I} (h : s = t) : X.part s ⟶ X.part t :=
  eqToHom (congrArg X.part h)

theorem shiftFunctorZero_hom_app_apply (X : GradedVectorSpaces k b) (t : I) :
    ((shiftFunctorZero (GradedVectorSpaces k b) ℤ).hom.app X : ∀ _, _) t =
      X.partEq (show t + (0 : ℤ) • b = t by simp) :=
  Category.comp_id (X.partEq (show t + (0 : ℤ) • b = t by simp))

theorem shiftFunctorZero_inv_app_apply (X : GradedVectorSpaces k b) (t : I) :
    ((shiftFunctorZero (GradedVectorSpaces k b) ℤ).inv.app X : ∀ _, _) t =
      X.partEq (show t = t + (0 : ℤ) • b by simp) :=
  Category.id_comp (X.partEq (show t = t + (0 : ℤ) • b by simp))

theorem add_smul_eq (m n : ℤ) (t b : I) : t + (m + n) • b = t + n • b + m • b := by
  rw [add_assoc, ← add_zsmul, add_comm m]

theorem shiftFunctorAdd_hom_app_apply (X : GradedVectorSpaces k b) (m n : ℤ) (t : I) :
    ((shiftFunctorAdd (GradedVectorSpaces k b) m n).hom.app X : ∀ _, _) t =
      X.partEq (add_smul_eq m n t b) :=
  Category.comp_id (X.partEq (add_smul_eq m n t b))

theorem shiftFunctorAdd_inv_app_apply (X : GradedVectorSpaces k b) (m n : ℤ) (t : I) :
    ((shiftFunctorAdd (GradedVectorSpaces k b) m n).inv.app X : ∀ _, _) t =
      X.partEq (add_smul_eq m n t b).symm :=
  Category.id_comp (X.partEq (add_smul_eq m n t b).symm)

theorem shiftFunctorAdd'_hom_app_apply (X : GradedVectorSpaces k b) {m n l : ℤ} (h : m + n = l)
    (t : I) :
    ((shiftFunctorAdd' (GradedVectorSpaces k b) m n l h).hom.app X : ∀ _, _) t =
      X.partEq (show t + l • b = t + n • b + m • b by rw [← h, add_smul_eq]) := by
  subst h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd, shiftFunctorAdd_hom_app_apply]

variable [DecidableEq I]

/-- The inclusion of a summand in the tensor product of two graded vector spaces. -/
def summand (X Y : GradedVectorSpaces k b) {i j t : I} (h : i + j = t) :
    X.part i ⊗ Y.part j ⟶ (X ⊗ Y).part t :=
  GradedObject.Monoidal.ιTensorObj (X : GradedObject I (ModuleCat.{u} k)) Y i j t h

/-- The homomorphism from the tensor product with given values on the summands. -/
def tensorDesc {X Y : GradedVectorSpaces k b} {t : I} {A : ModuleCat.{u} k}
    (f : ∀ i j : I, i + j = t → (X.part i ⊗ Y.part j ⟶ A)) : (X ⊗ Y).part t ⟶ A :=
  GradedObject.Monoidal.tensorObjDesc (X₁ := (X : GradedObject I (ModuleCat.{u} k))) (X₂ := Y) f

@[reassoc]
theorem summand_tensorDesc {X Y : GradedVectorSpaces k b} {i j t : I} {A : ModuleCat.{u} k}
    (f : ∀ i j : I, i + j = t → (X.part i ⊗ Y.part j ⟶ A)) (h : i + j = t) :
    X.summand Y h ≫ tensorDesc f = f i j h :=
  GradedObject.Monoidal.ι_tensorObjDesc (X₁ := (X : GradedObject I (ModuleCat.{u} k))) (X₂ := Y)
    f i j h

theorem tensor_hom_ext {X Y : GradedVectorSpaces k b} {t : I} {A : ModuleCat.{u} k}
    {f g : (X ⊗ Y).part t ⟶ A}
    (h : ∀ (i j : I) (hij : i + j = t), X.summand Y hij ≫ f = X.summand Y hij ≫ g) : f = g :=
  GradedObject.Monoidal.tensorObj_ext (X₁ := (X : GradedObject I (ModuleCat.{u} k))) (X₂ := Y) f g h

@[reassoc]
theorem partEq_summand (X Y : GradedVectorSpaces k b) {i i' j t : I} (hi : i = i') (h : i + j = t) :
    X.partEq hi ▷ Y.part j ≫ X.summand Y (hi ▸ h) = X.summand Y h := by
  subst hi
  simp [partEq]

theorem partEq_summand_partEq (X Y : GradedVectorSpaces k b) {i i' j t t' : I} (hi : i = i')
    (ht : t = t') (h : i' + j = t) :
    X.partEq hi ▷ Y.part j ≫ X.summand Y h ≫ (X ⊗ Y).partEq ht =
      X.summand Y (hi ▸ h.trans ht) := by
  subst hi ht
  simp [partEq]

/-- The part of the comparison of `X⟦n⟧ ⊗ Y` with `(X ⊗ Y)⟦n⟧` in a degree. -/
def tensorShift (X Y : GradedVectorSpaces k b) (n : ℤ) (t : I) :
    (X⟦n⟧ ⊗ Y).part t ≅ (X ⊗ Y).part (t + n • b) where
  hom := tensorDesc fun i j h => X.summand Y (i := i + n • b) (by rw [← h, add_right_comm])
  inv := tensorDesc fun i j h => X.partEq (sub_add_cancel i (n • b)).symm ▷ Y.part j ≫
      (X⟦n⟧).summand Y (by rw [sub_add_eq_add_sub, h, add_sub_cancel_right])
  hom_inv_id := tensor_hom_ext fun i j h => (summand_tensorDesc_assoc _ h _).trans <|
    (summand_tensorDesc _ _).trans <|
      ((X⟦n⟧).partEq_summand Y (add_sub_cancel_right i (n • b)).symm h).trans
        (Category.comp_id _).symm
  inv_hom_id := tensor_hom_ext fun i j h => (summand_tensorDesc_assoc _ h _).trans <|
    (Category.assoc _ _ _).trans <| (congrArg _ (summand_tensorDesc _ _)).trans <|
      (X.partEq_summand Y (sub_add_cancel i (n • b)).symm h).trans (Category.comp_id _).symm

/-- The part of a homomorphism in a degree, as a morphism. -/
abbrev partHom {X Y : GradedVectorSpaces k b} (f : X ⟶ Y) (t : I) : X.part t ⟶ Y.part t :=
  (f : (X : GradedObject I (ModuleCat.{u} k)) ⟶ Y) t

@[reassoc]
theorem summand_whiskerRight {X X' : GradedVectorSpaces k b} (f : X ⟶ X')
    (Y : GradedVectorSpaces k b) {i j t : I} (h : i + j = t) :
    X.summand Y h ≫ partHom (f ▷ Y) t = partHom f i ▷ Y.part j ≫ X'.summand Y h :=
  (GradedObject.Monoidal.ι_tensorHom (X₁ := (X : GradedObject I (ModuleCat.{u} k))) (Y₁ := Y)
    f (𝟙 Y) i j t h).trans (congrArg (· ≫ _) (tensorHom_id _ _))

@[reassoc]
theorem summand_tensorShift (X Y : GradedVectorSpaces k b) (n : ℤ) {i j t : I} (h : i + j = t) :
    (X⟦n⟧).summand Y h ≫ (tensorShift X Y n t).hom =
      X.summand Y (i := i + n • b) (by rw [← h, add_right_comm]) :=
  summand_tensorDesc _ h

instance (Y : GradedVectorSpaces k b) : (tensorRight Y).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun X => GradedObject.isoMk (C := ModuleCat.{u} k) _ _ (tensorShift X Y n))
    (fun {X X'} f => GradedObject.hom_ext (C := ModuleCat.{u} k) _ _ fun t =>
      tensor_hom_ext fun i j h =>
        (summand_whiskerRight_assoc ((shiftFunctor _ n).map f) Y h _).trans <|
        (congrArg _ (summand_tensorShift X' Y n h)).trans <|
        (summand_whiskerRight f Y _).symm.trans <|
        (congrArg (· ≫ partHom (f ▷ Y) _) (summand_tensorShift X Y n h)).symm.trans
          (Category.assoc _ _ _))
  commShiftIso_zero := by
    ext X
    refine GradedObject.hom_ext (C := ModuleCat.{u} k) _ _ fun t => tensor_hom_ext fun i j h => ?_
    refine (summand_tensorShift X Y 0 h).trans ?_
    rw [Functor.CommShift.isoZero_hom_app]
    refine .trans ?_ (summand_whiskerRight_assoc _ Y h _).symm
    refine .trans ?_ (congrArg₂ (fun f g => f ▷ Y.part j ≫ X.summand Y h ≫ g)
      (shiftFunctorZero_hom_app_apply X i) (shiftFunctorZero_inv_app_apply (X ⊗ Y) t)).symm
    exact (partEq_summand_partEq X Y _ _ h).symm
  commShiftIso_add m n := by
    ext X
    refine GradedObject.hom_ext (C := ModuleCat.{u} k) _ _ fun t => tensor_hom_ext fun i j h => ?_
    refine (summand_tensorShift X Y (m + n) h).trans ?_
    rw [Functor.CommShift.isoAdd_hom_app]
    refine .trans ?_ (summand_whiskerRight_assoc _ Y h _).symm
    refine .trans ?_ (congrArg₂ (fun f g => f ▷ Y.part j ≫ (X⟦m⟧⟦n⟧).summand Y h ≫
      (tensorShift (X⟦m⟧) Y n t).hom ≫ (tensorShift X Y m (t + n • b)).hom ≫ g)
      (shiftFunctorAdd_hom_app_apply X m n i) (shiftFunctorAdd_inv_app_apply (X ⊗ Y) m n t)).symm
    refine .trans ?_ (congrArg (fun f => X.partEq (add_smul_eq m n i b) ▷ Y.part j ≫ f)
      ((summand_tensorShift_assoc (X⟦m⟧) Y n h _).trans (summand_tensorShift_assoc X Y m _ _))).symm
    exact (partEq_summand_partEq X Y _ _ _).symm

end ComplementaryLemmas.GradedVectorSpaces
