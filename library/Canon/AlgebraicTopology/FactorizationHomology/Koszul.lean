import Canon.AlgebraicTopology.FactorizationHomology.Operad
import Canon.AlgebraicTopology.FactorizationHomology.PoincareDuality
import Canon.AlgebraicTopology.FactorizationHomology.DiskAlgebra
import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Canon.TensorCat.DistinguishedInvertible
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.Matrix

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal

noncomputable section

universe w v u u₀ v₀

namespace CategoryTheory

instance Functor.constUnitMonoidal (C : Type u₀) [Category.{v₀} C] [MonoidalCategory C]
    (D : Type u) [Category.{v} D] [MonoidalCategory D] :
    ((Functor.const C).obj (𝟙_ D)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ λ_ (𝟙_ D)
      associativity := by
        intros; dsimp only [Functor.const_obj_obj, Iso.refl_hom, Functor.const_obj_map]; monoidal
      left_unitality := by
        intros; dsimp only [Functor.const_obj_obj, Iso.refl_hom, Functor.const_obj_map]; monoidal
      right_unitality := by
        intros; dsimp only [Functor.const_obj_obj, Iso.refl_hom, Functor.const_obj_map]; monoidal }

def isPointedPresheaf (C : Type u) [Category.{v} C] [HasZeroObject C] :
    ObjectProperty (Cᵒᵖ ⥤ Type w) :=
  fun F ↦ ∀ Z : C, IsZero Z → Nonempty (IsTerminal (F.obj (op Z)))

end CategoryTheory

namespace CategoryTheory

variable (D : Type u) [Category.{v} D] [MonoidalCategory D]

def NonUnitalMon.forget : NonUnitalMon D ⥤ D where
  obj A := A.X
  map f := f.hom

variable {D}

def NonUnitalMon.map {E : Type u₀} [Category.{v₀} E] [MonoidalCategory E] (F : D ⥤ E)
    [F.LaxMonoidal] : NonUnitalMon D ⥤ NonUnitalMon E where
  obj A := ⟨F.obj A.X, μ F A.X A.X ≫ F.map A.mul, by
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, A.mul_assoc,
      F.map_comp, F.map_comp, associativity_assoc, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, μ_natural_right_assoc]⟩
  map {A B} f := ⟨F.map f.hom, by
    change (μ F A.X A.X ≫ F.map A.mul) ≫ F.map f.hom =
      (F.map f.hom ⊗ₘ F.map f.hom) ≫ μ F B.X B.X ≫ F.map B.mul
    rw [Category.assoc, ← F.map_comp, f.mul_hom, F.map_comp, μ_natural_assoc]⟩
  map_id _ := NonUnitalMon.Hom.ext (F.map_id _)
  map_comp _ _ := NonUnitalMon.Hom.ext (F.map_comp _ _)

structure NonUnitalLocalization {D₀ : Type u₀} [Category.{v₀} D₀] [MonoidalCategory D₀]
    (ι : D₀ ⥤ D) where
  L : D ⥤ D₀
  adj : L ⊣ ι
  fullyFaithful : ι.FullyFaithful
  monoidal : L.Monoidal

namespace NonUnitalLocalization

attribute [instance] monoidal

variable {D₀ : Type u₀} [Category.{v₀} D₀] [MonoidalCategory D₀] {ι : D₀ ⥤ D}
  (K : NonUnitalLocalization ι)

abbrev inclLaxMonoidal : ι.LaxMonoidal := K.adj.rightAdjointLaxMonoidal

def L0 : NonUnitalMon D ⥤ NonUnitalMon D₀ := NonUnitalMon.map K.L

def incl : NonUnitalMon D₀ ⥤ NonUnitalMon D :=
  letI := K.inclLaxMonoidal
  NonUnitalMon.map ι

def adj0 : K.L0 ⊣ K.incl :=
  letI := K.inclLaxMonoidal
  Adjunction.mkOfUnitCounit
    { unit :=
        { app A := ⟨K.adj.unit.app A.X, by
            have h := NatTrans.IsMonoidal.tensor (τ := K.adj.unit) A.X A.X
            rw [Functor.LaxMonoidal.id_μ, Category.id_comp,
              Functor.LaxMonoidal.comp_μ] at h
            change A.mul ≫ K.adj.unit.app A.X = (K.adj.unit.app A.X ⊗ₘ K.adj.unit.app A.X) ≫
              μ ι _ _ ≫ ι.map (μ K.L A.X A.X ≫ K.L.map A.mul)
            rw [← K.adj.unit_naturality, ι.map_comp, ← Category.assoc, h]
            simp only [Category.assoc]⟩
          naturality _ _ f := NonUnitalMon.Hom.ext (K.adj.unit.naturality f.hom) }
      counit :=
        { app B := ⟨K.adj.counit.app B.X, by
            have h := NatTrans.IsMonoidal.tensor (τ := K.adj.counit) B.X B.X
            rw [Functor.LaxMonoidal.id_μ, Category.comp_id,
              Functor.LaxMonoidal.comp_μ] at h
            change (μ K.L _ _ ≫ K.L.map (μ ι B.X B.X ≫ ι.map B.mul)) ≫ K.adj.counit.app B.X =
              (K.adj.counit.app B.X ⊗ₘ K.adj.counit.app B.X) ≫ B.mul
            have hn : K.L.map (ι.map B.mul) ≫ K.adj.counit.app B.X =
                K.adj.counit.app (B.X ⊗ B.X) ≫ B.mul := K.adj.counit.naturality B.mul
            rw [K.L.map_comp, Category.assoc, Category.assoc, hn, ← Category.assoc,
              ← Category.assoc, h]⟩
          naturality _ _ f := NonUnitalMon.Hom.ext (K.adj.counit.naturality f.hom) }
      left_triangle := NatTrans.ext (funext fun A ↦ NonUnitalMon.Hom.ext (by
        change K.L.map (K.adj.unit.app A.X) ≫ 𝟙 _ ≫ K.adj.counit.app (K.L.obj A.X) = 𝟙 _
        rw [Category.id_comp]
        exact K.adj.left_triangle_components A.X))
      right_triangle := NatTrans.ext (funext fun B ↦ NonUnitalMon.Hom.ext (by
        change K.adj.unit.app (ι.obj B.X) ≫ 𝟙 _ ≫ ι.map (K.adj.counit.app B.X) = 𝟙 _
        rw [Category.id_comp]
        exact K.adj.right_triangle_components B.X)) }

end NonUnitalLocalization

section Radford

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

abbrev quadDual (X : C) : C := (((Xᘁ)ᘁ)ᘁ)ᘁ

def dualTensorIso {Z A B : C} (e : Z ≅ A ⊗ B) : Zᘁ ≅ Bᘁ ⊗ Aᘁ :=
  rightDualIso HasRightDual.exact (exactPairingCongrLeft e)

def quadDualTensorIso (X Y : C) : quadDual (X ⊗ Y) ≅ quadDual X ⊗ quadDual Y :=
  dualTensorIso (dualTensorIso (dualTensorIso (dualTensorIso (Iso.refl (X ⊗ Y)))))

end Radford

end CategoryTheory

namespace Bordism

open Real

set_option linter.unusedSimpArgs false in
def rotationZ (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨!![cos θ, -sin θ, 0; sin θ, cos θ, 0; 0, 0, 1], by
    refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.transpose_apply,
          Fin.sum_univ_three, mul_neg, neg_mul, neg_neg, neg_zero, mul_zero, zero_mul, add_zero,
          zero_add, mul_one, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
          Matrix.one_apply_eq, Matrix.one_apply_ne] <;>
        nlinarith [sin_sq_add_cos_sq θ]
    · simp only [Matrix.det_fin_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val,
        mul_one, mul_zero, sub_zero, neg_mul, sub_neg_eq_add, add_zero, zero_mul]
      nlinarith [sin_sq_add_cos_sq θ]⟩

set_option linter.unusedSimpArgs false in
def rotationLoop : Path (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1 where
  toFun t := rotationZ (2 * π * t)
  continuous_toFun := by
    refine continuous_induced_rng.2 (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    fin_cases i <;> fin_cases j <;>
      simp only [rotationZ, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.cons_val_fin_one] <;>
      fun_prop
  source' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotationZ, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
        Nat.reduceAdd, OneMemClass.coe_one, Set.Icc.coe_one, Set.Icc.coe_zero, cos_two_pi,
        cos_zero, sin_two_pi, sin_zero, mul_one, mul_zero, ne_eq, neg_zero, not_false_eq_true,
        one_ne_zero, zero_ne_one]
  target' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotationZ, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
        Nat.reduceAdd, OneMemClass.coe_one, Set.Icc.coe_one, Set.Icc.coe_zero, cos_two_pi,
        cos_zero, sin_two_pi, sin_zero, mul_one, mul_zero, ne_eq, neg_zero, not_false_eq_true,
        one_ne_zero, zero_ne_one]

abbrev BeltBordism : Type := Path.Homotopy (rotationLoop.trans rotationLoop) (Path.refl 1)

end Bordism
