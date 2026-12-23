import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Canon.CategoryTheory.Monoidal.TensorCategory.AddMonoidGradedVect
import Canon.Topology.Knot.Braid
import Canon.Topology.Knot.RibbonTangle.Functor
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.LinearAlgebra.Trace


noncomputable section

universe v u u₁ u₂ w w₁ w₂ w₃
open CategoryTheory MonoidalCategory Limits unitInterval
namespace CategoryTheory

structure BraidedEquivalence (C : Type u₁) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (D : Type u₂) [Category.{w} D] [MonoidalCategory D] [BraidedCategory D] where
  functor : C ⥤ D
  braided : functor.Braided
  isEquivalence : functor.IsEquivalence

attribute [instance] BraidedEquivalence.braided BraidedEquivalence.isEquivalence
variable (k : Type u) [Field k]
def SuperVect : Type (u + 1) := AddMonoidGradedVect k (ZMod 2)

instance : Category (SuperVect k) :=
  inferInstanceAs (Category (GradedObject (ZMod 2) (ModuleCat k)))

instance : MonoidalCategory (SuperVect k) :=
  (GradedObject.monoidalCategory : MonoidalCategory (GradedObject (ZMod 2) (ModuleCat k)))

open GradedObject.Monoidal in
def SuperVect.koszulBraiding (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k))
    [GradedObject.HasTensor X Y] [GradedObject.HasTensor Y X] :
    GradedObject.Monoidal.tensorObj X Y ≅ GradedObject.Monoidal.tensorObj Y X where
  hom n := tensorObjDesc fun i j h => (-1 : k) ^ (i.val * j.val) •
    ((β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n (by rw [add_comm]; exact h))
  inv n := tensorObjDesc fun j i h => (-1 : k) ^ (i.val * j.val) •
    ((β_ (X i) (Y j)).inv ≫ ιTensorObj X Y i j n (by rw [add_comm]; exact h))
  hom_inv_id := by
    have hs (i j : ZMod 2) : (-1 : k) ^ (i.val * j.val) * (-1 : k) ^ (i.val * j.val) = 1 := by
      rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
    ext n : 1
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j h => ?_
    simp only [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_id,
      ι_tensorObjDesc_assoc, Linear.smul_comp, Category.assoc, ι_tensorObjDesc, Linear.comp_smul,
      Iso.hom_inv_id_assoc, smul_smul, hs, one_smul, Category.comp_id]
  inv_hom_id := by
    have hs (i j : ZMod 2) : (-1 : k) ^ (i.val * j.val) * (-1 : k) ^ (i.val * j.val) = 1 := by
      rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
    ext n : 1
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun j i h => ?_
    simp only [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_id,
      ι_tensorObjDesc_assoc, Linear.smul_comp, Category.assoc, ι_tensorObjDesc, Linear.comp_smul,
      Iso.inv_hom_id_assoc, smul_smul, hs, one_smul, Category.comp_id]

open GradedObject.Monoidal SuperVect in
instance : BraidedCategory (SuperVect k) where
  braiding X Y := koszulBraiding k X Y
  braiding_naturality_right X _ _ f := by
    have key (X : GradedObject (ZMod 2) (ModuleCat.{u} k))
        {Y Z : GradedObject (ZMod 2) (ModuleCat.{u} k)} (f : Y ⟶ Z) :
        whiskerLeft X f ≫ (koszulBraiding k X Z).hom =
          (koszulBraiding k X Y).hom ≫ whiskerRight f X := by
      ext n : 1
      refine tensorObj_ext _ _ fun i j h => ?_
      simp only [koszulBraiding, GradedObject.categoryOfGradedObjects_comp, ι_tensorHom_assoc,
        ι_tensorObjDesc, ι_tensorObjDesc_assoc, Linear.comp_smul, Linear.smul_comp,
        Category.assoc, ι_tensorHom, GradedObject.categoryOfGradedObjects_id, id_tensorHom,
        tensorHom_id, BraidedCategory.braiding_naturality_right_assoc]
    exact key X f
  braiding_naturality_left f Z := by
    have key {X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)} (f : X ⟶ Y)
        (Z : GradedObject (ZMod 2) (ModuleCat.{u} k)) :
        whiskerRight f Z ≫ (koszulBraiding k Y Z).hom =
          (koszulBraiding k X Z).hom ≫ whiskerLeft Z f := by
      ext n : 1
      refine tensorObj_ext _ _ fun i j h => ?_
      simp only [koszulBraiding, GradedObject.categoryOfGradedObjects_comp, ι_tensorHom_assoc,
        ι_tensorObjDesc, ι_tensorObjDesc_assoc, Linear.comp_smul, Linear.smul_comp,
        Category.assoc, ι_tensorHom, GradedObject.categoryOfGradedObjects_id, id_tensorHom,
        tensorHom_id, BraidedCategory.braiding_naturality_left_assoc]
    exact key f Z
  hexagon_forward X Y Z := by
    have hs (a b c : ZMod 2) :
        (-1 : k) ^ (a.val * (b + c).val) =
          (-1 : k) ^ (a.val * b.val) * (-1 : k) ^ (a.val * c.val) := by
      simp only [← pow_add]
      rw [neg_one_pow_eq_pow_mod_two, eq_comm, neg_one_pow_eq_pow_mod_two]
      congr 1; revert a b c; decide
    have hι (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j n : ZMod 2) (h : i + j = n) :
        ιTensorObj X Y i j n h ≫ (koszulBraiding k X Y).hom n =
          (-1 : k) ^ (i.val * j.val) • (ιTensorObj X Y i j n h ≫ (braiding X Y).hom n) := by
      simp only [koszulBraiding, braiding, ι_tensorObjDesc]
    have hι' (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j n : ZMod 2) (h : i + j = n)
        {W : ModuleCat.{u} k} (g : tensorObj Y X n ⟶ W) :
        ιTensorObj X Y i j n h ≫ (koszulBraiding k X Y).hom n ≫ g =
          ((-1 : k) ^ (i.val * j.val) •
            (ιTensorObj X Y i j n h ≫ (braiding X Y).hom n)) ≫ g := by
      rw [← hι, Category.assoc]
    have hβ (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j n : ZMod 2) (h : i + j = n) :
        ιTensorObj X Y i j n h ≫ (braiding X Y).hom n =
          (β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n (by rw [add_comm]; exact h) := by
      simp only [braiding, ι_tensorObjDesc]
    have key (X Y Z : GradedObject (ZMod 2) (ModuleCat.{u} k)) :
        (associator X Y Z).hom ≫ (koszulBraiding k X (tensorObj Y Z)).hom ≫
            (associator Y Z X).hom =
          whiskerRight (koszulBraiding k X Y).hom Z ≫ (associator Y X Z).hom ≫
            whiskerLeft Y (koszulBraiding k X Z).hom := by
      ext n : 1
      refine tensorObj₃'_ext _ _ fun i₁ i₂ i₃ h => ?_
      have hM := congr_arg (ιTensorObj₃' X Y Z i₁ i₂ i₃ n h ≫ ·)
        (congr_fun (GradedObject.Monoidal.hexagon_forward X Y Z) n)
      simp only [GradedObject.categoryOfGradedObjects_comp,
        ιTensorObj₃'_associator_hom_assoc] at hM ⊢
      simp only [ιTensorObj₃, ιTensorObj₃', Category.assoc, hι', Linear.smul_comp,
        Linear.comp_smul, ι_tensorHom_assoc, GradedObject.categoryOfGradedObjects_id,
        tensorHom_id] at hM ⊢
      rw [hM]
      simp only [← comp_whiskerRight_assoc]
      simp only [hι, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
      simp only [hβ, comp_whiskerRight, Category.assoc]
      simp only [← ιTensorObj₃'_eq_assoc Y X Z i₂ i₁ i₃ n (by rw [add_comm i₂ i₁, h]) (i₁ + i₂)
        (add_comm i₂ i₁)]
      simp only [ιTensorObj₃'_associator_hom_assoc]
      simp only [ιTensorObj₃, Category.assoc, GradedObject.Monoidal.whiskerLeft]
      simp only [ι_tensorHom, GradedObject.categoryOfGradedObjects_id, id_tensorHom]
      simp only [← whiskerLeft_comp_assoc]
      simp only [hι, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
        smul_smul]
      rw [hs i₁ i₂ i₃]
    exact key X Y Z
  hexagon_reverse X Y Z := by
    have hs (a b c : ZMod 2) :
        (-1 : k) ^ ((a + b).val * c.val) =
          (-1 : k) ^ (a.val * c.val) * (-1 : k) ^ (b.val * c.val) := by
      simp only [← pow_add]
      rw [neg_one_pow_eq_pow_mod_two, eq_comm, neg_one_pow_eq_pow_mod_two]
      congr 1; revert a b c; decide
    have hι (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j n : ZMod 2) (h : i + j = n) :
        ιTensorObj X Y i j n h ≫ (koszulBraiding k X Y).hom n =
          (-1 : k) ^ (i.val * j.val) • (ιTensorObj X Y i j n h ≫ (braiding X Y).hom n) := by
      simp only [koszulBraiding, braiding, ι_tensorObjDesc]
    have hι' (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j n : ZMod 2) (h : i + j = n)
        {W : ModuleCat.{u} k} (g : tensorObj Y X n ⟶ W) :
        ιTensorObj X Y i j n h ≫ (koszulBraiding k X Y).hom n ≫ g =
          ((-1 : k) ^ (i.val * j.val) •
            (ιTensorObj X Y i j n h ≫ (braiding X Y).hom n)) ≫ g := by
      rw [← hι, Category.assoc]
    have hβ (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j n : ZMod 2) (h : i + j = n) :
        ιTensorObj X Y i j n h ≫ (braiding X Y).hom n =
          (β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n (by rw [add_comm]; exact h) := by
      simp only [braiding, ι_tensorObjDesc]
    have key (X Y Z : GradedObject (ZMod 2) (ModuleCat.{u} k)) :
        (associator X Y Z).inv ≫ (koszulBraiding k (tensorObj X Y) Z).hom ≫
            (associator Z X Y).inv =
          whiskerLeft X (koszulBraiding k Y Z).hom ≫ (associator X Z Y).inv ≫
            whiskerRight (koszulBraiding k X Z).hom Y := by
      ext n : 1
      refine tensorObj₃_ext _ _ fun i₁ i₂ i₃ h => ?_
      have hM := congr_arg (ιTensorObj₃ X Y Z i₁ i₂ i₃ n h ≫ ·)
        (congr_fun (GradedObject.Monoidal.hexagon_reverse X Y Z) n)
      simp only [GradedObject.categoryOfGradedObjects_comp,
        ιTensorObj₃_associator_inv_assoc] at hM ⊢
      simp only [ιTensorObj₃, ιTensorObj₃', Category.assoc, hι', Linear.smul_comp,
        Linear.comp_smul] at hM ⊢
      rw [hM]
      simp only [GradedObject.Monoidal.whiskerLeft, GradedObject.Monoidal.whiskerRight]
      simp only [ι_tensorHom_assoc, GradedObject.categoryOfGradedObjects_id, id_tensorHom]
      simp only [← whiskerLeft_comp_assoc]
      simp only [hι, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
      simp only [hβ, whiskerLeft_comp, Category.assoc]
      simp only [← ιTensorObj₃_eq_assoc X Z Y i₁ i₃ i₂ n
        (by rw [add_assoc, add_comm i₃, ← add_assoc, h]) (i₂ + i₃) (add_comm i₃ i₂)]
      simp only [ιTensorObj₃_associator_inv_assoc]
      simp only [ιTensorObj₃', Category.assoc, ι_tensorHom, GradedObject.categoryOfGradedObjects_id,
        tensorHom_id]
      simp only [← comp_whiskerRight_assoc]
      simp only [hι, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        smul_smul]
      rw [hs i₁ i₂ i₃, mul_comm ((-1 : k) ^ (i₁.val * i₃.val))]
    exact key X Y Z

open GradedObject.Monoidal SuperVect in
instance : SymmetricCategory (SuperVect k) where
  symmetry X Y := by
    have hs (i j : ZMod 2) : (-1 : k) ^ (j.val * i.val) * (-1 : k) ^ (i.val * j.val) = 1 := by
      rw [mul_comm j.val, ← mul_pow, neg_mul_neg, mul_one, one_pow]
    have hι (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j n : ZMod 2) (h : i + j = n) :
        ιTensorObj X Y i j n h ≫ (koszulBraiding k X Y).hom n =
          (-1 : k) ^ (i.val * j.val) • (ιTensorObj X Y i j n h ≫ (braiding X Y).hom n) := by
      simp only [koszulBraiding, braiding, ι_tensorObjDesc]
    have hι' (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j n : ZMod 2) (h : i + j = n)
        {W : ModuleCat.{u} k} (g : tensorObj Y X n ⟶ W) :
        ιTensorObj X Y i j n h ≫ (koszulBraiding k X Y).hom n ≫ g =
          ((-1 : k) ^ (i.val * j.val) •
            (ιTensorObj X Y i j n h ≫ (braiding X Y).hom n)) ≫ g := by
      rw [← hι, Category.assoc]
    have hβ (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) (i j n : ZMod 2) (h : i + j = n) :
        ιTensorObj X Y i j n h ≫ (braiding X Y).hom n =
          (β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n (by rw [add_comm]; exact h) := by
      simp only [braiding, ι_tensorObjDesc]
    have key (X Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) :
        (koszulBraiding k X Y).hom ≫ (koszulBraiding k Y X).hom = 𝟙 _ := by
      ext n : 1
      refine tensorObj_ext _ _ fun i j h => ?_
      simp only [GradedObject.categoryOfGradedObjects_comp,
        GradedObject.categoryOfGradedObjects_id, hι', Linear.smul_comp, Category.assoc, hι,
        Linear.comp_smul, hβ, SymmetricCategory.symmetry_assoc, smul_smul, Category.comp_id]
      rw [hs, one_smul]
    exact key X Y

def PivotalCategory.IsNegligible {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] [Preadditive C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ g : Y ⟶ X, PivotalCategory.rightTrace (f ≫ g) = 0

end CategoryTheory

def LinearMap.quantumTrace (k : Type u) [Field k] {A : Type u₁} {V : Type u₂} [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] (K : A)
    (f : V →ₗ[A] V) : k :=
  LinearMap.trace k V (f.restrictScalars k ∘ₗ DistribSMul.toLinearMap k V K)

namespace GeometricBraid

def overCrossingPerm (m n : ℕ) : Equiv.Perm (Fin (m + n)) :=
  finAddFlip.trans (finCongr (Nat.add_comm n m))

def overCrossingStrand (m n : ℕ) (j : Fin (m + n)) :
    Path (basePoint j) (basePoint (overCrossingPerm m n j)) where
  toFun t := (((j : ℕ) : ℝ) + t * (((overCrossingPerm m n j : ℕ) : ℝ) - ((j : ℕ) : ℝ)),
    (if (j : ℕ) < m then -1 else 1) * ((t : ℝ) * (1 - t)))
  continuous_toFun := by fun_prop
  source' := by
    simp only [Set.Icc.coe_zero, zero_mul, add_zero, sub_zero, mul_one, mul_zero, basePoint]
  target' := by
    simp only [Set.Icc.coe_one, one_mul, add_sub_cancel, sub_self, mul_zero, basePoint]



@[simp] lemma overCrossingStrand_apply (m n : ℕ) (j : Fin (m + n)) (t : I) :
    overCrossingStrand m n j t =
      (((j : ℕ) : ℝ) + t * (((overCrossingPerm m n j : ℕ) : ℝ) - ((j : ℕ) : ℝ)),
        (if (j : ℕ) < m then -1 else 1) * ((t : ℝ) * (1 - t))) := rfl


def overCrossing (m n : ℕ) : GeometricBraid (m + n) where
  perm := overCrossingPerm m n
  strand := overCrossingStrand m n
  injective t j k h := by
    have hv : ∀ j : Fin (m + n), ((overCrossingPerm m n j : ℕ) : ℝ) =
        if (j : ℕ) < m then ((j : ℕ) : ℝ) + n else ((j : ℕ) : ℝ) - m := by
      rintro ⟨j, hj⟩
      have e : ((overCrossingPerm m n ⟨j, hj⟩ : Fin (m + n)) : ℕ) =
          ((finAddFlip (⟨j, hj⟩ : Fin (m + n)) : Fin (n + m)) : ℕ) := rfl
      split_ifs with hjm
      · rw [e, finAddFlip_apply_mk_left (show j < m from hjm)]; push_cast; ring
      · have hmj : m ≤ j := not_lt.1 hjm
        rw [e, finAddFlip_apply_mk_right hmj hj, Fin.val_mk, Nat.cast_sub hmj]
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [overCrossingStrand_apply] at h1 h2
    rw [hv, hv] at h1
    have hjr : ((j : ℕ) : ℝ) < m + n := by exact_mod_cast j.isLt
    have hkr : ((k : ℕ) : ℝ) < m + n := by exact_mod_cast k.isLt
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    refine Fin.ext (Nat.cast_injective (R := ℝ) ?_)
    split_ifs at h1 h2 with hjm hkm hkm
    · linear_combination h1
    · have ha : (t : ℝ) * (1 - t) = 0 := by linear_combination (-1 / 2 : ℝ) * h2
      rcases mul_eq_zero.1 ha with h0 | h0
      · rw [h0] at h1; linarith
      · rw [show (t : ℝ) = 1 by linarith] at h1; linarith
    · have ha : (t : ℝ) * (1 - t) = 0 := by linear_combination (1 / 2 : ℝ) * h2
      rcases mul_eq_zero.1 ha with h0 | h0
      · rw [h0] at h1; linarith
      · rw [show (t : ℝ) = 1 by linarith] at h1; linarith
    · linear_combination h1

end GeometricBraid
