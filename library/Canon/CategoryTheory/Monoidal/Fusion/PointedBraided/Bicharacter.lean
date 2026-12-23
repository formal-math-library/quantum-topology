import Canon.CategoryTheory.Monoidal.Fusion.PointedBraided.MetricGroup
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Mathlib.CategoryTheory.GradedObject.Braiding


noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

namespace GrFGModuleCat

open GradedObject.Monoidal

section Weighted

variable {k : Type u} [Field k] {H : Type} [CommGroup H] [Finite H]

def weightedBraiding (w w' : Additive H → Additive H → k) (hw : ∀ i j, w i j * w' i j = 1)
    (X Y : GrFGModuleCat k H) :
    GradedObject.Monoidal.tensorObj X Y ≅ GradedObject.Monoidal.tensorObj Y X where
  hom n := tensorObjDesc fun i j h => w i j •
    ((β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n (by rw [add_comm]; exact h))
  inv n := tensorObjDesc fun j i h => w' i j •
    ((β_ (X i) (Y j)).inv ≫ ιTensorObj X Y i j n (by rw [add_comm]; exact h))
  hom_inv_id := by
    ext n : 1
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j h => ?_
    simp only [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_id,
      ι_tensorObjDesc_assoc, Linear.smul_comp, Category.assoc, ι_tensorObjDesc, Linear.comp_smul,
      Iso.hom_inv_id_assoc, smul_smul, hw, one_smul, Category.comp_id]
  inv_hom_id := by
    have hw' (i j : Additive H) : w' i j * w i j = 1 := by rw [mul_comm]; exact hw i j
    ext n : 1
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun j i h => ?_
    simp only [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_id,
      ι_tensorObjDesc_assoc, Linear.smul_comp, Category.assoc, ι_tensorObjDesc, Linear.comp_smul,
      Iso.inv_hom_id_assoc, smul_smul, hw', one_smul, Category.comp_id]

@[reassoc]
theorem ι_weightedBraiding_hom (w w' : Additive H → Additive H → k)
    (hw : ∀ i j, w i j * w' i j = 1) (X Y : GrFGModuleCat k H) (i j n : Additive H)
    (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ (weightedBraiding w w' hw X Y).hom n =
      w i j • ((β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n ((add_comm j i).trans h)) := by
  simp only [weightedBraiding, ι_tensorObjDesc]

theorem ι_weightedBraiding_hom_eq_smul (w w' : Additive H → Additive H → k)
    (hw : ∀ i j, w i j * w' i j = 1) (X Y : GrFGModuleCat k H) (i j n : Additive H)
    (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ (weightedBraiding w w' hw X Y).hom n =
      w i j • (ιTensorObj X Y i j n h ≫ (braiding X Y).hom n) := by
  simp only [weightedBraiding, braiding, ι_tensorObjDesc]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem graded_hexagon_forward (X Y Z : GrFGModuleCat k H) :
    (GradedObject.Monoidal.associator X Y Z).hom ≫
        (braiding X (GradedObject.Monoidal.tensorObj Y Z)).hom ≫
          (GradedObject.Monoidal.associator Y Z X).hom =
      GradedObject.Monoidal.whiskerRight (braiding X Y).hom Z ≫
        (GradedObject.Monoidal.associator Y X Z).hom ≫
          GradedObject.Monoidal.whiskerLeft Y (braiding X Z).hom :=
  GradedObject.Monoidal.hexagon_forward X Y Z

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem graded_hexagon_reverse (X Y Z : GrFGModuleCat k H) :
    (GradedObject.Monoidal.associator X Y Z).inv ≫
        (braiding (GradedObject.Monoidal.tensorObj X Y) Z).hom ≫
          (GradedObject.Monoidal.associator Z X Y).inv =
      GradedObject.Monoidal.whiskerLeft X (braiding Y Z).hom ≫
        (GradedObject.Monoidal.associator X Z Y).inv ≫
          GradedObject.Monoidal.whiskerRight (braiding X Z).hom Y :=
  GradedObject.Monoidal.hexagon_reverse X Y Z

set_option maxHeartbeats 1600000 in
@[reducible]
def weightedBraidedCategory (w w' : Additive H → Additive H → k) (hw : ∀ i j, w i j * w' i j = 1)
    (hw₁ : ∀ a b c, w a (b + c) = w a b * w a c) (hw₂ : ∀ a b c, w (a + b) c = w a c * w b c) :
    BraidedCategory (GrFGModuleCat k H) where
  braiding X Y := weightedBraiding w w' hw X Y
  braiding_naturality_right X _ _ f := by
    have key (X : GrFGModuleCat k H) {Y Z : GrFGModuleCat k H} (f : Y ⟶ Z) :
        GradedObject.Monoidal.whiskerLeft X f ≫ (weightedBraiding w w' hw X Z).hom =
          (weightedBraiding w w' hw X Y).hom ≫ GradedObject.Monoidal.whiskerRight f X := by
      ext n : 1
      refine tensorObj_ext _ _ fun i j h => ?_
      simp only [weightedBraiding, GradedObject.categoryOfGradedObjects_comp, ι_tensorHom_assoc,
        ι_tensorObjDesc, ι_tensorObjDesc_assoc, Linear.comp_smul, Linear.smul_comp,
        Category.assoc, ι_tensorHom, GradedObject.categoryOfGradedObjects_id, id_tensorHom,
        tensorHom_id, BraidedCategory.braiding_naturality_right_assoc]
    exact key X f
  braiding_naturality_left f Z := by
    have key {X Y : GrFGModuleCat k H} (f : X ⟶ Y) (Z : GrFGModuleCat k H) :
        GradedObject.Monoidal.whiskerRight f Z ≫ (weightedBraiding w w' hw Y Z).hom =
          (weightedBraiding w w' hw X Z).hom ≫ GradedObject.Monoidal.whiskerLeft Z f := by
      ext n : 1
      refine tensorObj_ext _ _ fun i j h => ?_
      simp only [weightedBraiding, GradedObject.categoryOfGradedObjects_comp, ι_tensorHom_assoc,
        ι_tensorObjDesc, ι_tensorObjDesc_assoc, Linear.comp_smul, Linear.smul_comp,
        Category.assoc, ι_tensorHom, GradedObject.categoryOfGradedObjects_id, id_tensorHom,
        tensorHom_id, BraidedCategory.braiding_naturality_left_assoc]
    exact key f Z
  hexagon_forward X Y Z := by
    have hι (X Y : GrFGModuleCat k H) (i j n : Additive H) (h : i + j = n) :
        ιTensorObj X Y i j n h ≫ (weightedBraiding w w' hw X Y).hom n =
          w i j • (ιTensorObj X Y i j n h ≫ (braiding X Y).hom n) := by
      simp only [weightedBraiding, braiding, ι_tensorObjDesc]
    have hι' (X Y : GrFGModuleCat k H) (i j n : Additive H) (h : i + j = n)
        {W : FGModuleCat.{u} k} (g : GradedObject.Monoidal.tensorObj Y X n ⟶ W) :
        ιTensorObj X Y i j n h ≫ (weightedBraiding w w' hw X Y).hom n ≫ g =
          (w i j • (ιTensorObj X Y i j n h ≫ (braiding X Y).hom n)) ≫ g := by
      rw [← hι, Category.assoc]
    have hβ (X Y : GrFGModuleCat k H) (i j n : Additive H) (h : i + j = n) :
        ιTensorObj X Y i j n h ≫ (braiding X Y).hom n =
          (β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n (by rw [add_comm]; exact h) := by
      simp only [braiding, ι_tensorObjDesc]
    have key (X Y Z : GrFGModuleCat k H) :
        (GradedObject.Monoidal.associator X Y Z).hom ≫
            (weightedBraiding w w' hw X (GradedObject.Monoidal.tensorObj Y Z)).hom ≫
              (GradedObject.Monoidal.associator Y Z X).hom =
          GradedObject.Monoidal.whiskerRight (weightedBraiding w w' hw X Y).hom Z ≫
            (GradedObject.Monoidal.associator Y X Z).hom ≫
              GradedObject.Monoidal.whiskerLeft Y (weightedBraiding w w' hw X Z).hom := by
      ext n : 1
      refine tensorObj₃'_ext _ _ fun i₁ i₂ i₃ h => ?_
      have hM := congr_arg (ιTensorObj₃' X Y Z i₁ i₂ i₃ n h ≫ ·)
        (congr_fun (graded_hexagon_forward X Y Z) n)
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
      rw [hw₁ i₁ i₂ i₃]
    exact key X Y Z
  hexagon_reverse X Y Z := by
    have hι (X Y : GrFGModuleCat k H) (i j n : Additive H) (h : i + j = n) :
        ιTensorObj X Y i j n h ≫ (weightedBraiding w w' hw X Y).hom n =
          w i j • (ιTensorObj X Y i j n h ≫ (braiding X Y).hom n) := by
      simp only [weightedBraiding, braiding, ι_tensorObjDesc]
    have hι' (X Y : GrFGModuleCat k H) (i j n : Additive H) (h : i + j = n)
        {W : FGModuleCat.{u} k} (g : GradedObject.Monoidal.tensorObj Y X n ⟶ W) :
        ιTensorObj X Y i j n h ≫ (weightedBraiding w w' hw X Y).hom n ≫ g =
          (w i j • (ιTensorObj X Y i j n h ≫ (braiding X Y).hom n)) ≫ g := by
      rw [← hι, Category.assoc]
    have hβ (X Y : GrFGModuleCat k H) (i j n : Additive H) (h : i + j = n) :
        ιTensorObj X Y i j n h ≫ (braiding X Y).hom n =
          (β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n (by rw [add_comm]; exact h) := by
      simp only [braiding, ι_tensorObjDesc]
    have key (X Y Z : GrFGModuleCat k H) :
        (GradedObject.Monoidal.associator X Y Z).inv ≫
            (weightedBraiding w w' hw (GradedObject.Monoidal.tensorObj X Y) Z).hom ≫
              (GradedObject.Monoidal.associator Z X Y).inv =
          GradedObject.Monoidal.whiskerLeft X (weightedBraiding w w' hw Y Z).hom ≫
            (GradedObject.Monoidal.associator X Z Y).inv ≫
              GradedObject.Monoidal.whiskerRight (weightedBraiding w w' hw X Z).hom Y := by
      ext n : 1
      refine tensorObj₃_ext _ _ fun i₁ i₂ i₃ h => ?_
      have hM := congr_arg (ιTensorObj₃ X Y Z i₁ i₂ i₃ n h ≫ ·)
        (congr_fun (graded_hexagon_reverse X Y Z) n)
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
      rw [hw₂ i₁ i₂ i₃, mul_comm (w i₁ i₃)]
    exact key X Y Z

def weightedTwist (q q' : Additive H → k) (hq : ∀ c, q c * q' c = 1) (X : GrFGModuleCat k H) :
    X ≅ X where
  hom c := q c • 𝟙 (X c)
  inv c := q' c • 𝟙 (X c)
  hom_inv_id := by
    have hq' (c : Additive H) : q' c * q c = 1 := by rw [mul_comm]; exact hq c
    ext c : 1
    simp only [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_id,
      Linear.comp_smul, Category.comp_id, smul_smul, hq', one_smul]
  inv_hom_id := by
    ext c : 1
    simp only [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_id,
      Linear.comp_smul, Category.comp_id, smul_smul, hq, one_smul]

omit [CommGroup H] [Finite H] in
theorem weightedTwist_hom_apply (q q' : Additive H → k) (hq : ∀ c, q c * q' c = 1)
    (X : GrFGModuleCat k H) (c : Additive H) :
    (weightedTwist q q' hq X).hom c = q c • 𝟙 (X c) := rfl

@[reducible]
def weightedBalanced (w w' : Additive H → Additive H → k) (hw : ∀ i j, w i j * w' i j = 1)
    (hw₁ : ∀ a b c, w a (b + c) = w a b * w a c) (hw₂ : ∀ a b c, w (a + b) c = w a c * w b c)
    (q q' : Additive H → k) (hq : ∀ c, q c * q' c = 1)
    (hqw : ∀ a b, q (a + b) = w a b * w b a * (q a * q b)) :
    @BalancedCategory (GrFGModuleCat k H) _ _ (weightedBraidedCategory w w' hw hw₁ hw₂) :=
  letI := weightedBraidedCategory w w' hw hw₁ hw₂
  { twist := weightedTwist q q' hq
    twist_naturality := fun {X Y} f => by
      ext c : 1
      simp only [GradedObject.categoryOfGradedObjects_comp, weightedTwist_hom_apply,
        Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
    twist_tensor := fun X Y => by
      have key (X Y : GrFGModuleCat k H) :
          (weightedTwist q q' hq (GradedObject.Monoidal.tensorObj X Y)).hom =
            (weightedBraiding w w' hw X Y).hom ≫ (weightedBraiding w w' hw Y X).hom ≫
              GradedObject.Monoidal.tensorHom (weightedTwist q q' hq X).hom
                (weightedTwist q q' hq Y).hom := by
        ext n : 1
        refine tensorObj_ext _ _ fun i j h => ?_
        subst h
        simp only [GradedObject.categoryOfGradedObjects_comp, weightedTwist_hom_apply,
          Linear.comp_smul, Category.comp_id, ι_weightedBraiding_hom_assoc,
          Linear.smul_comp, Category.assoc,
          SymmetricCategory.symmetry_assoc, ι_tensorHom, MonoidalCategory.tensorHom_def,
          MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          smul_smul]
        rw [hqw i j]
        congr 1
        ac_rfl
      exact key X Y }

theorem ι_weightedBraiding_monodromy (w w' : Additive H → Additive H → k)
    (hw : ∀ i j, w i j * w' i j = 1) (X Y : GrFGModuleCat k H) (i j n : Additive H)
    (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ (weightedBraiding w w' hw X Y).hom n ≫
        (weightedBraiding w w' hw Y X).hom n =
      (w i j * w j i) • ιTensorObj X Y i j n h := by
  simp only [ι_weightedBraiding_hom_assoc, ι_weightedBraiding_hom, Linear.smul_comp,
    Linear.comp_smul, Category.assoc, SymmetricCategory.symmetry_assoc, smul_smul]

omit [CommGroup H] [Finite H] in
theorem smul_hom_apply {X Y : GrFGModuleCat k H} (r : k) (f : X ⟶ Y) (c : Additive H) :
    (r • f) c = r • f c := rfl

theorem eq_of_isInitial_tensor_left {A B D : FGModuleCat.{u} k} (hA : IsInitial A)
    (f g : A ⊗ B ⟶ D) : f = g := by
  have h0 : 𝟙 A = 0 := hA.hom_ext _ _
  have h1 : 𝟙 (A ⊗ B) = 0 := by
    rw [← MonoidalCategory.id_whiskerRight, h0, MonoidalPreadditive.zero_whiskerRight]
  calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
    _ = 𝟙 _ ≫ g := by rw [h1, zero_comp, zero_comp]
    _ = g := Category.id_comp g

theorem eq_of_isInitial_tensor_right {A B D : FGModuleCat.{u} k} (hB : IsInitial B)
    (f g : A ⊗ B ⟶ D) : f = g := by
  have h0 : 𝟙 B = 0 := hB.hom_ext _ _
  have h1 : 𝟙 (A ⊗ B) = 0 := by
    rw [← MonoidalCategory.whiskerLeft_id, h0, MonoidalPreadditive.whiskerLeft_zero]
  calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
    _ = 𝟙 _ ≫ g := by rw [h1, zero_comp, zero_comp]
    _ = g := Category.id_comp g

section Simple

variable [DecidableEq H]

theorem weightedBraiding_monodromy_simple (w w' : Additive H → Additive H → k)
    (hw : ∀ i j, w i j * w' i j = 1) (g h : H) :
    (weightedBraiding w w' hw (simple k g) (simple k h)).hom ≫
        (weightedBraiding w w' hw (simple k h) (simple k g)).hom =
      (w (Additive.ofMul g) (Additive.ofMul h) * w (Additive.ofMul h) (Additive.ofMul g)) •
        𝟙 (GradedObject.Monoidal.tensorObj (simple k g) (simple k h)) := by
  refine GradedObject.hom_ext _ _ fun c => tensorObj_ext _ _ fun i j hij => ?_
  by_cases hi : i = Additive.ofMul g
  · by_cases hj : j = Additive.ofMul h
    · subst hi hj
      simp only [GradedObject.categoryOfGradedObjects_comp, smul_hom_apply,
        GradedObject.categoryOfGradedObjects_id, ι_weightedBraiding_monodromy, Linear.comp_smul,
        Category.comp_id]
      rfl
    · exact eq_of_isInitial_tensor_right (GradedObject.isInitialSingleObjApply _ _ j hj) _ _
  · exact eq_of_isInitial_tensor_left (GradedObject.isInitialSingleObjApply _ _ i hi) _ _

omit [CommGroup H] [Finite H] in
theorem weightedTwist_simple (q q' : Additive H → k) (hq : ∀ c, q c * q' c = 1) (g : H) :
    (weightedTwist q q' hq (simple k g)).hom = q (Additive.ofMul g) • 𝟙 (simple k g) := by
  refine GradedObject.hom_ext _ _ fun c => ?_
  by_cases hc : c = Additive.ofMul g
  · subst hc
    rfl
  · exact (GradedObject.isInitialSingleObjApply _ _ c hc).hom_ext _ _

end Simple

end Weighted

section Bicharacter

variable {k : Type u} [Field k] {G : Type} [AddCommGroup G] [Finite G]

def bicharWeight (β : AddChar G (AddChar G kˣ)) (a b : Additive (Multiplicative G)) : k :=
  ((β (Additive.toMul a).toAdd (Additive.toMul b).toAdd : kˣ) : k)

def bicharWeightInv (β : AddChar G (AddChar G kˣ)) (a b : Additive (Multiplicative G)) : k :=
  (((β (Additive.toMul a).toAdd (Additive.toMul b).toAdd)⁻¹ : kˣ) : k)

omit [Finite G] in
theorem bicharWeight_mul_inv (β : AddChar G (AddChar G kˣ)) (a b : Additive (Multiplicative G)) :
    bicharWeight β a b * bicharWeightInv β a b = 1 :=
  Units.mul_inv _

omit [Finite G] in
theorem bicharWeight_add_right (β : AddChar G (AddChar G kˣ))
    (a b c : Additive (Multiplicative G)) :
    bicharWeight β a (b + c) = bicharWeight β a b * bicharWeight β a c := by
  simp only [bicharWeight, toMul_add, toAdd_mul, AddChar.map_add_eq_mul, Units.val_mul]

omit [Finite G] in
theorem bicharWeight_add_left (β : AddChar G (AddChar G kˣ))
    (a b c : Additive (Multiplicative G)) :
    bicharWeight β (a + b) c = bicharWeight β a c * bicharWeight β b c := by
  simp only [bicharWeight, toMul_add, toAdd_mul, AddChar.map_add_eq_mul, AddChar.mul_apply,
    Units.val_mul]

@[reducible]
def bicharBraided (β : AddChar G (AddChar G kˣ)) :
    BraidedCategory (GrFGModuleCat k (Multiplicative G)) :=
  weightedBraidedCategory (bicharWeight β) (bicharWeightInv β) (bicharWeight_mul_inv β)
    (bicharWeight_add_right β) (bicharWeight_add_left β)

def bicharacterBraiding (β : AddChar G (AddChar G kˣ)) :
    GroupGradedVec.BicharacterBraiding k G β where
  braided := bicharBraided β
  ι_braiding V W a b c h :=
    ι_weightedBraiding_hom (bicharWeight β) (bicharWeightInv β) (bicharWeight_mul_inv β) V W a b c h

def bicharQuad (β : AddChar G (AddChar G kˣ)) (c : Additive (Multiplicative G)) : k :=
  bicharWeight β c c

def bicharQuadInv (β : AddChar G (AddChar G kˣ)) (c : Additive (Multiplicative G)) : k :=
  bicharWeightInv β c c

omit [Finite G] in
theorem bicharQuad_add (β : AddChar G (AddChar G kˣ)) (a b : Additive (Multiplicative G)) :
    bicharQuad β (a + b) =
      bicharWeight β a b * bicharWeight β b a * (bicharQuad β a * bicharQuad β b) := by
  simp only [bicharQuad, bicharWeight_add_left, bicharWeight_add_right]
  ac_rfl

@[reducible]
def bicharBalanced (β : AddChar G (AddChar G kˣ)) :
    @BalancedCategory (GrFGModuleCat k (Multiplicative G)) _ _ (bicharBraided β) :=
  weightedBalanced (bicharWeight β) (bicharWeightInv β) (bicharWeight_mul_inv β)
    (bicharWeight_add_right β) (bicharWeight_add_left β) (bicharQuad β) (bicharQuadInv β)
    (fun c => bicharWeight_mul_inv β c c) (bicharQuad_add β)

end Bicharacter

end GrFGModuleCat

end CategoryTheory
