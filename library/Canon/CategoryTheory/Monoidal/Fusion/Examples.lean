import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.CategoryTheory.Bicategory.Linear.TwoVect
import Canon.CategoryTheory.Monoidal.Fusion.ModularExamples
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.CategoryTheory.GradedObject.Monoidal


universe u v

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace CategoryTheory

section Plumbing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C] [BraidedCategory C]

instance preservesColimitsOfSize_curriedTensor_obj (X : C) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor C).obj X) :=
  preservesColimits_of_natIso (F := tensorLeft X) (Iso.refl _)

instance preservesColimitsOfSize_curriedTensor_flip_obj (X : C) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor C).flip.obj X) :=
  preservesColimits_of_natIso (F := tensorLeft X) (BraidedCategory.tensorLeftIsoTensorRight X)

end Plumbing

namespace GradedObject

variable {C : Type u} [Category.{v} C] (β : Type)

instance instPreadditive [Preadditive C] : Preadditive (GradedObject β C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ b, X b ⟶ Y b))
  add_comp _ _ _ _ _ _ := by funext b; exact Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := by funext b; exact Preadditive.comp_add _ _ _ _ _ _

instance instLinear (R : Type*) [Semiring R] [Preadditive C] [Linear R C] :
    Linear R (GradedObject β C) where
  homModule X Y := inferInstanceAs (Module R (∀ b, X b ⟶ Y b))
  smul_comp _ _ _ _ _ _ := by funext b; exact Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := by funext b; exact Linear.comp_smul _ _ _ _ _ _

instance instHasFiniteProducts [HasFiniteProducts C] : HasFiniteProducts (GradedObject β C) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (piEquivalenceFunctorDiscrete β C).functor⟩

instance instHasFiniteBiproducts [Preadditive C] [HasFiniteProducts C] :
    HasFiniteBiproducts (GradedObject β C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

noncomputable instance instAbelian [Abelian C] : Abelian (GradedObject β C) :=
  abelianOfEquivalence (piEquivalenceFunctorDiscrete β C).functor

end GradedObject

/-- Families of finitely generated `k`-modules indexed by `G`, written additively: Mathlib's graded
objects, with the convolution tensor product below when `G` is a finite group. The category
`Vec_G` itself is `TensorCat.UntwistedVecG`. -/
abbrev GrFGModuleCat (k : Type u) [Field k] (G : Type) : Type (u + 1) :=
  GradedObject (Additive G) (FGModuleCat.{u} k)

namespace GrFGModuleCat

/-- The convolution tensor product of graded families. The type is Mathlib's, so this is an
instance only where a file declares it one. -/
noncomputable local instance instMonoidalCategory (k : Type u) [Field k] (G : Type)
    [Group G] [Finite G] : MonoidalCategory (GrFGModuleCat k G) := by
  classical exact GradedObject.monoidalCategory

end GrFGModuleCat

attribute [local instance] GrFGModuleCat.instMonoidalCategory

open GradedObject.Monoidal in
instance (k : Type u) [Field k] (G : Type) [Group G] [Finite G] :
    MonoidalPreadditive (GrFGModuleCat k G) where
  whiskerLeft_zero {X Y Z} :=
    GradedObject.hom_ext _ _ fun x => tensorObj_ext _ _ fun i j h => by
    change _ ≫ GradedObject.Monoidal.tensorHom _ _ x = _
    rw [ι_tensorHom]
    simp only [GradedObject.categoryOfGradedObjects_id, GradedObject.zero_apply, id_tensorHom,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
  zero_whiskerRight {X Y Z} :=
    GradedObject.hom_ext _ _ fun x => tensorObj_ext _ _ fun i j h => by
    change _ ≫ GradedObject.Monoidal.tensorHom _ _ x = _
    rw [ι_tensorHom]
    simp only [GradedObject.zero_apply, GradedObject.categoryOfGradedObjects_id, tensorHom_id,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  whiskerLeft_add {X Y Z} f g :=
    GradedObject.hom_ext _ _ fun x => tensorObj_ext _ _ fun i j h => by
    have e := ι_tensorHom (𝟙 X) (f + g) i j x h
    have e₁ := ι_tensorHom (𝟙 X) f i j x h
    have e₂ := ι_tensorHom (𝟙 X) g i j x h
    change _ ≫ GradedObject.Monoidal.tensorHom _ _ x = _ ≫
      (GradedObject.Monoidal.tensorHom (𝟙 X) f x + GradedObject.Monoidal.tensorHom (𝟙 X) g x)
    rw [Preadditive.comp_add, e, e₁, e₂, ← Preadditive.add_comp]
    change (_ ⊗ₘ (f j + g j)) ≫ _ = _
    simp only [GradedObject.categoryOfGradedObjects_id, id_tensorHom,
      MonoidalPreadditive.whiskerLeft_add, ObjectProperty.whiskerLeft_def, Preadditive.add_comp]
  add_whiskerRight {Z X Y} f g :=
    GradedObject.hom_ext _ _ fun x => tensorObj_ext _ _ fun i j h => by
    have e := ι_tensorHom (f + g) (𝟙 Z) i j x h
    have e₁ := ι_tensorHom f (𝟙 Z) i j x h
    have e₂ := ι_tensorHom g (𝟙 Z) i j x h
    change _ ≫ GradedObject.Monoidal.tensorHom _ _ x = _ ≫
      (GradedObject.Monoidal.tensorHom f (𝟙 Z) x + GradedObject.Monoidal.tensorHom g (𝟙 Z) x)
    rw [Preadditive.comp_add, e, e₁, e₂, ← Preadditive.add_comp]
    change ((f i + g i) ⊗ₘ _) ≫ _ = _
    simp only [GradedObject.categoryOfGradedObjects_id, tensorHom_id,
      MonoidalPreadditive.add_whiskerRight, ObjectProperty.whiskerRight_def, Preadditive.add_comp]

open GradedObject.Monoidal in
instance (k : Type u) [Field k] (G : Type) [Group G] [Finite G] :
    MonoidalLinear k (GrFGModuleCat k G) where
  whiskerLeft_smul X {Y Z} r f :=
    GradedObject.hom_ext _ _ fun x => tensorObj_ext _ _ fun i j h => by
    have e := ι_tensorHom (𝟙 X) (r • f) i j x h
    have e₁ := ι_tensorHom (𝟙 X) f i j x h
    change _ ≫ GradedObject.Monoidal.tensorHom _ _ x = _ ≫
      (r • GradedObject.Monoidal.tensorHom (𝟙 X) f x)
    rw [Linear.comp_smul, e, e₁, ← Linear.smul_comp]
    change (_ ⊗ₘ (r • f j)) ≫ _ = _
    simp only [GradedObject.categoryOfGradedObjects_id, id_tensorHom,
      MonoidalLinear.whiskerLeft_smul, ObjectProperty.whiskerLeft_def, Linear.smul_comp]
  smul_whiskerRight r {Y Z} f X :=
    GradedObject.hom_ext _ _ fun x => tensorObj_ext _ _ fun i j h => by
    have e := ι_tensorHom (r • f) (𝟙 X) i j x h
    have e₁ := ι_tensorHom f (𝟙 X) i j x h
    change _ ≫ GradedObject.Monoidal.tensorHom _ _ x = _ ≫
      (r • GradedObject.Monoidal.tensorHom f (𝟙 X) x)
    rw [Linear.comp_smul, e, e₁, ← Linear.smul_comp]
    change ((r • f i) ⊗ₘ _) ≫ _ = _
    simp only [GradedObject.categoryOfGradedObjects_id, tensorHom_id,
      MonoidalLinear.smul_whiskerRight, ObjectProperty.whiskerRight_def, Linear.smul_comp]

/-- The family that is `k` in degree `g` and zero elsewhere. -/
noncomputable def GrFGModuleCat.simple (k : Type u) [Field k] {G : Type} [DecidableEq G] (g : G) :
    GrFGModuleCat k G :=
  (GradedObject.single (Additive.ofMul g)).obj (𝟙_ _)

namespace GrFGModuleCat

variable {k : Type u} [Field k] {G : Type} [Group G] [Finite G]

open GradedObject.Monoidal Classical in
noncomputable def coevaluationOfApply (X Y : GrFGModuleCat k G)
    (P : ∀ a b : Additive G, a + b = 0 → ExactPairing (X a) (Y b)) :
    𝟙_ (GrFGModuleCat k G) ⟶ X ⊗ Y :=
  letI : Fintype {p : Additive G × Additive G // p.1 + p.2 = 0} := Fintype.ofFinite _
  fun d => if h : d = 0 then
    eqToHom (congrArg (𝟙_ (GrFGModuleCat k G)) h) ≫ tensorUnit₀.hom ≫
      ∑ p : {p : Additive G × Additive G // p.1 + p.2 = 0},
        (P p.1.1 p.1.2 p.2).coevaluation' ≫ ιTensorObj X Y p.1.1 p.1.2 d (p.2.trans h.symm)
  else 0

open GradedObject.Monoidal Classical in
noncomputable def evaluationOfApply (X Y : GrFGModuleCat k G)
    (P : ∀ a b : Additive G, a + b = 0 → ExactPairing (X a) (Y b)) :
    Y ⊗ X ⟶ 𝟙_ (GrFGModuleCat k G) :=
  fun d => tensorObjDesc fun b a h => if hba : b + a = 0 then
    (P a b (by rw [← neg_eq_of_add_eq_zero_left hba, add_neg_cancel])).evaluation' ≫
      tensorUnit₀.inv ≫ eqToHom (congrArg (𝟙_ (GrFGModuleCat k G)) (h.symm.trans hba).symm)
  else 0

open GradedObject.Monoidal Classical in
theorem coevaluationOfApply_evaluationOfApply (X Y : GrFGModuleCat k G)
    (P : ∀ a b : Additive G, a + b = 0 → ExactPairing (X a) (Y b)) :
    Y ◁ coevaluationOfApply X Y P ≫ (α_ Y X Y).inv ≫ evaluationOfApply X Y P ▷ Y =
      (ρ_ Y).hom ≫ (λ_ Y).inv := by
  rw [← Iso.inv_comp_eq]
  refine GradedObject.hom_ext _ _ fun c => ?_
  have hρ : (ρ_ Y).inv c = (ρ_ (Y c)).inv ≫ Y c ◁ tensorUnit₀.inv ≫
      ιTensorObj Y (𝟙_ (GrFGModuleCat k G)) c 0 c (add_zero c) := rfl
  have hl : (λ_ Y).inv c = (λ_ (Y c)).inv ≫ tensorUnit₀.inv ▷ Y c ≫
      ιTensorObj (𝟙_ (GrFGModuleCat k G)) Y 0 c c (zero_add c) := rfl
  have hw : (Y ◁ coevaluationOfApply X Y P) c =
      GradedObject.Monoidal.tensorHom (𝟙 Y) (coevaluationOfApply X Y P) c := rfl
  have hα : (α_ Y X Y).inv c = (GradedObject.Monoidal.associator Y X Y).inv c := rfl
  have e₃ (a b : Additive G) (hab : a + b = 0) :
      Y c ◁ ιTensorObj X Y a b 0 hab ≫ ιTensorObj Y (X ⊗ Y) c 0 c (add_zero c) =
        ιTensorObj₃ Y X Y c a b c (by rw [add_assoc, hab, add_zero]) :=
    (ιTensorObj₃_eq Y X Y c a b c _ 0 hab).symm
  have hε (d b : Additive G) (hd : d + b = c) :
      ιTensorObj (GradedObject.Monoidal.tensorObj Y X) Y d b c hd ≫
        (evaluationOfApply X Y P ▷ Y) c =
      (evaluationOfApply X Y P d ▷ Y b) ≫ ιTensorObj (𝟙_ (GrFGModuleCat k G)) Y d b c hd := by
    rw [show (evaluationOfApply X Y P ▷ Y) c = GradedObject.Monoidal.tensorHom
      (evaluationOfApply X Y P) (𝟙 Y) c from rfl, ι_tensorHom]
    simp only [GradedObject.categoryOfGradedObjects_id, tensorHom_id]
  have hev₀ (a : Additive G) (hca : c + a ≠ 0) :
      ιTensorObj Y X c a (c + a) rfl ≫ evaluationOfApply X Y P (c + a) = 0 :=
    (ι_tensorObjDesc _ _ _ _).trans (dif_neg hca)
  have hev₁ : ιTensorObj Y X c (-c) 0 (add_neg_cancel c) ≫ evaluationOfApply X Y P 0 =
      (P (-c) c (neg_add_cancel c)).evaluation' ≫ tensorUnit₀.inv :=
    (ι_tensorObjDesc _ _ _ _).trans (by rw [dif_pos (add_neg_cancel c), eqToHom_refl,
      Category.comp_id])
  change (ρ_ Y).inv c ≫ (Y ◁ coevaluationOfApply X Y P) c ≫ (α_ Y X Y).inv c ≫
    (evaluationOfApply X Y P ▷ Y) c = (λ_ Y).inv c
  rw [hρ, hl, hw, hα, Category.assoc, Category.assoc, ι_tensorHom_assoc]
  simp only [coevaluationOfApply, dif_pos, eqToHom_refl, Category.id_comp,
    GradedObject.categoryOfGradedObjects_id, id_tensorHom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc, whiskerLeft_sum,
    Preadditive.sum_comp, Preadditive.comp_sum]
  let : Fintype {p : Additive G × Additive G // p.1 + p.2 = 0} := Fintype.ofFinite _
  rw [Fintype.sum_eq_single ⟨(-c, c), neg_add_cancel c⟩]
  · dsimp only
    rw [MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% (e₃ (-c) c (neg_add_cancel c)),
      ιTensorObj₃_associator_inv_assoc,
      ιTensorObj₃'_eq_assoc Y X Y c (-c) c c _ 0 (add_neg_cancel c), hε,
      ← comp_whiskerRight_assoc, hev₁, comp_whiskerRight, Category.assoc,
      reassoc_of% (P (-c) c (neg_add_cancel c)).coevaluation_evaluation', Iso.inv_hom_id_assoc]
  · rintro ⟨⟨a, b⟩, hab⟩ hj
    dsimp only at hab ⊢
    have hca : c + a ≠ 0 := by
      intro hca
      obtain rfl := eq_neg_of_add_eq_zero_right hca
      obtain rfl := neg_add_eq_zero.mp hab
      exact hj rfl
    rw [MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% (e₃ a b hab),
      ιTensorObj₃_associator_inv_assoc, ιTensorObj₃'_eq_assoc Y X Y c a b c _ (c + a) rfl, hε,
      ← comp_whiskerRight_assoc, hev₀ a hca, MonoidalPreadditive.zero_whiskerRight, zero_comp]
    simp only [comp_zero]

open GradedObject.Monoidal Classical in
theorem evaluationOfApply_coevaluationOfApply (X Y : GrFGModuleCat k G)
    (P : ∀ a b : Additive G, a + b = 0 → ExactPairing (X a) (Y b)) :
    coevaluationOfApply X Y P ▷ X ≫ (α_ X Y X).hom ≫ X ◁ evaluationOfApply X Y P =
      (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [← Iso.inv_comp_eq]
  refine GradedObject.hom_ext _ _ fun c => ?_
  have hl : (λ_ X).inv c = (λ_ (X c)).inv ≫ tensorUnit₀.inv ▷ X c ≫
      ιTensorObj (𝟙_ (GrFGModuleCat k G)) X 0 c c (zero_add c) := rfl
  have hρ : (ρ_ X).inv c = (ρ_ (X c)).inv ≫ X c ◁ tensorUnit₀.inv ≫
      ιTensorObj X (𝟙_ (GrFGModuleCat k G)) c 0 c (add_zero c) := rfl
  have hw : (coevaluationOfApply X Y P ▷ X) c =
      GradedObject.Monoidal.tensorHom (coevaluationOfApply X Y P) (𝟙 X) c := rfl
  have hα : (α_ X Y X).hom c = (GradedObject.Monoidal.associator X Y X).hom c := rfl
  have e₃ (a b : Additive G) (hab : a + b = 0) :
      ιTensorObj X Y a b 0 hab ▷ X c ≫ ιTensorObj (X ⊗ Y) X 0 c c (zero_add c) =
        ιTensorObj₃' X Y X a b c c (by rw [hab, zero_add]) :=
    (ιTensorObj₃'_eq X Y X a b c c _ 0 hab).symm
  have hε (a d : Additive G) (hd : a + d = c) :
      ιTensorObj X (GradedObject.Monoidal.tensorObj Y X) a d c hd ≫
        (X ◁ evaluationOfApply X Y P) c =
      (X a ◁ evaluationOfApply X Y P d) ≫ ιTensorObj X (𝟙_ (GrFGModuleCat k G)) a d c hd := by
    rw [show (X ◁ evaluationOfApply X Y P) c = GradedObject.Monoidal.tensorHom
      (𝟙 X) (evaluationOfApply X Y P) c from rfl, ι_tensorHom]
    simp only [GradedObject.categoryOfGradedObjects_id, id_tensorHom]
  have hev₀ (b : Additive G) (hbc : b + c ≠ 0) :
      ιTensorObj Y X b c (b + c) rfl ≫ evaluationOfApply X Y P (b + c) = 0 :=
    (ι_tensorObjDesc _ _ _ _).trans (dif_neg hbc)
  have hev₁ : ιTensorObj Y X (-c) c 0 (neg_add_cancel c) ≫ evaluationOfApply X Y P 0 =
      (P c (-c) (add_neg_cancel c)).evaluation' ≫ tensorUnit₀.inv :=
    (ι_tensorObjDesc _ _ _ _).trans (by rw [dif_pos (neg_add_cancel c), eqToHom_refl,
      Category.comp_id])
  change (λ_ X).inv c ≫ (coevaluationOfApply X Y P ▷ X) c ≫ (α_ X Y X).hom c ≫
    (X ◁ evaluationOfApply X Y P) c = (ρ_ X).inv c
  rw [hl, hρ, hw, hα, Category.assoc, Category.assoc, ι_tensorHom_assoc]
  simp only [coevaluationOfApply, dif_pos, eqToHom_refl, Category.id_comp,
    GradedObject.categoryOfGradedObjects_id, tensorHom_id, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id_assoc, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  let : Fintype {p : Additive G × Additive G // p.1 + p.2 = 0} := Fintype.ofFinite _
  rw [Fintype.sum_eq_single ⟨(c, -c), add_neg_cancel c⟩]
  · dsimp only
    rw [comp_whiskerRight_assoc, reassoc_of% (e₃ c (-c) (add_neg_cancel c)),
      ιTensorObj₃'_associator_hom_assoc,
      ιTensorObj₃_eq_assoc X Y X c (-c) c c _ 0 (neg_add_cancel c), hε,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hev₁, MonoidalCategory.whiskerLeft_comp,
      Category.assoc,
      reassoc_of% (P c (-c) (add_neg_cancel c)).evaluation_coevaluation', Iso.inv_hom_id_assoc]
  · rintro ⟨⟨a, b⟩, hab⟩ hj
    dsimp only at hab ⊢
    have hbc : b + c ≠ 0 := by
      intro hbc
      obtain rfl := eq_neg_of_add_eq_zero_left hbc
      obtain rfl := add_neg_eq_zero.mp hab
      exact hj rfl
    rw [comp_whiskerRight_assoc, reassoc_of% (e₃ a b hab),
      ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_eq_assoc X Y X a b c c _ (b + c) rfl, hε,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hev₀ b hbc,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp]
    simp only [comp_zero]

noncomputable local instance instRigidCategory (k : Type u) [Field k] (G : Type)
    [Group G] [Finite G] : RigidCategory (GrFGModuleCat k G) where
  rightDual X :=
    { rightDual := fun b => (X (-b))ᘁ
      exact :=
        { coevaluation' := GrFGModuleCat.coevaluationOfApply X _ fun _ _ h =>
            exactPairingCongrLeft (eqToIso (congrArg X (neg_eq_of_add_eq_zero_left h).symm))
          evaluation' := GrFGModuleCat.evaluationOfApply X _ fun _ _ h =>
            exactPairingCongrLeft (eqToIso (congrArg X (neg_eq_of_add_eq_zero_left h).symm))
          coevaluation_evaluation' := GrFGModuleCat.coevaluationOfApply_evaluationOfApply X _ _
          evaluation_coevaluation' := GrFGModuleCat.evaluationOfApply_coevaluationOfApply X _ _ } }
  leftDual X :=
    { leftDual := fun b => (X (-b))ᘁ
      exact :=
        { coevaluation' := GrFGModuleCat.coevaluationOfApply _ X fun a _ h =>
            letI := BraidedCategory.exactPairing_swap (X (-a)) (X (-a))ᘁ
            exactPairingCongrRight (eqToIso (congrArg X (neg_eq_of_add_eq_zero_right h).symm))
          evaluation' := GrFGModuleCat.evaluationOfApply _ X fun a _ h =>
            letI := BraidedCategory.exactPairing_swap (X (-a)) (X (-a))ᘁ
            exactPairingCongrRight (eqToIso (congrArg X (neg_eq_of_add_eq_zero_right h).symm))
          coevaluation_evaluation' := GrFGModuleCat.coevaluationOfApply_evaluationOfApply _ X _
          evaluation_coevaluation' := GrFGModuleCat.evaluationOfApply_coevaluationOfApply _ X _ } }

end GrFGModuleCat

def _root_.AlgCat.Bimodules.isFiniteDimensional (k : Type u) [Field k] (A : Type u) [Ring A]
    [Algebra k A] : ObjectProperty (AlgCat.Bimodules k A) := fun M => Module.Finite k M.X

instance (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A] :
    (AlgCat.Bimodules.isFiniteDimensional k A).IsMonoidal where
  prop_unit := inferInstanceAs (Module.Finite k A)
  prop_tensor M N hM hN := by
    have : Module.Finite k M.X := hM
    have : Module.Finite k N.X := hN
    exact Module.Finite.of_surjective (M := M.X ⊗[k] N.X) _ ((ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi (coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft))))

abbrev _root_.AlgCat.FDBimodules (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    Type _ :=
  (AlgCat.Bimodules.isFiniteDimensional k A).FullSubcategory

noncomputable instance (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    MonoidalPreadditive (AlgCat.Bimodules k A) where
  whiskerLeft_zero {M N P} := Bimod.Hom.ext <| coequalizer.hom_ext <| by
    change coequalizer.π _ _ ≫ colimMap _ = coequalizer.π _ _ ≫ 0
    rw [ι_colimMap, parallelPairHom_app_one, show (0 : N ⟶ P).hom = 0 from rfl,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp]
    exact comp_zero.symm
  zero_whiskerRight {M N P} := Bimod.Hom.ext <| coequalizer.hom_ext <| by
    change coequalizer.π _ _ ≫ colimMap _ = coequalizer.π _ _ ≫ 0
    rw [ι_colimMap, parallelPairHom_app_one, show (0 : N ⟶ P).hom = 0 from rfl,
      MonoidalPreadditive.zero_whiskerRight, zero_comp]
    exact comp_zero.symm
  whiskerLeft_add {M N P} f g := Bimod.Hom.ext <| coequalizer.hom_ext <| by
    change coequalizer.π _ _ ≫ colimMap _ = coequalizer.π _ _ ≫ (colimMap _ + colimMap _)
    erw [Preadditive.comp_add]
    rw [ι_colimMap, ι_colimMap, ι_colimMap, parallelPairHom_app_one, parallelPairHom_app_one,
      parallelPairHom_app_one, show (f + g).hom = f.hom + g.hom from rfl,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  add_whiskerRight {M N P} f g := Bimod.Hom.ext <| coequalizer.hom_ext <| by
    change coequalizer.π _ _ ≫ colimMap _ = coequalizer.π _ _ ≫ (colimMap _ + colimMap _)
    erw [Preadditive.comp_add]
    rw [ι_colimMap, ι_colimMap, ι_colimMap, parallelPairHom_app_one, parallelPairHom_app_one,
      parallelPairHom_app_one, show (f + g).hom = f.hom + g.hom from rfl,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]

noncomputable instance (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    MonoidalLinear k (AlgCat.Bimodules k A) where
  whiskerLeft_smul M {N P} r f := Bimod.Hom.ext <| coequalizer.hom_ext <| by
    change coequalizer.π _ _ ≫ colimMap _ = coequalizer.π _ _ ≫ (r • colimMap _)
    erw [Linear.comp_smul]
    rw [ι_colimMap, ι_colimMap, parallelPairHom_app_one, parallelPairHom_app_one,
      show (r • f).hom = r • f.hom from rfl, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  smul_whiskerRight r {N P} f M := Bimod.Hom.ext <| coequalizer.hom_ext <| by
    change coequalizer.π _ _ ≫ colimMap _ = coequalizer.π _ _ ≫ (r • colimMap _)
    erw [Linear.comp_smul]
    rw [ι_colimMap, ι_colimMap, parallelPairHom_app_one, parallelPairHom_app_one,
      show (r • f).hom = r • f.hom from rfl, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

namespace Groupoid

variable (k : Type u) [Field k] (G : Type) [Groupoid.{0} G]

abbrev Arrows : Type := Σ x y : G, x ⟶ y

abbrev GradedVec : Type (u + 1) := GradedObject (Arrows G) (FGModuleCat.{u} k)

variable {k G} [Finite G] [∀ x y : G, Finite (x ⟶ y)]

noncomputable def convolution (V W : GradedVec k G) : GradedVec k G := fun f =>
  ∐ fun p : {p : Σ y : G, (f.1 ⟶ y) × (y ⟶ f.2.1) // p.2.1 ≫ p.2.2 = f.2.2} =>
    V ⟨_, _, p.1.2.2⟩ ⊗ W ⟨_, _, p.1.2.1⟩

noncomputable def convolutionFunctor : GradedVec k G ⥤ GradedVec k G ⥤ GradedVec k G :=
  Functor.curry.obj
    { obj := fun V => convolution V.1 V.2
      map := fun φ f => Limits.Sigma.map fun _ => φ.1 _ ⊗ₘ φ.2 _
      map_id := fun _ => GradedObject.hom_ext _ _ fun _ => Sigma.hom_ext _ _ fun _ => by
        simp only [prod_id_fst, GradedObject.categoryOfGradedObjects_id, prod_id_snd, tensorHom_id,
          id_whiskerRight, Sigma.map_id, Category.comp_id, convolution]
      map_comp := fun {_ _ _} φ ψ => GradedObject.hom_ext _ _ fun _ => Sigma.hom_ext _ _ fun _ => by
        have hc {X Y Z : GradedVec k G} (a : X ⟶ Y) (b : Y ⟶ Z) (f : Arrows G) :
            (a ≫ b) f = a f ≫ b f := rfl
        erw [Pi.comp_apply]
        simp only [Limits.Sigma.map, ι_colimMap, Discrete.natTrans_app,
          prod_comp, hc, ← tensorHom_comp_tensorHom, Category.assoc]
        erw [ι_colimMap_assoc, ι_colimMap]
        rfl }

open Classical in
noncomputable def convolutionUnit : GradedVec k G := fun f =>
  if f ∈ Set.range fun x : G => (⟨x, x, 𝟙 x⟩ : Arrows G) then 𝟙_ _ else ⊥_ _

end Groupoid

end CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

namespace AffineSl2

def fusionCoeff (l i j m : ℕ) : ℕ :=
  if Int.natAbs ((i : ℤ) - j) ≤ m ∧ m + Int.natAbs ((i + j : ℤ) - l) ≤ l ∧ (i + j + m) % 2 = 0
  then 1 else 0

structure VerlindeCategory (l : ℕ) where
  C : Type u
  [category : Category.{u} C] [abelian : Abelian C] [linear : Linear ℂ C]
  [monoidal : MonoidalCategory C] [monoidalPreadditive : MonoidalPreadditive C]
  [monoidalLinear : MonoidalLinear ℂ C] [braided : BraidedCategory C] [rigid : RigidCategory C]
  [ribbon : RibbonCategory C] [isFusion : IsFusionCategory ℂ C]
  [absolutelySimple_unit : IsAbsolutelySimple ℂ (𝟙_ C)]
  V : Fin (l + 1) → C
  simple (i : Fin (l + 1)) : Simple (V i)
  eq_of_iso (i j : Fin (l + 1)) : Nonempty (V i ≅ V j) → i = j
  exists_iso (X : C) : Simple X → ∃ i, Nonempty (X ≅ V i)
  unitIso : V 0 ≅ 𝟙_ C
  fusion (i j : Fin (l + 1)) :
    V i ⊗ V j ≅ ⨁ fun p : Σ m : Fin (l + 1), Fin (fusionCoeff l i j m) => V p.1
  qdim_eq (j : Fin (l + 1)) :
    RibbonCategory.qdim ℂ (V j) = balancedInt (QuantumSl2.qRootUnit (l + 2)) ((j : ℕ) + 1 : ℤ)
  twist_eq (j : Fin (l + 1)) : (BalancedCategory.twist (V j)).hom =
    QuantumSl2.qPow (l + 2) ((j : ℕ) * ((j : ℕ) + 2) / 2 : ℂ) • 𝟙 (V j)

attribute [instance] VerlindeCategory.category VerlindeCategory.abelian VerlindeCategory.linear
  VerlindeCategory.monoidal VerlindeCategory.monoidalPreadditive VerlindeCategory.monoidalLinear
  VerlindeCategory.braided VerlindeCategory.rigid VerlindeCategory.ribbon VerlindeCategory.isFusion
  VerlindeCategory.absolutelySimple_unit

end AffineSl2
