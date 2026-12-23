import Canon.CategoryTheory.Monoidal.Module.Finite
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.CategoryTheory.Preadditive.Projective.Basic


universe w v₁ u₁ v₂ u₂ v₃ u₃ v u

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear
  _root_.CategoryTheory.MonObj MonoidalOpposite

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

instance actionRightLeftLinear (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M]
    (m : M) : (actionRight C m).LeftLinear C where
  μₗ c c' := (αₗ c c' m).inv
  δₗ c c' := (αₗ c c' m).hom
  μₗ_naturality_left {c c'} f d := by
    show f ⊵ₗ (d ⊙ₗ m) ≫ (αₗ c' d m).inv = (αₗ c d m).inv ≫ (f ▷ d) ⊵ₗ m
    rw [whiskerRight_actionHomLeft]; simp only [actionHomLeft_action, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  μₗ_naturality_right c {d d'} f := by
    show c ⊴ₗ (f ⊵ₗ m) ≫ (αₗ c d' m).inv = (αₗ c d m).inv ≫ (c ◁ f) ⊵ₗ m
    rw [whiskerLeft_actionHomLeft]; simp only [Iso.inv_hom_id_assoc]
  μₗ_associativity c c' d := by
    show (αₗ (c ⊗ c') d m).inv ≫ (α_ c c' d).hom ⊵ₗ m =
      (αₗ c c' (d ⊙ₗ m)).hom ≫ c ⊴ₗ (αₗ c' d m).inv ≫ (αₗ c (c' ⊗ d) m).inv
    rw [Iso.inv_comp_eq, ← associator_actionHom_assoc]; simp only [actionHomRight_hom_inv_assoc,
        Iso.hom_inv_id, Category.comp_id]
  μₗ_unitality d := by
    show (λₗ (d ⊙ₗ m)).hom = (αₗ (𝟙_ C) d m).inv ≫ (λ_ d).hom ⊵ₗ m
    simp only [leftUnitor_actionHom, Iso.inv_hom_id_assoc]
  δₗ_naturality_left {c c'} f d := by
    show (f ▷ d) ⊵ₗ m ≫ (αₗ c' d m).hom = (αₗ c d m).hom ≫ f ⊵ₗ (d ⊙ₗ m)
    rw [whiskerRight_actionHomLeft]; simp only [actionHomLeft_action, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  δₗ_naturality_right c {d d'} f := by
    show (c ◁ f) ⊵ₗ m ≫ (αₗ c d' m).hom = (αₗ c d m).hom ≫ c ⊴ₗ (f ⊵ₗ m)
    rw [whiskerLeft_actionHomLeft]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  δₗ_associativity c c' d := by
    show (αₗ (c ⊗ c') d m).hom ≫ (αₗ c c' (d ⊙ₗ m)).hom =
      (α_ c c' d).hom ⊵ₗ m ≫ (αₗ c (c' ⊗ d) m).hom ≫ c ⊴ₗ (αₗ c' d m).hom
    rw [associator_actionHom]
  δₗ_unitality_inv d := by
    show (λₗ (d ⊙ₗ m)).inv = (λ_ d).inv ⊵ₗ m ≫ (αₗ (𝟙_ C) d m).hom
    refine Iso.inv_ext ?_
    rw [show (λₗ (d ⊙ₗ m)).hom = (αₗ (𝟙_ C) d m).inv ≫ (λ_ d).hom ⊵ₗ m by simp only [
        leftUnitor_actionHom, Iso.inv_hom_id_assoc]]
    simp only [Category.assoc, hom_inv_actionHomLeft_assoc, Iso.inv_hom_id]
  μₗ_comp_δₗ _ _ := Iso.inv_hom_id _
  δₗ_comp_μₗ _ _ := Iso.hom_inv_id _

section RightMod

open scoped RightMod

variable (A : C) [MonObj A]

instance RightMod.modObjSelf : ModObj (mop A) A where
  smul := (μ[A] : A ⊗ A ⟶ A)
  one_smul := MonObj.mul_one A
  mul_smul := MonObj.mul_assoc_flip A

abbrev RightMod.free : C ⥤ RightMod C A := actionRight C (⟨A⟩ : RightMod C A)

instance RightMod.forgetLeftLinear : (Mod.forget (D := C) (mop A)).LeftLinear C where
  μₗ c M := 𝟙 (c ⊗ M.X)
  δₗ c M := 𝟙 (c ⊗ M.X)
  μₗ_naturality_left {c c'} f M := by change f ▷ M.X ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ M.X; simp only [
      Category.comp_id, Category.id_comp]
  μₗ_naturality_right c {M N} f := by change c ◁ f.hom ≫ 𝟙 _ = 𝟙 _ ≫ c ◁ f.hom; simp only [
      Category.comp_id, Category.id_comp]
  μₗ_associativity c c' M := by
    change 𝟙 _ ≫ (α_ c c' M.X).hom = (α_ c c' M.X).hom ≫ c ◁ 𝟙 _ ≫ 𝟙 _; simp only [Category.id_comp,
        whiskerLeft_id, Category.comp_id]
  μₗ_unitality M := by change (λ_ M.X).hom = 𝟙 _ ≫ (λ_ M.X).hom; simp only [Category.id_comp]
  δₗ_naturality_left {c c'} f M := by change f ▷ M.X ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ M.X; simp only [
      Category.comp_id, Category.id_comp]
  δₗ_naturality_right c {M N} f := by change c ◁ f.hom ≫ 𝟙 _ = 𝟙 _ ≫ c ◁ f.hom; simp only [
      Category.comp_id, Category.id_comp]
  δₗ_associativity c c' M := by
    change 𝟙 _ ≫ (α_ c c' M.X).hom = (α_ c c' M.X).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 _; simp only [Category.id_comp,
        whiskerLeft_id, Category.comp_id]
  δₗ_unitality_inv M := by change (λ_ M.X).inv = (λ_ M.X).inv ≫ 𝟙 _; simp only [Category.comp_id]
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

end RightMod

section ModuleFunctor

variable (C) (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M]
  (N : Type u₃) [Category.{v₃} N] [MonoidalLeftAction C N]

structure ModuleFunctor where
  toFunctor : M ⥤ N
  [leftLinear : toFunctor.LeftLinear C]

attribute [instance] ModuleFunctor.leftLinear

variable {C M N}

@[ext]
structure ModuleFunctor.Hom (F G : ModuleFunctor C M N) where
  natTrans : F.toFunctor ⟶ G.toFunctor
  comm (c : C) (m : M) :
    natTrans.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m = δₗ F.toFunctor c m ≫ c ⊴ₗ natTrans.app m

instance ModuleFunctor.category : Category (ModuleFunctor C M N) where
  Hom := ModuleFunctor.Hom
  id F := ⟨𝟙 _, fun c m => by simp only [NatTrans.id_app, Category.id_comp, actionHomRight_id,
      Category.comp_id]⟩
  comp α β := ⟨α.natTrans ≫ β.natTrans, fun c m => by
    simp only [NatTrans.comp_app, Category.assoc, β.comm, reassoc_of% (α.comm c m),
        actionHomRight_comp]⟩



@[simp]
lemma ModuleFunctor.comp_natTrans {F G H : ModuleFunctor C M N} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).natTrans = α.natTrans ≫ β.natTrans := rfl

@[simp]
lemma ModuleFunctor.id_natTrans (F : ModuleFunctor C M N) :
    (𝟙 F : F ⟶ F).natTrans = 𝟙 _ := rfl

@[ext]
lemma ModuleFunctor.hom_ext {F G : ModuleFunctor C M N} {α β : F ⟶ G}
    (h : α.natTrans = β.natTrans) : α = β := ModuleFunctor.Hom.ext h



@[simps]
def ModuleFunctor.isoMk {F G : ModuleFunctor C M N} (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (c : C) (m : M),
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m = δₗ F.toFunctor c m ≫ c ⊴ₗ e.hom.app m) :
    F ≅ G where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun c m => by
    rw [← cancel_epi (e.hom.app (c ⊙ₗ m)), Iso.hom_inv_id_app_assoc, reassoc_of% (h c m),
      ← actionHomRight_comp, Iso.hom_inv_id_app, actionHomRight_id, Category.comp_id]⟩
  hom_inv_id := ModuleFunctor.hom_ext e.hom_inv_id
  inv_hom_id := ModuleFunctor.hom_ext e.inv_hom_id

variable (C M N) in
structure ModuleEquivalence extends ModuleFunctor C M N where
  isEquivalence : toFunctor.IsEquivalence

end ModuleFunctor

section ModTwoCategory

open Limits

variable (k : Type w) [Field k] (C) [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- An exact module category over a `k`-linear monoidal category `C`: a `k`-linear abelian
category with finite-dimensional morphism spaces and objects of finite length, with an action of
`C` linear in both variables and exact in the first, such that `P ⊙ₗ m` is projective for every
projective `P` of `C`.

This is wider than the usual notion, where `C` is a finite multitensor category with enough
projectives: `C` is any `k`-linear monoidal category here.  If `C` has few projectives the last
condition says little (nothing at all when zero is the only one), and then it is not exactness in
the usual sense; those hypotheses on `C` are to be assumed where that sense is meant. -/
structure ExactModuleCat where
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [action : MonoidalLeftAction C carrier]
  finiteDimensional_hom (X Y : carrier) : FiniteDimensional k (X ⟶ Y)
  isFiniteLength (X : carrier) : IsFiniteLengthObject X
  isLinearLeftAction : IsLinearLeftAction k C carrier
  preservesFiniteLimits_actionRight (m : carrier) : PreservesFiniteLimits (actionRight C m)
  preservesFiniteColimits_actionRight (m : carrier) : PreservesFiniteColimits (actionRight C m)
  projective_actionObj (P : C) [Projective P] (m : carrier) : Projective (P ⊙ₗ m)

attribute [instance] ExactModuleCat.category ExactModuleCat.abelian ExactModuleCat.linear
  ExactModuleCat.action

variable {k C} in
structure ExactModuleCat.Hom (X Y : ExactModuleCat C k) extends
    ModuleFunctor C X.carrier Y.carrier where
  [additive : toFunctor.Additive]

attribute [instance] ExactModuleCat.Hom.additive

variable {k C} in
instance ExactModuleCat.Hom.category (X Y : ExactModuleCat C k) :
    Category (ExactModuleCat.Hom X Y) where
  Hom F G := F.toModuleFunctor ⟶ G.toModuleFunctor
  id F := 𝟙 F.toModuleFunctor
  comp α β := α ≫ β
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc



variable {k C} in
@[simp]
lemma ExactModuleCat.Hom.id_natTrans {X Y : ExactModuleCat C k} (F : ExactModuleCat.Hom X Y) :
    (𝟙 F : F ⟶ F).natTrans = 𝟙 _ := rfl

variable {k C} in
@[simp]
lemma ExactModuleCat.Hom.comp_natTrans {X Y : ExactModuleCat C k}
    {F G H : ExactModuleCat.Hom X Y} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).natTrans = α.natTrans ≫ β.natTrans := rfl



variable {k C} in
@[simps]
def ExactModuleCat.Hom.isoMk {X Y : ExactModuleCat C k} {F G : ExactModuleCat.Hom X Y}
    (e : F.toModuleFunctor ≅ G.toModuleFunctor) : F ≅ G where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

set_option hygiene false in
local macro "module_bicategory_coherence" : tactic =>
  `(tactic| (intros; apply ModuleFunctor.hom_ext; ext; dsimp; try simp only [
      ExactModuleCat.Hom.id_natTrans, ExactModuleCat.Hom.comp_natTrans,
      ExactModuleCat.Hom.isoMk_hom, ExactModuleCat.Hom.isoMk_inv, ModuleFunctor.isoMk_hom_natTrans,
      ModuleFunctor.isoMk_inv_natTrans, ModuleFunctor.id_natTrans, ModuleFunctor.comp_natTrans,
      NatTrans.id_app, NatTrans.comp_app, Functor.whiskerLeft_twice, Functor.whiskerRight_twice,
      Functor.rightUnitor_hom_app, Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app,
      Functor.leftUnitor_inv_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj, Functor.id_obj,
      Functor.map_id, Functor.map_comp, whiskerLeft_id,
      whiskerRight_id, Iso.hom_inv_id, NatTrans.naturality, Category.id_comp, Category.comp_id]))

instance ExactModuleCat.bicategory : Bicategory (ExactModuleCat C k) where
  Hom X Y := ExactModuleCat.Hom X Y
  id X := ⟨⟨𝟭 X.carrier⟩⟩
  comp F G := ⟨⟨F.toFunctor ⋙ G.toFunctor⟩⟩
  homCategory X Y := ExactModuleCat.Hom.category X Y
  whiskerLeft F G H t := ⟨Functor.whiskerLeft F.toFunctor t.natTrans, fun c m => by
    change t.natTrans.app _ ≫ H.toFunctor.map (δₗ F.toFunctor c m) ≫ δₗ H.toFunctor c _ =
      (G.toFunctor.map (δₗ F.toFunctor c m) ≫ δₗ G.toFunctor c _) ≫ c ⊴ₗ t.natTrans.app _
    rw [Category.assoc, ← t.comm, NatTrans.naturality_assoc]⟩
  whiskerRight := fun {X Y Z F G} t H =>
    ⟨Functor.whiskerRight t.natTrans H.toFunctor, fun c m => by
      change H.toFunctor.map (t.natTrans.app _) ≫ H.toFunctor.map (δₗ G.toFunctor c m) ≫
          δₗ H.toFunctor c _ = (H.toFunctor.map (δₗ F.toFunctor c m) ≫ δₗ H.toFunctor c _) ≫
            c ⊴ₗ H.toFunctor.map (t.natTrans.app m)
      rw [← H.toFunctor.map_comp_assoc, t.comm, H.toFunctor.map_comp_assoc,
        Functor.OplaxLeftLinear.δₗ_naturality_right, Category.assoc]⟩
  associator F G H := ExactModuleCat.Hom.isoMk <|
    ModuleFunctor.isoMk (Functor.associator _ _ _) fun c m => by
      change 𝟙 _ ≫ H.toFunctor.map (G.toFunctor.map (δₗ F.toFunctor c m)) ≫
          H.toFunctor.map (δₗ G.toFunctor c _) ≫ δₗ H.toFunctor c _ =
        (H.toFunctor.map (G.toFunctor.map (δₗ F.toFunctor c m) ≫ δₗ G.toFunctor c _) ≫
          δₗ H.toFunctor c _) ≫ c ⊴ₗ 𝟙 _
      simp only [Category.id_comp, Functor.map_comp, Category.assoc, actionHomRight_id,
          Category.comp_id]
  leftUnitor F := ExactModuleCat.Hom.isoMk <|
    ModuleFunctor.isoMk (Functor.leftUnitor _) fun c m => by
      change 𝟙 _ ≫ δₗ F.toFunctor c m =
        (F.toFunctor.map (𝟙 _) ≫ δₗ F.toFunctor c m) ≫ c ⊴ₗ 𝟙 _
      simp only [Category.id_comp, Functor.map_id, actionHomRight_id, Category.comp_id]
  rightUnitor F := ExactModuleCat.Hom.isoMk <|
    ModuleFunctor.isoMk (Functor.rightUnitor _) fun c m => by
      change 𝟙 _ ≫ δₗ F.toFunctor c m = (δₗ F.toFunctor c m ≫ 𝟙 _) ≫ c ⊴ₗ 𝟙 _
      simp only [Category.id_comp, Category.comp_id, actionHomRight_id]
  whiskerLeft_id := by module_bicategory_coherence
  whiskerLeft_comp := by module_bicategory_coherence
  id_whiskerLeft := by module_bicategory_coherence
  comp_whiskerLeft := by module_bicategory_coherence
  id_whiskerRight := by module_bicategory_coherence
  comp_whiskerRight := by module_bicategory_coherence
  whiskerRight_id := by module_bicategory_coherence
  whiskerRight_comp := by module_bicategory_coherence
  whisker_assoc := by module_bicategory_coherence
  whisker_exchange := by module_bicategory_coherence
  pentagon := by module_bicategory_coherence
  triangle := by module_bicategory_coherence

end ModTwoCategory

section Regular

variable (𝒜 : Type u) [Category.{v} 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜]

def regularMul : (n : ℕ) → (Fin n → 𝒜) ⥤ 𝒜
  | 0 => (Functor.const _).obj (𝟙_ 𝒜)
  | 1 => Pi.eval (fun _ => 𝒜) 0
  | n + 2 => Functor.prod' (Pi.eval (fun _ => 𝒜) 0)
      (Functor.pi' (fun i : Fin (n + 1) => Pi.eval (fun _ => 𝒜) i.succ) ⋙ regularMul (n + 1)) ⋙
        tensor 𝒜

instance regularMulMonoidal : (n : ℕ) → (regularMul 𝒜 n).Monoidal
  | 0 => Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl _
        μIso := fun _ _ => λ_ (𝟙_ 𝒜)
        μIso_hom_natural_left := fun _ _ => by
          dsimp [regularMul]
          simp only [whiskerRight_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
        μIso_hom_natural_right := fun _ _ => by
          dsimp [regularMul]; simp only [whiskerLeft_id, Category.id_comp, Category.comp_id]
        associativity := fun _ _ _ => by dsimp [regularMul]; simp only [Category.comp_id]; monoidal
        left_unitality := fun _ => by
          dsimp [regularMul]
          simp only [whiskerRight_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
        right_unitality := fun _ => by dsimp [regularMul]; simp only [Category.comp_id]; monoidal }
  | 1 => inferInstanceAs (Pi.eval (fun _ => 𝒜) 0).Monoidal
  | n + 2 =>
    letI := regularMulMonoidal (n + 1)
    inferInstanceAs (Functor.prod' (Pi.eval (fun _ => 𝒜) 0)
      (Functor.pi' (fun i : Fin (n + 1) => Pi.eval (fun _ => 𝒜) i.succ) ⋙ regularMul 𝒜 (n + 1)) ⋙
        tensor 𝒜).Monoidal

@[instance_reducible]
def regularLeftAction (n : ℕ) : MonoidalLeftAction (Fin n → 𝒜) 𝒜 :=
  actionOfMonoidalFunctorToEndofunctorMop (regularMul 𝒜 n ⋙ curriedActionMop 𝒜 𝒜)

@[instance_reducible]
def regularRightAction (n : ℕ) : MonoidalRightAction (Fin n → 𝒜) 𝒜 :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (regularMul 𝒜 n ⋙ MonoidalRightAction.curriedAction 𝒜 𝒜)

end Regular

def Center.freeBimod (Z : Center C) (A : Mon C) : Bimod A A where
  X := Z.1 ⊗ A.X
  actLeft := (α_ A.X Z.1 A.X).inv ≫ (Z.2.β A.X).inv ▷ A.X ≫ (α_ Z.1 A.X A.X).hom ≫ Z.1 ◁ μ
  one_actLeft := by
    have hu : (Z.2.β (𝟙_ C)).hom = (ρ_ Z.1).hom ≫ (λ_ Z.1).inv := by
      obtain ⟨c, hc⟩ : ∃ c : Z.1 ⟶ Z.1, (Z.2.β (𝟙_ C)).hom = (ρ_ Z.1).hom ≫ c ≫ (λ_ Z.1).inv :=
        ⟨(ρ_ Z.1).inv ≫ (Z.2.β (𝟙_ C)).hom ≫ (λ_ Z.1).hom, by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]⟩
      have h1 := Z.2.naturality (λ_ (𝟙_ C)).hom
      rw [Z.2.monoidal, hc] at h1
      have h2 := congrArg (fun t => (ρ_ Z.1).inv ≫ Z.1 ◁ (λ_ (𝟙_ C)).inv ≫ t ≫ (λ_ Z.1).hom) h1
      have hcc : c ≫ c = 𝟙 _ ≫ c := Eq.trans (by monoidal) (h2.symm.trans (by monoidal))
      have : IsIso c := by
        rw [show c = (ρ_ Z.1).inv ≫ (Z.2.β (𝟙_ C)).hom ≫ (λ_ Z.1).hom by
          simp only [hc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]]
        infer_instance
      rw [hc, (cancel_mono c).1 hcc, Category.id_comp]
    have hn : η ▷ Z.1 ≫ (Z.2.β A.X).inv = (Z.2.β (𝟙_ C)).inv ≫ Z.1 ◁ η := by
      rw [Iso.comp_inv_eq, Category.assoc, Z.2.naturality, Iso.inv_hom_id_assoc]
    calc _ = 𝟙 _ ⊗≫ (η ▷ Z.1 ≫ (Z.2.β A.X).inv) ▷ A.X ⊗≫ Z.1 ◁ μ := by monoidal
      _ = 𝟙 _ ⊗≫ Z.1 ◁ (η ▷ A.X ≫ μ) ⊗≫ 𝟙 _ := by
        rw [hn, show (Z.2.β (𝟙_ C)).inv = (λ_ Z.1).hom ≫ (ρ_ Z.1).inv from
          Iso.inv_ext (by rw [hu]; simp only [Category.assoc, Iso.inv_hom_id_assoc,
            Iso.hom_inv_id])]; monoidal
      _ = _ := by rw [MonObj.one_mul]; monoidal
  left_assoc := by
    have hn : μ ▷ Z.1 ≫ (Z.2.β A.X).inv = (Z.2.β (A.X ⊗ A.X)).inv ≫ Z.1 ◁ μ := by
      rw [Iso.comp_inv_eq, Category.assoc, Z.2.naturality, Iso.inv_hom_id_assoc]
    have hm : (Z.2.β (A.X ⊗ A.X)).inv = (α_ A.X A.X Z.1).hom ≫ A.X ◁ (Z.2.β A.X).inv ≫
        (α_ A.X Z.1 A.X).inv ≫ (Z.2.β A.X).inv ▷ A.X ≫ (α_ Z.1 A.X A.X).hom := by
      rw [← cancel_epi (Z.2.β (A.X ⊗ A.X)).hom, Iso.hom_inv_id, Z.2.monoidal]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc,
        Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]
    calc _ = 𝟙 _ ⊗≫ (μ ▷ Z.1 ≫ (Z.2.β A.X).inv) ▷ A.X ⊗≫ Z.1 ◁ μ := by monoidal
      _ = 𝟙 _ ⊗≫ (A.X ◁ (Z.2.β A.X).inv) ▷ A.X ⊗≫ (Z.2.β A.X).inv ▷ (A.X ⊗ A.X) ⊗≫
          Z.1 ◁ (μ ▷ A.X ≫ μ) := by rw [hn, hm]; monoidal
      _ = 𝟙 _ ⊗≫ (A.X ◁ (Z.2.β A.X).inv) ▷ A.X ⊗≫ ((Z.2.β A.X).inv ▷ (A.X ⊗ A.X) ≫
          (Z.1 ⊗ A.X) ◁ μ) ⊗≫ Z.1 ◁ μ := by rw [MonObj.mul_assoc]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  actRight := (α_ Z.1 A.X A.X).hom ≫ Z.1 ◁ μ
  actRight_one := by
    calc _ = (α_ Z.1 A.X (𝟙_ C)).hom ≫ Z.1 ◁ (A.X ◁ η ≫ μ) := by monoidal
      _ = _ := by rw [MonObj.mul_one]; monoidal
  right_assoc := by
    calc _ = (α_ Z.1 A.X (A.X ⊗ A.X)).hom ≫ Z.1 ◁ (A.X ◁ μ ≫ μ) := by monoidal
      _ = _ := by rw [MonObj.mul_assoc_flip]; monoidal
  middle_assoc := by
    calc _ = 𝟙 _ ⊗≫ (Z.2.β A.X).inv ▷ (A.X ⊗ A.X) ⊗≫ Z.1 ◁ (μ ▷ A.X ≫ μ) := by monoidal
      _ = 𝟙 _ ⊗≫ ((Z.2.β A.X).inv ▷ (A.X ⊗ A.X) ≫ (Z.1 ⊗ A.X) ◁ μ) ⊗≫ Z.1 ◁ μ := by
        rw [MonObj.mul_assoc]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

section FreeBimodCentral

open Limits

variable [HasCoequalizers C]

noncomputable def Center.freeBimodTensorIso (Z : Center C) (A : Mon C) (U : Bimod A A) :
    Z.1 ⊗ U.X ≅ Bimod.TensorBimod.X (Center.freeBimod Z A) U where
  hom := ((ρ_ Z.1).inv ≫ Z.1 ◁ η) ▷ U.X ≫ coequalizer.π _ _
  inv := coequalizer.desc ((α_ Z.1 A.X U.X).hom ≫ Z.1 ◁ U.actLeft) (by
    dsimp only [Center.freeBimod]
    calc _ = 𝟙 _ ⊗≫ Z.1 ◁ (μ ▷ U.X ≫ U.actLeft) := by monoidal
      _ = _ := by rw [Bimod.left_assoc]; monoidal)
  hom_inv_id := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coequalizer.π_desc _ _)).trans ?_)
    calc _ = 𝟙 _ ⊗≫ Z.1 ◁ (η ▷ U.X ≫ U.actLeft) := by monoidal
      _ = _ := by rw [Bimod.one_actLeft]; monoidal
  inv_hom_id := by
    refine coequalizer.hom_ext ?_
    have he : ((ρ_ Z.1).inv ≫ Z.1 ◁ η) ▷ A.X ≫ (Center.freeBimod Z A).actRight = 𝟙 _ := by
      dsimp only [Center.freeBimod]
      calc _ = 𝟙 _ ⊗≫ Z.1 ◁ (η ▷ A.X ≫ μ) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [MonObj.one_mul]; monoidal
    refine (coequalizer.π_desc_assoc _ _ _).trans ?_
    dsimp only [Center.freeBimod]
    rw [Category.assoc]
    erw [whisker_exchange_assoc, ← associator_naturality_left_assoc,
      ← Category.assoc (α_ _ _ _).hom]
    erw [← coequalizer.condition]
    erw [← comp_whiskerRight_assoc, he, id_whiskerRight, Category.id_comp]
    exact (Category.comp_id _).symm

noncomputable def Center.tensorFreeBimodIso (Z : Center C) (A : Mon C) (U : Bimod A A) :
    U.X ⊗ Z.1 ≅ Bimod.TensorBimod.X U (Center.freeBimod Z A) where
  hom := U.X ◁ ((ρ_ Z.1).inv ≫ Z.1 ◁ η) ≫ coequalizer.π _ _
  inv := coequalizer.desc (U.X ◁ (Z.2.β A.X).hom ≫ (α_ U.X A.X Z.1).inv ≫ U.actRight ▷ Z.1) (by
    have hβ : (Center.freeBimod Z A).actLeft ≫ (Z.2.β A.X).hom =
        A.X ◁ (Z.2.β A.X).hom ≫ (α_ A.X A.X Z.1).inv ≫ μ ▷ Z.1 := by
      dsimp only [Center.freeBimod]
      simp only [Category.assoc, HalfBraiding.naturality, HalfBraiding.monoidal,
        Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    calc _ = (U.X ⊗ A.X) ◁ (Z.2.β A.X).hom ≫ U.actRight ▷ (A.X ⊗ Z.1) ≫
          (α_ U.X A.X Z.1).inv ≫ U.actRight ▷ Z.1 := by
          dsimp only [Center.freeBimod]; rw [← whisker_exchange_assoc]
      _ = 𝟙 _ ⊗≫ (U.X ⊗ A.X) ◁ (Z.2.β A.X).hom ⊗≫ (U.actRight ▷ A.X ≫ U.actRight) ▷ Z.1 := by
          monoidal
      _ = 𝟙 _ ⊗≫ U.X ◁ A.X ◁ (Z.2.β A.X).hom ⊗≫ (U.X ◁ μ ≫ U.actRight) ▷ Z.1 := by
          rw [Bimod.right_assoc]; monoidal
      _ = _ := by
          conv_rhs => erw [Category.assoc, ← whiskerLeft_comp_assoc, hβ]
          monoidal)
  hom_inv_id := by
    have hu : (Z.2.β (𝟙_ C)).hom = (ρ_ Z.1).hom ≫ (λ_ Z.1).inv := by
      obtain ⟨c, hc⟩ : ∃ c : Z.1 ⟶ Z.1, (Z.2.β (𝟙_ C)).hom = (ρ_ Z.1).hom ≫ c ≫ (λ_ Z.1).inv :=
        ⟨(ρ_ Z.1).inv ≫ (Z.2.β (𝟙_ C)).hom ≫ (λ_ Z.1).hom, by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]⟩
      have h1 := Z.2.naturality (λ_ (𝟙_ C)).hom
      rw [Z.2.monoidal, hc] at h1
      have h2 := congrArg (fun t => (ρ_ Z.1).inv ≫ Z.1 ◁ (λ_ (𝟙_ C)).inv ≫ t ≫ (λ_ Z.1).hom) h1
      have hcc : c ≫ c = 𝟙 _ ≫ c := Eq.trans (by monoidal) (h2.symm.trans (by monoidal))
      have : IsIso c := by
        rw [show c = (ρ_ Z.1).inv ≫ (Z.2.β (𝟙_ C)).hom ≫ (λ_ Z.1).hom by
          simp only [hc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]]
        infer_instance
      rw [hc, (cancel_mono c).1 hcc, Category.id_comp]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coequalizer.π_desc _ _)).trans ?_)
    calc _ = U.X ◁ ((ρ_ Z.1).inv ≫ Z.1 ◁ η ≫ (Z.2.β A.X).hom) ≫ (α_ U.X A.X Z.1).inv ≫
          U.actRight ▷ Z.1 := by
          simp only [whiskerLeft_comp, Category.assoc]; exact Category.assoc _ _ _
      _ = U.X ◁ ((ρ_ Z.1).inv ≫ (Z.2.β (𝟙_ C)).hom ≫ η ▷ Z.1) ≫ (α_ U.X A.X Z.1).inv ≫
          U.actRight ▷ Z.1 := by rw [Z.2.naturality]
      _ = 𝟙 _ ⊗≫ (U.X ◁ η ≫ U.actRight) ▷ Z.1 := by rw [hu]; monoidal
      _ = _ := by rw [Bimod.actRight_one]; monoidal
  inv_hom_id := by
    refine coequalizer.hom_ext ?_
    have hl : A.X ◁ ((ρ_ Z.1).inv ≫ Z.1 ◁ η) ≫ (Center.freeBimod Z A).actLeft =
        (Z.2.β A.X).inv := by
      dsimp only [Center.freeBimod]
      calc _ = 𝟙 _ ⊗≫ ((A.X ⊗ Z.1) ◁ η ≫ (Z.2.β A.X).inv ▷ A.X) ⊗≫ Z.1 ◁ μ := by monoidal
        _ = 𝟙 _ ⊗≫ (Z.2.β A.X).inv ⊗≫ Z.1 ◁ (A.X ◁ η ≫ μ) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
        _ = _ := by rw [MonObj.mul_one]; monoidal
    refine (coequalizer.π_desc_assoc _ _ _).trans ?_
    erw [Category.assoc, Category.assoc]
    erw [← whisker_exchange_assoc]
    erw [coequalizer.condition]
    erw [← associator_inv_naturality_right_assoc, Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    erw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc]
    erw [hl]
    erw [Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
    exact (Category.comp_id _).symm

variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.monBicategory

noncomputable def Center.freeBimodBraiding (Z : Center C) (A : Mon C) (U : Bimod A A) :
    (Center.freeBimod Z A).tensorBimod U ≅ U.tensorBimod (Center.freeBimod Z A) :=
  have hl : A.X ◁ ((ρ_ Z.1).inv ≫ Z.1 ◁ η) ≫ (Center.freeBimod Z A).actLeft =
      (Z.2.β A.X).inv := by
    dsimp only [Center.freeBimod]
    calc _ = 𝟙 _ ⊗≫ ((A.X ⊗ Z.1) ◁ η ≫ (Z.2.β A.X).inv ▷ A.X) ⊗≫ Z.1 ◁ μ := by monoidal
      _ = 𝟙 _ ⊗≫ (Z.2.β A.X).inv ⊗≫ Z.1 ◁ (A.X ◁ η ≫ μ) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [MonObj.mul_one]; monoidal
  Bimod.isoOfIso ((Center.freeBimodTensorIso Z A U).symm ≪≫ Z.2.β U.X ≪≫
    Center.tensorFreeBimodIso Z A U) (by
      erw [← cancel_epi (A.X ◁ (Center.freeBimodTensorIso Z A U).hom), Iso.trans_hom,
        Iso.trans_hom, Iso.symm_hom, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc]
      dsimp only [Center.freeBimodTensorIso, Center.tensorFreeBimodIso, Bimod.tensorBimod_actLeft]
      erw [whiskerLeft_comp_assoc]
      erw [← Category.assoc (A.X ◁ coequalizer.π _ _), Bimod.TensorBimod.whiskerLeft_π_actLeft,
        Category.assoc, Category.assoc]
      erw [coequalizer.π_desc_assoc]
      erw [associator_inv_naturality_middle_assoc]
      erw [← comp_whiskerRight_assoc]
      erw [hl]
      conv_rhs =>
        erw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
        erw [Bimod.TensorBimod.whiskerLeft_π_actLeft]
        erw [associator_inv_naturality_right_assoc]
        erw [whisker_exchange_assoc]
      dsimp only [Bimod.tensorBimod_X, Bimod.TensorBimod.X, Center.freeBimod]
      simp only [Category.assoc]
      erw [Z.2.naturality_assoc, Z.2.monoidal]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
        Iso.inv_hom_id_assoc]
      rfl) (by
      have hjR : (Center.freeBimodTensorIso Z A U).hom ▷ A.X ≫
          Bimod.TensorBimod.actRight (Center.freeBimod Z A) U =
          (α_ Z.1 U.X A.X).hom ≫ Z.1 ◁ U.actRight ≫ (Center.freeBimodTensorIso Z A U).hom := by
        dsimp only [Center.freeBimodTensorIso]
        erw [comp_whiskerRight_assoc]
        erw [Bimod.TensorBimod.π_tensor_id_actRight]
        erw [associator_naturality_left_assoc]
        erw [← whisker_exchange_assoc]
        rfl
      have hk : (U.X ◁ (Z.2.β A.X).hom ≫ (α_ U.X A.X Z.1).inv ≫ U.actRight ▷ Z.1) ≫
          (Center.tensorFreeBimodIso Z A U).hom = coequalizer.π
            (U.actRight ▷ (Center.freeBimod Z A).X)
            ((α_ _ _ _).hom ≫ U.X ◁ (Center.freeBimod Z A).actLeft) := by
        have h := congrArg (fun t => coequalizer.π (U.actRight ▷ (Center.freeBimod Z A).X)
          ((α_ _ _ _).hom ≫ U.X ◁ (Center.freeBimod Z A).actLeft) ≫ t)
          (Center.tensorFreeBimodIso Z A U).inv_hom_id
        dsimp only [Center.tensorFreeBimodIso] at h ⊢
        erw [coequalizer.π_desc_assoc, Category.comp_id] at h
        exact h
      have he : ((ρ_ Z.1).inv ≫ Z.1 ◁ η) ▷ A.X ≫ (Center.freeBimod Z A).actRight = 𝟙 _ := by
        dsimp only [Center.freeBimod]
        calc _ = 𝟙 _ ⊗≫ Z.1 ◁ (η ▷ A.X ≫ μ) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [MonObj.one_mul]; monoidal
      have hkR : (Center.tensorFreeBimodIso Z A U).hom ▷ A.X ≫
          Bimod.TensorBimod.actRight U (Center.freeBimod Z A) =
          (α_ U.X Z.1 A.X).hom ≫ coequalizer.π (U.actRight ▷ (Center.freeBimod Z A).X)
            ((α_ _ _ _).hom ≫ U.X ◁ (Center.freeBimod Z A).actLeft) := by
        dsimp only [Center.tensorFreeBimodIso]
        erw [comp_whiskerRight_assoc]
        erw [Bimod.TensorBimod.π_tensor_id_actRight]
        erw [associator_naturality_middle_assoc]
        erw [← whiskerLeft_comp_assoc]
        erw [he]
        erw [whiskerLeft_id, Category.id_comp]
        rfl
      erw [← cancel_epi ((Center.freeBimodTensorIso Z A U).hom ▷ A.X), Iso.trans_hom,
        Iso.trans_hom, Iso.symm_hom, ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]
      erw [reassoc_of% hjR]
      erw [Iso.hom_inv_id_assoc, comp_whiskerRight_assoc]
      erw [hkR]
      simp only [HalfBraiding.naturality_assoc, HalfBraiding.monoidal_assoc,
        Iso.hom_inv_id_assoc]
      simp only [Category.assoc] at hk
      erw [hk]
      rfl)

attribute [local instance] Bimod.monBicategory

noncomputable def Center.freeBimodCentral (Z : Center C) (A : Mon C) :
    Center (EndMonoidal A) :=
  ⟨Center.freeBimod Z A,
    { β U := Center.freeBimodBraiding Z A U
      monoidal U U' := by
        apply Bimod.hom_ext
        change (Center.freeBimodBraiding Z A (U.tensorBimod U')).hom.hom =
          Bimod.AssociatorBimod.inv (Center.freeBimod Z A) U U' ≫
            (Bimod.whiskerRight (Center.freeBimodBraiding Z A U).hom U').hom ≫
              Bimod.AssociatorBimod.hom U (Center.freeBimod Z A) U' ≫
                (Bimod.whiskerLeft U (Center.freeBimodBraiding Z A U').hom).hom ≫
                  Bimod.AssociatorBimod.inv U U' (Center.freeBimod Z A)
        have hb (V : Bimod A A) : (Center.freeBimodTensorIso Z A V).hom ≫
            (Center.freeBimodBraiding Z A V).hom.hom =
            (Z.2.β V.X).hom ≫ (Center.tensorFreeBimodIso Z A V).hom := by
          exact (Center.freeBimodTensorIso Z A V).hom_inv_id_assoc _
        have l1 : Z.1 ◁ coequalizer.π _ _ ≫
            (Center.freeBimodTensorIso Z A (U.tensorBimod U')).hom ≫
              Bimod.AssociatorBimod.inv (Center.freeBimod Z A) U U' =
            (α_ Z.1 U.X U'.X).inv ≫ (Center.freeBimodTensorIso Z A U).hom ▷ U'.X ≫
              coequalizer.π _ _ := by
          dsimp only [Center.freeBimodTensorIso, Bimod.AssociatorBimod.inv,
            Bimod.AssociatorBimod.invAux]
          erw [Category.assoc]
          erw [coequalizer.π_desc]
          erw [whisker_exchange_assoc]
          erw [id_tensor_π_preserves_coequalizer_inv_desc]
          erw [associator_inv_naturality_left_assoc]
          erw [comp_whiskerRight_assoc]
          rfl
        have l2 : (Center.tensorFreeBimodIso Z A U).hom ▷ U'.X ≫ coequalizer.π _ _ ≫
              Bimod.AssociatorBimod.hom U (Center.freeBimod Z A) U' =
            (α_ U.X Z.1 U'.X).hom ≫ U.X ◁ (Center.freeBimodTensorIso Z A U').hom ≫
              coequalizer.π _ _ := by
          dsimp only [Center.tensorFreeBimodIso, Center.freeBimodTensorIso,
            Bimod.AssociatorBimod.hom, Bimod.AssociatorBimod.homAux]
          erw [coequalizer.π_desc]
          erw [comp_whiskerRight_assoc]
          erw [π_tensor_id_preserves_coequalizer_inv_desc]
          erw [associator_naturality_middle_assoc]
          erw [whiskerLeft_comp_assoc]
          rfl
        have l3 : U.X ◁ (Center.tensorFreeBimodIso Z A U').hom ≫ coequalizer.π _ _ ≫
              Bimod.AssociatorBimod.inv U U' (Center.freeBimod Z A) =
            (α_ U.X U'.X Z.1).inv ≫ coequalizer.π _ _ ▷ Z.1 ≫
              (Center.tensorFreeBimodIso Z A (U.tensorBimod U')).hom := by
          dsimp only [Center.tensorFreeBimodIso, Bimod.AssociatorBimod.inv,
            Bimod.AssociatorBimod.invAux]
          erw [whiskerLeft_comp_assoc]
          erw [coequalizer.π_desc]
          erw [id_tensor_π_preserves_coequalizer_inv_desc]
          erw [associator_inv_naturality_right_assoc]
          erw [whisker_exchange_assoc]
          rfl
        erw [← cancel_epi (Center.freeBimodTensorIso Z A (U.tensorBimod U')).hom,
          ← cancel_epi ((tensorLeft Z.1).map (coequalizer.π _ _))]
        change Z.1 ◁ coequalizer.π _ _ ≫ _ = Z.1 ◁ coequalizer.π _ _ ≫ _
        rw [hb]
        erw [HalfBraiding.naturality_assoc]
        rw [HalfBraiding.monoidal_assoc]
        erw [← Category.assoc (Center.freeBimodTensorIso Z A (U.tensorBimod U')).hom,
          ← Category.assoc (Z.1 ◁ coequalizer.π _ _), l1, Category.assoc, Category.assoc]
        erw [ι_colimMap_assoc]
        erw [parallelPairHom_app_one, ← comp_whiskerRight_assoc, hb, comp_whiskerRight_assoc,
          ← Category.assoc (coequalizer.π _ _),
          ← Category.assoc ((Center.tensorFreeBimodIso Z A U).hom ▷ U'.X), l2, Category.assoc,
          Category.assoc]
        erw [ι_colimMap_assoc]
        erw [parallelPairHom_app_one, ← whiskerLeft_comp_assoc, hb, whiskerLeft_comp_assoc, l3]
        rfl
      naturality {U U'} f := by
        apply Bimod.hom_ext
        change (Bimod.whiskerLeft (Center.freeBimod Z A) f).hom ≫
            (Center.freeBimodBraiding Z A U').hom.hom =
          (Center.freeBimodBraiding Z A U).hom.hom ≫
            (Bimod.whiskerRight f (Center.freeBimod Z A)).hom
        have hb (V : Bimod A A) : (Center.freeBimodTensorIso Z A V).hom ≫
            (Center.freeBimodBraiding Z A V).hom.hom =
            (Z.2.β V.X).hom ≫ (Center.tensorFreeBimodIso Z A V).hom := by
          exact (Center.freeBimodTensorIso Z A V).hom_inv_id_assoc _
        have nj : (Center.freeBimodTensorIso Z A U).hom ≫
            (Bimod.whiskerLeft (Center.freeBimod Z A) f).hom =
            Z.1 ◁ f.hom ≫ (Center.freeBimodTensorIso Z A U').hom := by
          dsimp only [Center.freeBimodTensorIso, Bimod.whiskerLeft_hom]
          erw [Category.assoc]
          erw [ι_colimMap]
          rw [parallelPairHom_app_one]
          erw [← whisker_exchange_assoc]
          rfl
        have nk : (Center.tensorFreeBimodIso Z A U).hom ≫
            (Bimod.whiskerRight f (Center.freeBimod Z A)).hom =
            f.hom ▷ Z.1 ≫ (Center.tensorFreeBimodIso Z A U').hom := by
          dsimp only [Center.tensorFreeBimodIso, Bimod.whiskerRight_hom]
          erw [Category.assoc]
          erw [ι_colimMap]
          rw [parallelPairHom_app_one]
          erw [whisker_exchange_assoc]
          rfl
        erw [← cancel_epi (Center.freeBimodTensorIso Z A U).hom, ← Category.assoc, nj,
          Category.assoc, hb, ← Category.assoc (Center.freeBimodTensorIso Z A U).hom, hb,
          Category.assoc, nk, HalfBraiding.naturality_assoc]
        rfl }⟩

noncomputable def Center.freeBimodFunctor (A : Mon C) : Center C ⥤ Center (EndMonoidal A) where
  obj Z := Center.freeBimodCentral Z A
  map {Z Z'} f :=
    { f :=
        { hom := f.f ▷ A.X
          left_act_hom := by
            have hn : (Z.2.β A.X).inv ≫ f.f ▷ A.X = A.X ◁ f.f ≫ (Z'.2.β A.X).inv := by
              rw [Iso.inv_comp_eq, ← Category.assoc, ← f.comm, Category.assoc,
                Iso.hom_inv_id, Category.comp_id]
            change ((α_ A.X Z.1 A.X).inv ≫ (Z.2.β A.X).inv ▷ A.X ≫ (α_ Z.1 A.X A.X).hom ≫
                Z.1 ◁ μ) ≫ f.f ▷ A.X = A.X ◁ f.f ▷ A.X ≫ (α_ A.X Z'.1 A.X).inv ≫
                (Z'.2.β A.X).inv ▷ A.X ≫ (α_ Z'.1 A.X A.X).hom ≫ Z'.1 ◁ μ
            calc _ = (α_ A.X Z.1 A.X).inv ≫ ((Z.2.β A.X).inv ≫ f.f ▷ A.X) ▷ A.X ≫
                  (α_ Z'.1 A.X A.X).hom ≫ Z'.1 ◁ μ := by
                  simp only [Category.assoc, comp_whiskerRight, whisker_exchange,
                    associator_naturality_left_assoc]
              _ = _ := by
                  rw [hn]
                  simp only [Category.assoc, comp_whiskerRight,
                    associator_inv_naturality_middle_assoc]
          right_act_hom := by
            change ((α_ Z.1 A.X A.X).hom ≫ Z.1 ◁ μ) ≫ f.f ▷ A.X =
              (f.f ▷ A.X) ▷ A.X ≫ (α_ Z'.1 A.X A.X).hom ≫ Z'.1 ◁ μ
            simp only [Category.assoc, whisker_exchange, associator_naturality_left_assoc] }
      comm U := by
        apply Bimod.hom_ext
        change (Bimod.whiskerRight _ U).hom ≫ (Center.freeBimodBraiding Z' A U).hom.hom =
          (Center.freeBimodBraiding Z A U).hom.hom ≫ (Bimod.whiskerLeft U _).hom
        have hb (W : Center C) : (Center.freeBimodTensorIso W A U).hom ≫
            (Center.freeBimodBraiding W A U).hom.hom =
            (W.2.β U.X).hom ≫ (Center.tensorFreeBimodIso W A U).hom := by
          exact (Center.freeBimodTensorIso W A U).hom_inv_id_assoc _
        have hu : ((ρ_ Z.1).inv ≫ Z.1 ◁ η) ≫ f.f ▷ A.X = f.f ≫ (ρ_ Z'.1).inv ≫ Z'.1 ◁ η := by
          rw [Category.assoc, whisker_exchange, ← rightUnitor_inv_naturality_assoc]
        have nj (g : Center.freeBimod Z A ⟶ Center.freeBimod Z' A) (hg : g.hom = f.f ▷ A.X) :
            (Center.freeBimodTensorIso Z A U).hom ≫ (Bimod.whiskerRight g U).hom =
            f.f ▷ U.X ≫ (Center.freeBimodTensorIso Z' A U).hom := by
          dsimp only [Center.freeBimodTensorIso, Bimod.whiskerRight_hom]
          erw [Category.assoc]
          erw [ι_colimMap]
          erw [parallelPairHom_app_one, hg, ← comp_whiskerRight_assoc, hu,
            comp_whiskerRight_assoc, comp_whiskerRight_assoc]
          rfl
        have nk (g : Center.freeBimod Z A ⟶ Center.freeBimod Z' A) (hg : g.hom = f.f ▷ A.X) :
            (Center.tensorFreeBimodIso Z A U).hom ≫ (Bimod.whiskerLeft U g).hom =
            U.X ◁ f.f ≫ (Center.tensorFreeBimodIso Z' A U).hom := by
          dsimp only [Center.tensorFreeBimodIso, Bimod.whiskerLeft_hom]
          erw [Category.assoc]
          erw [ι_colimMap]
          erw [parallelPairHom_app_one, hg, ← whiskerLeft_comp_assoc, hu,
            whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
          rfl
        erw [← cancel_epi (Center.freeBimodTensorIso Z A U).hom, ← Category.assoc, nj _ rfl,
          Category.assoc, hb, ← Category.assoc (Center.freeBimodTensorIso Z A U).hom, hb,
          Category.assoc, nk _ rfl, ← f.comm_assoc]
        rfl }

end FreeBimodCentral

end CategoryTheory
