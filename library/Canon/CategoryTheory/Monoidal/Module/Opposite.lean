import Canon.CategoryTheory.Monoidal.Module.Rex
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Presentable.Adjunction


universe w v u v₁ u₁

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalOpposite
  CategoryTheory.MonoidalCategory.MonoidalLeftAction
  CategoryTheory.MonoidalCategory.MonoidalRightAction CategoryTheory.MonObj

namespace CategoryTheory

variable {k : Type w} [CommRing k]

abbrev LFPCat.toPr (A : LFPCat.{w, v, u} k) : Pr.{w, v, u} k where
  carrier := A
  isLocallyPresentable :=
    ⟨⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, A.isLocallyFinitelyPresentable⟩⟩

class LFPCat.IsTensorCategory (A : LFPCat.{w, v, u} k) [MonoidalCategory A] : Prop
    extends Pr.IsTensorCategory k A.toPr where
  isFinitelyPresentable_tensorUnit : IsFinitelyPresentable.{v} (𝟙_ A)
  isFinitelyPresentable_tensorObj {X Y : A} :
    IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} Y → IsFinitelyPresentable.{v} (X ⊗ Y)

section MonoidalOpposite

variable (C : Type u₁) [Category.{v₁} C]

instance MonoidalOpposite.preadditive [Preadditive C] : Preadditive Cᴹᵒᵖ :=
  Preadditive.ofFullyFaithful (unmopEquiv C).fullyFaithfulFunctor

instance MonoidalOpposite.linear (R : Type w) [Semiring R] [Preadditive C] [Linear R C] :
    Linear R Cᴹᵒᵖ where
  homModule _ _ := (unmopEquiv C).fullyFaithfulFunctor.homEquiv.module R
  smul_comp _ _ _ _ _ _ := (unmopEquiv C).fullyFaithfulFunctor.map_injective (by
    simp only [Equiv.smul_def, Functor.map_comp, Functor.FullyFaithful.homEquiv_apply,
      Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage,
      Linear.smul_comp])
  comp_smul _ _ _ _ _ _ := (unmopEquiv C).fullyFaithfulFunctor.map_injective (by
    simp only [Equiv.smul_def, Functor.map_comp, Functor.FullyFaithful.homEquiv_apply,
      Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage,
      Linear.comp_smul])

end MonoidalOpposite

section Module

variable (A B : LFPCat.{w, v, u} k) [MonoidalCategory A] [LFPCat.IsTensorCategory A]
  [MonoidalCategory B] [LFPCat.IsTensorCategory B]

class LFPCat.IsRightModuleCategory (M : LFPCat.{w, v, u} k) [MonoidalRightAction A M] : Prop
    extends Pr.IsRightModuleCategory k A.toPr M.toPr where
  isFinitelyPresentable_actionObj {m : M} {X : A} :
    IsFinitelyPresentable.{v} m → IsFinitelyPresentable.{v} X →
      IsFinitelyPresentable.{v} (m ⊙ᵣ X)

class LFPCat.IsLeftModuleCategory (M : LFPCat.{w, v, u} k) [MonoidalLeftAction A M] : Prop
    extends Pr.IsLeftModuleCategory k A.toPr M.toPr where
  isFinitelyPresentable_actionObj {X : A} {m : M} :
    IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} m →
      IsFinitelyPresentable.{v} (X ⊙ₗ m)

class LFPCat.BimoduleCategory (M : LFPCat.{w, v, u} k) [MonoidalLeftAction A M]
    [MonoidalRightAction B M] extends Pr.BimoduleCategory A.toPr B.toPr M.toPr where
  isFinitelyPresentable_leftAction {X : A} {m : M} :
    IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} m →
      IsFinitelyPresentable.{v} (X ⊙ₗ m)
  isFinitelyPresentable_rightAction {m : M} {Y : B} :
    IsFinitelyPresentable.{v} m → IsFinitelyPresentable.{v} Y →
      IsFinitelyPresentable.{v} (m ⊙ᵣ Y)

end Module

abbrev MonoidalOpposite.firstOppositeBraiding (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] [BraidedCategory C] : BraidedCategory Cᴹᵒᵖ :=
  reverseBraiding Cᴹᵒᵖ

section Enveloping

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S] [SymmetricCategory S]

noncomputable def Mon.mop (M : Mon S) : Mon S :=
  (unmopFunctor S).mapMon.obj ((MonObj.mopEquiv S).functor.obj M)

noncomputable def Mon.envelopingAlgebra (M : Mon S) : Mon S := M ⊗ M.mop

noncomputable instance Mon.envelopingAlgebra.modObjSelf (M : Mon S) :
    ModObj (Mon.envelopingAlgebra M).X M.X where
  smul := (Mon.envelopingAlgebra M).X ◁ ((ρ_ M.X).inv ≫ M.X ◁ η[M.X]) ≫
    μ[(Mon.envelopingAlgebra M).X] ≫ μ[M.X]
  one_smul := by
    have key (E : S) [MonObj E] (s : M.X ⟶ E) (p : E ⟶ M.X) (h : s ≫ p = 𝟙 M.X) :
        η[E] ▷ M.X ≫ E ◁ s ≫ μ[E] ≫ p = (λ_ M.X).hom := by
      rw [← whisker_exchange_assoc, MonObj.one_mul_assoc, leftUnitor_naturality_assoc, h,
        Category.comp_id]
    refine key _ _ _ ?_
    change ((ρ_ M.X).inv ≫ M.X ◁ η) ≫ μ = 𝟙 M.X
    rw [Category.assoc, MonObj.mul_one, Iso.inv_hom_id]
  mul_smul := by
    have mul_comp_mul : μ[(Mon.envelopingAlgebra M).X] ≫ μ[M.X] =
        (Mon.envelopingAlgebra M).X ◁ μ[M.X] ≫
          (Mon.envelopingAlgebra M).X ◁ ((ρ_ M.X).inv ≫ M.X ◁ η[M.X]) ≫
            μ[(Mon.envelopingAlgebra M).X] ≫ μ[M.X] := by
      change (tensorμ M.X M.X M.X M.X ≫ (μ ⊗ₘ ((β_ M.X M.X).hom ≫ μ))) ≫ μ =
        (M.X ⊗ M.X) ◁ μ ≫ (M.X ⊗ M.X) ◁ ((ρ_ M.X).inv ≫ M.X ◁ η) ≫
          (tensorμ M.X M.X M.X M.X ≫ (μ ⊗ₘ ((β_ M.X M.X).hom ≫ μ))) ≫ μ
      simp only [Category.assoc]
      have mul4 : (μ ⊗ₘ μ) ≫ μ = (α_ M.X M.X (M.X ⊗ M.X)).hom ≫ M.X ◁ (α_ M.X M.X M.X).inv ≫
          (α_ M.X (M.X ⊗ M.X) M.X).inv ≫ (M.X ◁ μ) ▷ M.X ≫ μ ▷ M.X ≫ μ := by
        calc _ = (α_ M.X M.X (M.X ⊗ M.X)).hom ≫ M.X ◁ M.X ◁ μ ≫ M.X ◁ μ ≫ μ := by
              rw [tensorHom_def', Category.assoc, MonObj.mul_assoc]; monoidal
          _ = (α_ M.X M.X (M.X ⊗ M.X)).hom ≫ M.X ◁ ((α_ M.X M.X M.X).inv ≫ μ ▷ M.X ≫ μ) ≫ μ := by
              rw [← MonObj.mul_assoc_flip]; monoidal
          _ = _ := by
              conv_rhs => rw [MonObj.mul_assoc]
              monoidal
      have h1 : M.X ◁ η ≫ (β_ M.X M.X).hom ≫ μ = (ρ_ M.X).hom := by
        rw [BraidedCategory.braiding_naturality_right_assoc, MonObj.one_mul, braiding_leftUnitor]
      have h2 : (M.X ⊗ M.X) ◁ ((ρ_ M.X).inv ≫ M.X ◁ η) ≫ tensorμ M.X M.X M.X M.X ≫
          (μ ⊗ₘ ((β_ M.X M.X).hom ≫ μ)) = (α_ M.X M.X M.X).hom ≫ M.X ◁ (β_ M.X M.X).hom ≫
            (α_ M.X M.X M.X).inv ≫ μ ▷ M.X := by
        rw [whiskerLeft_comp_assoc, ← id_tensorHom M.X (η : 𝟙_ S ⟶ M.X),
          tensorμ_natural_right_assoc, tensorHom_comp_tensorHom, h1]
        simp only [tensorμ, tensorHom_def]
        monoidal
      rw [reassoc_of% h2]
      calc _ = (α_ M.X M.X (M.X ⊗ M.X)).hom ≫ M.X ◁ (α_ M.X M.X M.X).inv ≫
            M.X ◁ (β_ M.X M.X).hom ▷ M.X ≫ M.X ◁ (α_ M.X M.X M.X).hom ≫
              M.X ◁ M.X ◁ (β_ M.X M.X).hom ≫ (α_ M.X M.X (M.X ⊗ M.X)).inv ≫ (μ ⊗ₘ μ) ≫ μ := by
            simp only [tensorμ, tensorHom_def']; monoidal
        _ = (α_ M.X M.X (M.X ⊗ M.X)).hom ≫ M.X ◁ ((β_ M.X (M.X ⊗ M.X)).hom ≫ μ ▷ M.X) ≫
            (α_ M.X M.X M.X).inv ≫ μ ▷ M.X ≫ μ := by
          rw [BraidedCategory.braiding_tensor_right_hom, mul4]; monoidal
        _ = _ := by rw [← BraidedCategory.braiding_naturality_right]; monoidal
    have key (E : S) [MonObj E] (s : M.X ⟶ E) (p : E ⟶ M.X)
        (h : μ[E] ≫ p = E ◁ p ≫ E ◁ s ≫ μ[E] ≫ p) :
        μ[E] ▷ M.X ≫ E ◁ s ≫ μ[E] ≫ p =
          (α_ E E M.X).hom ≫ E ◁ (E ◁ s ≫ μ[E] ≫ p) ≫ E ◁ s ≫ μ[E] ≫ p := by
      conv_lhs => rw [← whisker_exchange_assoc, MonObj.mul_assoc_assoc, h]
      monoidal
    exact key _ _ _ mul_comp_mul

end Enveloping

namespace RightMod

attribute [scoped instance] MonoidalCategory.MonoidalLeftAction.monoidalOppositeLeftAction

end RightMod

section RightMod

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

open scoped RightMod

abbrev RightMod (B : C) [MonObj B] := Mod C (mop B)

variable {C} {B : C} [MonObj B]

instance RightMod.modObjTensor (c : C) (M : RightMod C B) : ModObj (mop B) (c ⊗ M.X) where
  smul := (α_ c M.X B).hom ≫ c ◁ (γ[mop B, M.X] : M.X ⊗ B ⟶ M.X)
  one_smul := by
    have key (g : M.X ⊗ B ⟶ M.X) (h : M.X ◁ η[B] ≫ g = (ρ_ M.X).hom) :
        (c ⊗ M.X) ◁ η[B] ≫ (α_ c M.X B).hom ≫ c ◁ g = (ρ_ (c ⊗ M.X)).hom := by
      calc _ = (α_ c M.X (𝟙_ C)).hom ≫ c ◁ (M.X ◁ η[B] ≫ g) := by monoidal
        _ = _ := by rw [h]; monoidal
    exact key γ[mop B, M.X] (ModObj.one_smul (M := mop B) M.X)
  mul_smul := by
    have key (g : M.X ⊗ B ⟶ M.X) (h : M.X ◁ μ[B] ≫ g = (α_ M.X B B).inv ≫ g ▷ B ≫ g) :
        (c ⊗ M.X) ◁ μ[B] ≫ (α_ c M.X B).hom ≫ c ◁ g = (α_ (c ⊗ M.X) B B).inv ≫
          ((α_ c M.X B).hom ≫ c ◁ g) ▷ B ≫ (α_ c M.X B).hom ≫ c ◁ g := by
      calc _ = (α_ c M.X (B ⊗ B)).hom ≫ c ◁ (M.X ◁ μ[B] ≫ g) := by monoidal
        _ = _ := by rw [h]; monoidal
    exact key γ[mop B, M.X] (ModObj.mul_smul (M := mop B) M.X)

/-- The data of the action of `C` on right `B`-modules by tensoring on the left. -/
@[instance_reducible]
def RightMod.tensorLeftStruct : MonoidalLeftActionStruct C (RightMod C B) where
  actionObj c M := ⟨c ⊗ M.X⟩
  actionHomLeft {c c'} f M := Mod.Hom.mk' (f ▷ M.X) (by
    have key (g : M.X ⊗ B ⟶ M.X) : ((α_ c M.X B).hom ≫ c ◁ g) ≫ f ▷ M.X =
        (f ▷ M.X) ▷ B ≫ (α_ c' M.X B).hom ≫ c' ◁ g := by
      rw [Category.assoc, whisker_exchange]; monoidal
    exact key γ[mop B, M.X])
  actionHomRight c M N f := Mod.Hom.mk' (c ◁ f.hom) (by
    have key (g : M.X ⊗ B ⟶ M.X) (g' : N.X ⊗ B ⟶ N.X) (h : g ≫ f.hom = f.hom ▷ B ≫ g') :
        ((α_ c M.X B).hom ≫ c ◁ g) ≫ c ◁ f.hom = (c ◁ f.hom) ▷ B ≫ (α_ c N.X B).hom ≫ c ◁ g' := by
      rw [Category.assoc, ← whiskerLeft_comp, h]; monoidal
    exact key γ[mop B, M.X] γ[mop B, N.X] (IsModHom.smul_hom (A := mop B) (f := f.hom)))
  actionAssocIso c c' M :=
    { hom := Mod.Hom.mk' (α_ c c' M.X).hom (by
        have key (g : M.X ⊗ B ⟶ M.X) : ((α_ (c ⊗ c') M.X B).hom ≫ (c ⊗ c') ◁ g) ≫
            (α_ c c' M.X).hom = (α_ c c' M.X).hom ▷ B ≫ (α_ c (c' ⊗ M.X) B).hom ≫
              c ◁ ((α_ c' M.X B).hom ≫ c' ◁ g) := by monoidal
        exact key γ[mop B, M.X])
      inv := Mod.Hom.mk' (α_ c c' M.X).inv (by
        have key (g : M.X ⊗ B ⟶ M.X) : ((α_ c (c' ⊗ M.X) B).hom ≫
            c ◁ ((α_ c' M.X B).hom ≫ c' ◁ g)) ≫ (α_ c c' M.X).inv =
              (α_ c c' M.X).inv ▷ B ≫ (α_ (c ⊗ c') M.X B).hom ≫ (c ⊗ c') ◁ g := by monoidal
        exact key γ[mop B, M.X])
      hom_inv_id := Mod.hom_ext _ _ (α_ c c' M.X).hom_inv_id
      inv_hom_id := Mod.hom_ext _ _ (α_ c c' M.X).inv_hom_id }
  actionUnitIso M :=
    { hom := Mod.Hom.mk' (λ_ M.X).hom (by
        have key (g : M.X ⊗ B ⟶ M.X) : ((α_ (𝟙_ C) M.X B).hom ≫ 𝟙_ C ◁ g) ≫ (λ_ M.X).hom =
            (λ_ M.X).hom ▷ B ≫ g := by monoidal
        exact key γ[mop B, M.X])
      inv := Mod.Hom.mk' (λ_ M.X).inv (by
        have key (g : M.X ⊗ B ⟶ M.X) : g ≫ (λ_ M.X).inv =
            (λ_ M.X).inv ▷ B ≫ (α_ (𝟙_ C) M.X B).hom ≫ 𝟙_ C ◁ g := by monoidal
        exact key γ[mop B, M.X])
      hom_inv_id := Mod.hom_ext _ _ (λ_ M.X).hom_inv_id
      inv_hom_id := Mod.hom_ext _ _ (λ_ M.X).inv_hom_id }

/-- Right `B`-modules in `C` form a left `C`-module category: `c` sends a module `M` to `c ⊗ M.X`,
on which `B` acts through the associator followed by the action on `M`, morphisms act by
whiskering, and the associativity and unit constraints are those of `C`.  The action is
functorial in both variables and satisfies the pentagon and triangle identities.  Here `C` is any
monoidal category.  The source takes a linear one: then the category of modules is linear as well
(`RightMod.linear`), and the action is linear in both variables.

See more: brochier-jordan-snyder-dualizability p.53; entries p.4144
Convention: a right `B`-module is a module over `mop B` for `C` acting on itself from the right, and the associator `(c ⊗ M) ⊗ B ⟶ c ⊗ (M ⊗ B)` is Mathlib's `α_`. -/
instance RightMod.leftAction : MonoidalLeftAction C (RightMod C B) where
  toMonoidalLeftActionStruct := RightMod.tensorLeftStruct
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := Mod.hom_ext _ _ (by simp +instances [RightMod.tensorLeftStruct])
  id_actionHomLeft _ _ := Mod.hom_ext _ _ (by simp +instances [RightMod.tensorLeftStruct])
  actionHom_comp _ _ _ _ := Mod.hom_ext _ _ (by
    simp +instances [RightMod.tensorLeftStruct, whisker_exchange_assoc])
  actionAssocIso_hom_naturality _ _ _ := Mod.hom_ext _ _ (by
    simp +instances [RightMod.tensorLeftStruct, tensorHom_def])
  actionUnitIso_hom_naturality _ := Mod.hom_ext _ _ (by
    simp +instances [RightMod.tensorLeftStruct])
  whiskerLeft_actionHomLeft _ _ _ _ _ := Mod.hom_ext _ _ (by
    simp +instances [RightMod.tensorLeftStruct])
  whiskerRight_actionHomLeft _ _ _ := Mod.hom_ext _ _ (by
    simp +instances [RightMod.tensorLeftStruct])
  associator_actionHom _ _ _ _ := Mod.hom_ext _ _ (by
    simp +instances [RightMod.tensorLeftStruct])
  leftUnitor_actionHom _ _ := Mod.hom_ext _ _ (by simp +instances [RightMod.tensorLeftStruct])
  rightUnitor_actionHom _ _ := Mod.hom_ext _ _ (by simp +instances [RightMod.tensorLeftStruct])

end RightMod

section ModAdditive

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalLeftAction C D] [Preadditive D] {A : C} [MonObj A]

@[instance_reducible]
def Mod.preadditiveOfAdditiveAction
    (h : ∀ {X Y : D} (f g : X ⟶ Y), A ⊴ₗ (f + g) = A ⊴ₗ f + A ⊴ₗ g) :
    Preadditive (Mod D A) where
  homGroup M N :=
    let L : (M.X ⟶ N.X) →+ (A ⊙ₗ M.X ⟶ A ⊙ₗ N.X) := AddMonoidHom.mk' (fun f => A ⊴ₗ f) h
    letI : Zero (M ⟶ N) := ⟨Mod.Hom.mk' 0 (by
      rw [Limits.comp_zero, Limits.zero_comp.symm]
      exact congrArg (· ≫ _) L.map_zero.symm)⟩
    letI : Add (M ⟶ N) := ⟨fun f g => Mod.Hom.mk' (f.hom + g.hom) (by
      rw [Preadditive.comp_add, h, Preadditive.add_comp, IsModHom.smul_hom, IsModHom.smul_hom])⟩
    letI : Neg (M ⟶ N) := ⟨fun f => Mod.Hom.mk' (-f.hom) (by
      rw [Preadditive.comp_neg, IsModHom.smul_hom, ← Preadditive.neg_comp]
      exact congrArg (· ≫ _) (L.map_neg f.hom).symm)⟩
    letI : Sub (M ⟶ N) := ⟨fun f g => Mod.Hom.mk' (f.hom - g.hom) (by
      rw [Preadditive.comp_sub, IsModHom.smul_hom, IsModHom.smul_hom, ← Preadditive.sub_comp]
      exact congrArg (· ≫ _) (L.map_sub f.hom g.hom).symm)⟩
    letI : SMul ℕ (M ⟶ N) := ⟨fun n f => Mod.Hom.mk' (n • f.hom) (by
      rw [Preadditive.comp_nsmul, IsModHom.smul_hom, ← Preadditive.nsmul_comp]
      exact congrArg (· ≫ _) (L.map_nsmul n f.hom).symm)⟩
    letI : SMul ℤ (M ⟶ N) := ⟨fun n f => Mod.Hom.mk' (n • f.hom) (by
      rw [Preadditive.comp_zsmul, IsModHom.smul_hom, ← Preadditive.zsmul_comp]
      exact congrArg (· ≫ _) (L.map_zsmul n f.hom).symm)⟩
    Function.Injective.addCommGroup Mod.Hom.hom (fun _ _ => Mod.Hom.ext) rfl (fun _ _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ _ _ _ := Mod.Hom.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Mod.Hom.ext (Preadditive.comp_add _ _ _ _ _ _)

/-- The scalar multiples of module maps, when acting by `A` commutes with scalars. -/
@[instance_reducible]
def Mod.linearOfSMulAction (R : Type w) [Semiring R] [Linear R D]
    (hadd : ∀ {X Y : D} (f g : X ⟶ Y), A ⊴ₗ (f + g) = A ⊴ₗ f + A ⊴ₗ g)
    (h : ∀ {X Y : D} (r : R) (f : X ⟶ Y), A ⊴ₗ (r • f) = r • A ⊴ₗ f) :
    letI := Mod.preadditiveOfAdditiveAction hadd
    Linear R (Mod D A) :=
  letI := Mod.preadditiveOfAdditiveAction hadd
  { homModule M N :=
      letI : SMul R (M ⟶ N) := ⟨fun r f => Mod.Hom.mk' (r • f.hom) (by
        rw [Linear.comp_smul, IsModHom.smul_hom, h, Linear.smul_comp])⟩
      Function.Injective.module R ⟨⟨Mod.Hom.hom, rfl⟩, fun _ _ => rfl⟩ (fun _ _ => Mod.Hom.ext)
        (fun _ _ => rfl)
    smul_comp _ _ _ _ _ _ := Mod.Hom.ext (Linear.smul_comp _ _ _ _ _ _)
    comp_smul _ _ _ _ _ _ := Mod.Hom.ext (Linear.comp_smul _ _ _ _ _ _) }

end ModAdditive

section ModSelfAdditive

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] (A : C) [MonObj A]

instance Mod.preadditive : Preadditive (Mod C A) :=
  Mod.preadditiveOfAdditiveAction (fun f g => MonoidalPreadditive.whiskerLeft_add f g)

instance Mod.linear (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C] :
    Linear R (Mod C A) :=
  Mod.linearOfSMulAction R (fun f g => MonoidalPreadditive.whiskerLeft_add f g)
    (fun r f => MonoidalLinear.whiskerLeft_smul _ r f)

end ModSelfAdditive

section RightModAdditive

open scoped RightMod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] (B : C) [MonObj B]

instance RightMod.preadditive : Preadditive (RightMod C B) :=
  Mod.preadditiveOfAdditiveAction (fun f g => MonoidalPreadditive.add_whiskerRight f g)

instance RightMod.linear (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C] :
    Linear R (RightMod C B) :=
  Mod.linearOfSMulAction R (fun f g => MonoidalPreadditive.add_whiskerRight f g)
    (fun r f => MonoidalLinear.smul_whiskerRight r f _)

end RightModAdditive

end CategoryTheory
