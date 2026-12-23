import Canon.CategoryTheory.Monoidal.Module.Finite
import Canon.CategoryTheory.Monoidal.Fusion.Dualizable
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe w v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonoidalRightAction MonObj Functor.LaxLeftLinear
  Functor.LaxRightLinear

attribute [local instance] endofunctorMonoidalCategory

namespace MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {C' : Type u₃} [Category.{v₃} C']
  [MonoidalCategory C'] {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D]
  (M : Type u₂) [Category.{v₂} M]

def LeftTwist (F : C' ⥤ C) : Type u₂ := M

def RightTwist (G : C' ⥤ D) : Type u₂ := M

variable {M} (F : C' ⥤ C) (G : C' ⥤ D)

instance : Category.{v₂} (LeftTwist M F) := inferInstanceAs (Category M)

instance : Category.{v₂} (RightTwist M G) := inferInstanceAs (Category M)

instance [Preadditive M] : Preadditive (LeftTwist M F) := inferInstanceAs (Preadditive M)

instance {k : Type w} [Semiring k] [Preadditive M] [Linear k M] : Linear k (LeftTwist M F) :=
  inferInstanceAs (Linear k M)

instance [Abelian M] : Abelian (LeftTwist M F) := inferInstanceAs (Abelian M)

instance [Preadditive M] : Preadditive (RightTwist M G) := inferInstanceAs (Preadditive M)

instance {k : Type w} [Semiring k] [Preadditive M] [Linear k M] : Linear k (RightTwist M G) :=
  inferInstanceAs (Linear k M)

instance [Abelian M] : Abelian (RightTwist M G) := inferInstanceAs (Abelian M)

variable [F.Monoidal] [G.Monoidal]

instance [MonoidalLeftAction C M] : MonoidalLeftAction C' (LeftTwist M F) :=
  actionOfMonoidalFunctorToEndofunctorMop (D := M) (F ⋙ curriedActionMop C M)

instance [MonoidalRightAction D M] : MonoidalRightAction D (LeftTwist M F) :=
  inferInstanceAs (MonoidalRightAction D M)

instance [MonoidalRightAction D M] : MonoidalRightAction C' (RightTwist M G) :=
  actionOfMonoidalFunctorToEndofunctor (D := M) (G ⋙ MonoidalRightAction.curriedAction D M)

instance [MonoidalLeftAction C M] : MonoidalLeftAction C (RightTwist M G) :=
  inferInstanceAs (MonoidalLeftAction C M)

variable [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]

instance : BimoduleAction C' D (LeftTwist M F) where
  middleAssoc a (m : M) b := BimoduleAction.middleAssoc (F.obj a) (m : M) b
  middleAssoc_naturality_left f (m : M) b :=
    BimoduleAction.middleAssoc_naturality_left (F.map f) (m : M) b
  middleAssoc_naturality_mid a _ _ g b :=
    BimoduleAction.middleAssoc_naturality_mid (M := M) (F.obj a) g b
  middleAssoc_naturality_right a (m : M) _ _ h :=
    BimoduleAction.middleAssoc_naturality_right (F.obj a) (m : M) h
  pentagon_left a a' (m : M) b := by
    change (BimoduleAction.middleAssoc (F.obj (a ⊗ a')) (m : M) b).hom ≫
        (Functor.OplaxMonoidal.δ F a a' ⊵ₗ ((m : M) ⊙ᵣ b) ≫
          (αₗ (F.obj a) (F.obj a') ((m : M) ⊙ᵣ b)).hom) =
      (Functor.OplaxMonoidal.δ F a a' ⊵ₗ (m : M) ≫ (αₗ (F.obj a) (F.obj a') (m : M)).hom) ⊵ᵣ b ≫
        (BimoduleAction.middleAssoc (F.obj a) (F.obj a' ⊙ₗ (m : M)) b).hom ≫
          F.obj a ⊴ₗ (BimoduleAction.middleAssoc (F.obj a') (m : M) b).hom
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [← reassoc_of% (BimoduleAction.middleAssoc_naturality_left
      (Functor.OplaxMonoidal.δ F a a') (m : M) b), BimoduleAction.pentagon_left]
  pentagon_right a (m : M) b b' := BimoduleAction.pentagon_right (F.obj a) (m : M) b b'
  triangle_left (m : M) b := by
    change (BimoduleAction.middleAssoc (F.obj (𝟙_ C')) (m : M) b).hom ≫
        (Functor.OplaxMonoidal.η F ⊵ₗ ((m : M) ⊙ᵣ b) ≫ (λₗ ((m : M) ⊙ᵣ b)).hom) =
      (Functor.OplaxMonoidal.η F ⊵ₗ (m : M) ≫ (λₗ (m : M)).hom) ⊵ᵣ b
    rw [← reassoc_of% (BimoduleAction.middleAssoc_naturality_left (Functor.OplaxMonoidal.η F)
      (m : M) b), BimoduleAction.triangle_left, MonoidalRightAction.comp_actionHomLeft]
  triangle_right a (m : M) := BimoduleAction.triangle_right (B := D) (F.obj a) (m : M)

instance : BimoduleAction C C' (RightTwist M G) where
  middleAssoc a (m : M) b := BimoduleAction.middleAssoc a (m : M) (G.obj b)
  middleAssoc_naturality_left f (m : M) b :=
    BimoduleAction.middleAssoc_naturality_left f (m : M) (G.obj b)
  middleAssoc_naturality_mid a _ _ g b :=
    BimoduleAction.middleAssoc_naturality_mid (M := M) a g (G.obj b)
  middleAssoc_naturality_right a (m : M) _ _ h :=
    BimoduleAction.middleAssoc_naturality_right a (m : M) (G.map h)
  pentagon_left a a' (m : M) b := BimoduleAction.pentagon_left a a' (m : M) (G.obj b)
  pentagon_right a (m : M) b b' := by
    change (BimoduleAction.middleAssoc a (m : M) (G.obj (b ⊗ b'))).hom ≫
        a ⊴ₗ ((m : M) ⊴ᵣ Functor.OplaxMonoidal.δ G b b' ≫ (αᵣ (m : M) (G.obj b) (G.obj b')).hom) =
      ((a ⊙ₗ (m : M)) ⊴ᵣ Functor.OplaxMonoidal.δ G b b' ≫
          (αᵣ (a ⊙ₗ (m : M)) (G.obj b) (G.obj b')).hom) ≫
        (BimoduleAction.middleAssoc a (m : M) (G.obj b)).hom ⊵ᵣ G.obj b' ≫
          (BimoduleAction.middleAssoc a ((m : M) ⊙ᵣ G.obj b) (G.obj b')).hom
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [← reassoc_of% (BimoduleAction.middleAssoc_naturality_right a (m : M)
      (Functor.OplaxMonoidal.δ G b b')), BimoduleAction.pentagon_right]
  triangle_left (m : M) b := BimoduleAction.triangle_left (A := C) (m : M) (G.obj b)
  triangle_right a (m : M) := by
    change (BimoduleAction.middleAssoc a (m : M) (G.obj (𝟙_ C'))).hom ≫
        a ⊴ₗ ((m : M) ⊴ᵣ Functor.OplaxMonoidal.η G ≫ (ρᵣ (m : M)).hom) =
      (a ⊙ₗ (m : M)) ⊴ᵣ Functor.OplaxMonoidal.η G ≫ (ρᵣ (a ⊙ₗ (m : M))).hom
    rw [MonoidalLeftAction.actionHomRight_comp, ← reassoc_of%
      (BimoduleAction.middleAssoc_naturality_right a (m : M) (Functor.OplaxMonoidal.η G)),
      BimoduleAction.triangle_right]

def OppositeTwist (F : C ⥤ Cᵒᵖᴹᵒᵖ) (M : Type u₂) : Type u₂ := Mᵒᵖ

instance (F : C ⥤ Cᵒᵖᴹᵒᵖ) : Category.{v₂} (OppositeTwist F M) := inferInstanceAs (Category Mᵒᵖ)

instance (F : C ⥤ Cᵒᵖᴹᵒᵖ) [Preadditive M] : Preadditive (OppositeTwist F M) :=
  inferInstanceAs (Preadditive Mᵒᵖ)

instance (F : C ⥤ Cᵒᵖᴹᵒᵖ) {k : Type w} [Semiring k] [Preadditive M] [Linear k M] :
    Linear k (OppositeTwist F M) where
  homModule A B := Equiv.module k (opEquiv A B)
  smul_comp _ _ _ r f g := Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ g.unop r f.unop)
  comp_smul _ _ _ f r g := Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ r g.unop f.unop)

instance (F : C ⥤ Cᵒᵖᴹᵒᵖ) [Abelian M] : Abelian (OppositeTwist F M) :=
  inferInstanceAs (Abelian Mᵒᵖ)

instance (F : C ⥤ Cᵒᵖᴹᵒᵖ) [F.Monoidal] : MonoidalRightAction C (OppositeTwist F M) :=
  letI := MonoidalLeftAction.oppositeLeftAction C M
  letI := MonoidalRightAction.monoidalOppositeRightAction Cᵒᵖ Mᵒᵖ
  actionOfMonoidalFunctorToEndofunctor (D := Mᵒᵖ) (F ⋙ MonoidalRightAction.curriedAction Cᵒᵖᴹᵒᵖ Mᵒᵖ)

end MonoidalCategory

section Separable

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (B : D) [MonObj B]

@[simps, instance_reducible]
def ModObj.tensorRight (X : D) [ModObj B X] (d : D) : ModObj B (X ⊗ d) where
  smul := (α_ B X d).inv ≫ γ[B, X] ▷ d
  one_smul := by
    change η[B] ▷ (X ⊗ d) ≫ (α_ B X d).inv ≫ γ[B, X] ▷ d = (λ_ (X ⊗ d)).hom
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      show η[B] ▷ X ≫ γ[B, X] = (λ_ X).hom from ModObj.one_smul_self B X, leftUnitor_tensor_hom]
  mul_smul := by
    change μ[B] ▷ (X ⊗ d) ≫ (α_ B X d).inv ≫ γ[B, X] ▷ d =
      (α_ B B (X ⊗ d)).hom ≫ B ◁ ((α_ B X d).inv ≫ γ[B, X] ▷ d) ≫ (α_ B X d).inv ≫ γ[B, X] ▷ d
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, show μ[B] ▷ X ≫ γ[B, X] =
      (α_ B B X).hom ≫ B ◁ γ[B, X] ≫ γ[B, X] from ModObj.mul_smul_self B X]
    monoidal

attribute [local aesop safe apply (rule_sets := [CategoryTheory])] Mod.hom_ext

@[instance_reducible]
def Mod.rightActionStruct : MonoidalRightActionStruct D (Mod D B) where
  actionObj N d := { X := N.X ⊗ d, mod := ModObj.tensorRight B N.X d }
  actionHomLeft {N N'} f d := Mod.Hom.mk' (f.hom ▷ d) (by
    change ((α_ B N.X d).inv ≫ γ[B, N.X] ▷ d) ≫ f.hom ▷ d =
      B ◁ (f.hom ▷ d) ≫ (α_ B N'.X d).inv ≫ γ[B, N'.X] ▷ d
    rw [Category.assoc, ← comp_whiskerRight, show γ[B, N.X] ≫ f.hom = B ◁ f.hom ≫ γ[B, N'.X] from
      IsModHom.smul_hom, comp_whiskerRight, associator_inv_naturality_middle_assoc])
  actionHomRight N _ _ g := Mod.Hom.mk' (N.X ◁ g) (by
    change ((α_ B N.X _).inv ≫ γ[B, N.X] ▷ _) ≫ N.X ◁ g =
      B ◁ (N.X ◁ g) ≫ (α_ B N.X _).inv ≫ γ[B, N.X] ▷ _
    rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]
    rfl)
  actionAssocIso N d d' :=
    { hom := Mod.Hom.mk' (α_ N.X d d').inv (by
        change ((α_ B N.X (d ⊗ d')).inv ≫ γ[B, N.X] ▷ (d ⊗ d')) ≫ (α_ N.X d d').inv =
          B ◁ (α_ N.X d d').inv ≫ (α_ B (N.X ⊗ d) d').inv ≫
            ((α_ B N.X d).inv ≫ γ[B, N.X] ▷ d) ▷ d'
        monoidal)
      inv := Mod.Hom.mk' (α_ N.X d d').hom (by
        change ((α_ B (N.X ⊗ d) d').inv ≫ ((α_ B N.X d).inv ≫ γ[B, N.X] ▷ d) ▷ d') ≫
          (α_ N.X d d').hom =
            B ◁ (α_ N.X d d').hom ≫ (α_ B N.X (d ⊗ d')).inv ≫ γ[B, N.X] ▷ (d ⊗ d')
        monoidal)
      hom_inv_id := Mod.hom_ext _ _ (α_ N.X d d').inv_hom_id
      inv_hom_id := Mod.hom_ext _ _ (α_ N.X d d').hom_inv_id }
  actionUnitIso N :=
    { hom := Mod.Hom.mk' (ρ_ N.X).hom (by
        change ((α_ B N.X (𝟙_ D)).inv ≫ γ[B, N.X] ▷ 𝟙_ D) ≫ (ρ_ N.X).hom =
          B ◁ (ρ_ N.X).hom ≫ γ[B, N.X]
        simp only [Category.assoc, rightUnitor_naturality, whiskerLeft_rightUnitor]
        rfl)
      inv := Mod.Hom.mk' (ρ_ N.X).inv (by
        change γ[B, N.X] ≫ (ρ_ N.X).inv =
          B ◁ (ρ_ N.X).inv ≫ (α_ B N.X (𝟙_ D)).inv ≫ γ[B, N.X] ▷ 𝟙_ D
        simp only [rightUnitor_inv_naturality, whiskerLeft_rightUnitor_inv, Category.assoc,
          Iso.hom_inv_id_assoc]
        rfl)
      hom_inv_id := Mod.hom_ext _ _ (ρ_ N.X).hom_inv_id
      inv_hom_id := Mod.hom_ext _ _ (ρ_ N.X).inv_hom_id }

instance Mod.rightAction : MonoidalRightAction D (Mod D B) where
  toMonoidalRightActionStruct := Mod.rightActionStruct B
  actionHom_def _ _ := rfl
  actionHomRight_id d N := Mod.hom_ext _ _ (whiskerLeft_id N.X d)
  id_actionHomLeft d N := Mod.hom_ext _ _ (id_whiskerRight N.X d)
  actionHom_comp {d d' d''} {N N' N''} f₁ f₂ g₁ g₂ := Mod.hom_ext _ _ (by
    change (f₁.hom ≫ f₂.hom) ▷ d ≫ N''.X ◁ (g₁ ≫ g₂) =
      (f₁.hom ▷ d ≫ N'.X ◁ g₁) ≫ f₂.hom ▷ d' ≫ N''.X ◁ g₂
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc])
  actionAssocIso_hom_naturality {N₁ N₂} {d₁ d₂ d₃ d₄} f g h := Mod.hom_ext _ _ (by
    change (f.hom ▷ (d₁ ⊗ d₃) ≫ N₂.X ◁ (g ⊗ₘ h)) ≫ (α_ N₂.X d₂ d₄).inv =
      (α_ N₁.X d₁ d₃).inv ≫ (f.hom ▷ d₁ ≫ N₂.X ◁ g) ▷ d₃ ≫ (N₂.X ⊗ d₂) ◁ h
    rw [MonoidalCategory.tensorHom_def]
    monoidal)
  actionUnitIso_hom_naturality f := Mod.hom_ext _ _ (rightUnitor_naturality f.hom).symm
  actionHomRight_whiskerRight {d' d''} f d N := Mod.hom_ext _ _ (by
    change N.X ◁ (f ▷ d) = (α_ N.X d' d).inv ≫ (N.X ◁ f) ▷ d ≫ (α_ N.X d'' d).hom
    monoidal)
  whiskerRight_actionHomLeft d {d' d''} f N := Mod.hom_ext _ _ (by
    change N.X ◁ (d ◁ f) = (α_ N.X d d').inv ≫ (N.X ⊗ d) ◁ f ≫ (α_ N.X d d'').hom
    monoidal)
  actionHom_associator d₁ d₂ d₃ N := Mod.hom_ext _ _ (by
    change N.X ◁ (α_ d₁ d₂ d₃).hom ≫ (α_ N.X d₁ (d₂ ⊗ d₃)).inv ≫ (α_ (N.X ⊗ d₁) d₂ d₃).inv =
      (α_ N.X (d₁ ⊗ d₂) d₃).inv ≫ (α_ N.X d₁ d₂).inv ▷ d₃
    monoidal)
  actionHom_leftUnitor d N := Mod.hom_ext _ _ (by
    change N.X ◁ (λ_ d).hom = (α_ N.X (𝟙_ D) d).inv ≫ (ρ_ N.X).hom ▷ d
    monoidal)
  actionHom_rightUnitor d N := Mod.hom_ext _ _ (by
    change N.X ◁ (ρ_ d).hom = (α_ N.X d (𝟙_ D)).inv ≫ (ρ_ (N.X ⊗ d)).hom
    monoidal)

def MonObj.IsSeparable : Prop :=
  ∃ s : B ⟶ B ⊗ B, s ≫ μ[B] = 𝟙 B ∧ B ◁ s ≫ (α_ B B B).inv ≫ μ[B] ▷ B = μ[B] ≫ s ∧
    s ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] = μ[B] ≫ s

variable (D) (M : Type u₂) [Category.{v₂} M]

def IsSeparableRightModuleCategory [MonoidalRightAction D M] : Prop :=
  ∃ (B : D) (_ : MonObj B), MonObj.IsSeparable B ∧
    ∃ (Φ : M ⥤ Mod D B) (_ : Φ.RightLinear D), Φ.IsEquivalence

def IsSeparableLeftModuleCategory [MonoidalLeftAction D M] : Prop :=
  letI := MonoidalRightAction.monoidalOppositeRightAction D M
  IsSeparableRightModuleCategory Dᴹᵒᵖ M

def IsSeparableBimoduleCategory (C : Type u₃) [Category.{v₃} C] [MonoidalCategory C]
    (D : Type u₄) [Category.{v₄} D] [MonoidalCategory D] (M : Type u₂) [Category.{v₂} M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] : Prop :=
  IsSeparableLeftModuleCategory C M ∧ IsSeparableRightModuleCategory D M

end Separable

set_option linter.checkUnivs false in
structure TCss (k : Type w) [Field k] [PerfectField k] where
  carrier : Type u
  [str : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear k carrier]
  isFiniteTensorCategory : IsFiniteTensorCategory k carrier
  isSemisimpleCategory : IsSemisimpleCategory carrier

attribute [instance] TCss.str TCss.abelian TCss.linear TCss.monoidal TCss.monoidalPreadditive
  TCss.monoidalLinear

structure TCss.Hom {k : Type w} [Field k] [PerfectField k] (A B : TCss.{w, v, u} k) where
  carrier : Type u
  [str : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [left : MonoidalLeftAction A.carrier carrier]
  [right : MonoidalRightAction B.carrier carrier]
  [bimodule : BimoduleAction A.carrier B.carrier carrier]
  isFiniteLeft : IsFiniteLeftModuleCategory k A.carrier carrier
  isFiniteRight : IsFiniteRightModuleCategory k B.carrier carrier
  isSeparable : IsSeparableBimoduleCategory A.carrier B.carrier carrier

attribute [instance] TCss.Hom.str TCss.Hom.abelian TCss.Hom.linear TCss.Hom.left TCss.Hom.right
  TCss.Hom.bimodule

set_option linter.checkUnivs false in
structure AlgStrongRex (k : Type w) [Field k] where
  carrier : RexCat.{w, v, u} k
  [monoidal : MonoidalCategory carrier]
  isTensorCategory : RexCat.IsTensorCategory k carrier

attribute [instance] AlgStrongRex.monoidal

structure AlgStrongRex.Hom {k : Type w} [Field k] (A B : AlgStrongRex.{w, v, u} k) where
  carrier : RexCat.{w, v, u} k
  [left : MonoidalLeftAction A.carrier carrier]
  [right : MonoidalRightAction B.carrier carrier]
  [bimodule : BimoduleAction A.carrier B.carrier carrier]
  isBilinear_left : RexCat.IsBilinear k (C := A.carrier) (D := carrier) (E := carrier)
    (MonoidalLeftAction.curriedAction A.carrier carrier)
  isBilinear_right : RexCat.IsBilinear k (C := B.carrier) (D := carrier) (E := carrier)
    (MonoidalRightAction.curriedAction B.carrier carrier)

attribute [instance] AlgStrongRex.Hom.left AlgStrongRex.Hom.right AlgStrongRex.Hom.bimodule

structure AlgStrongRex.Hom₂ {k : Type w} [Field k] {A B : AlgStrongRex.{w, v, u} k}
    (M N : A.Hom B) where
  functor : M.carrier ⥤ N.carrier
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [rightExact : Limits.PreservesFiniteColimits functor]
  [leftLinear : functor.LeftLinear A.carrier]
  [rightLinear : functor.RightLinear B.carrier]
  μ_middleAssoc (a : A.carrier) (m : M.carrier) (b : B.carrier) :
    μₗ functor a m ⊵ᵣ b ≫ μᵣ functor (a ⊙ₗ m) b ≫
        functor.map (BimoduleAction.middleAssoc a m b).hom =
      (BimoduleAction.middleAssoc (B := B.carrier) a (functor.obj m) b).hom ≫
        a ⊴ₗ μᵣ functor m b ≫ μₗ functor a (m ⊙ᵣ b)

end CategoryTheory
