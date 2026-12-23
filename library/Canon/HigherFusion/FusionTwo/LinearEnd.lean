import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ModificationLinear

/-!
# Linear module 2-functors

For linear module 2-categories, module modifications form vector spaces. The 2-category of
linear module 2-functors from a module 2-category to itself is the full sub-2-category of the
2-category of module 2-functors on those whose pseudofunctor is linear.

## Main definitions

* `HigherFusion.ModuleTwoFunctor.homPreadditive`, `HigherFusion.ModuleTwoFunctor.homLinear`: the
  vector spaces of module modifications.
* `HigherFusion.LinearModuleEnd.bicategory`: the 2-category `End_C(M)`, on the type
  `HigherFusion.LinearModuleEnd k A` of linear module endofunctors.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

namespace ModuleTwoFunctor

variable (k : Type w) [Field k] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)] [∀ a b : N, Preadditive (a ⟶ b)]
  [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N]
  {A : ModuleTwoCategory MC M} (B : ModuleTwoCategory MC N) [B.IsLinear k]

omit [LocallyLinear k N] in
include k in
/-- The action of zero. -/
theorem actHom₂_zero {c c' : C} {m m' : N} {f f' : c ⟶ c'} {g g' : m ⟶ m'} (η : f ⟶ f') :
    B.actHom₂ η (0 : g ⟶ g') = 0 := by
  simpa using ModuleTwoCategory.IsLinear.map₂_add_smul_right (k := k) (A := B) η
    (0 : g ⟶ g') 0 1

omit [LocallyLinear k N] in
include k in
/-- The action is additive in its second variable. -/
theorem actHom₂_add {c c' : C} {m m' : N} {f f' : c ⟶ c'} {g g' : m ⟶ m'} (η : f ⟶ f')
    (θ θ' : g ⟶ g') : B.actHom₂ η (θ + θ') = B.actHom₂ η θ + B.actHom₂ η θ' := by
  simpa using ModuleTwoCategory.IsLinear.map₂_add_smul_right (k := k) (A := B) η θ θ' 1

omit [LocallyLinear k N] in
/-- The action commutes with scalars in its second variable. -/
theorem actHom₂_smul {c c' : C} {m m' : N} {f f' : c ⟶ c'} {g g' : m ⟶ m'} (η : f ⟶ f')
    (θ : g ⟶ g') (r : k) : B.actHom₂ η (r • θ) = r • B.actHom₂ η θ := by
  simpa [actHom₂_zero k B η] using ModuleTwoCategory.IsLinear.map₂_add_smul_right (k := k)
    (A := B) η 0 θ r

variable {B} {F G : ModuleTwoFunctor A B} {θ θ' : F ⟶ G}

open Transformation (IsModuleModification)

/-- The zero module modification. -/
def zeroModification : θ ⟶ θ' :=
  ⟨⟨⟨fun _ => 0, naturality_zero k⟩⟩, fun c m => by
    change F.χApp c m ◁ 0 ≫ _ = _ ≫ B.actHom₂ (𝟙 (𝟙 c)) 0 ▷ _
    rw [actHom₂_zero k B, whiskerLeft_zero k, zero_whiskerRight k, Limits.zero_comp,
      Limits.comp_zero]⟩

/-- The sum of two module modifications. -/
def addModification (Γ Δ : θ ⟶ θ') : θ ⟶ θ' :=
  ⟨⟨⟨fun m => Γ.1.as.app m + Δ.1.as.app m, naturality_add k Γ.1 Δ.1⟩⟩, fun c m => by
    change F.χApp c m ◁ (_ + _) ≫ _ = _ ≫ B.actHom₂ (𝟙 (𝟙 c)) (_ + _) ▷ _
    rw [actHom₂_add k B, LocallyLinear.whiskerLeft_add (k := k),
      LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp, Preadditive.comp_add,
      Γ.2 c m, Δ.2 c m]⟩

/-- A multiple of a module modification. -/
def smulModification (r : k) (Γ : θ ⟶ θ') : θ ⟶ θ' :=
  ⟨⟨⟨fun m => r • Γ.1.as.app m, naturality_smul k r Γ.1⟩⟩, fun c m => by
    change F.χApp c m ◁ (r • _) ≫ _ = _ ≫ B.actHom₂ (𝟙 (𝟙 c)) (r • _) ▷ _
    rw [actHom₂_smul k B, LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, Γ.2 c m]⟩

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : N, Preadditive (a ⟶ b)] in
/-- Module modifications with equal components are equal. -/
theorem modification_ext {Γ Δ : θ ⟶ θ'} (h : ∀ m, Γ.1.as.app m = Δ.1.as.app m) : Γ = Δ :=
  Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext h)

/-- The abelian group of module modifications between two module transformations. -/
@[instance_reducible]
def modificationGroup : AddCommGroup (θ ⟶ θ') :=
  letI : Zero (θ ⟶ θ') := ⟨zeroModification k⟩
  letI : Add (θ ⟶ θ') := ⟨addModification k⟩
  letI : Neg (θ ⟶ θ') := ⟨smulModification k (-1)⟩
  { add_assoc := fun _ _ _ => modification_ext fun _ => add_assoc _ _ _
    zero_add := fun _ => modification_ext fun _ => zero_add _
    add_zero := fun _ => modification_ext fun _ => add_zero _
    add_comm := fun _ _ => modification_ext fun _ => add_comm _ _
    neg_add_cancel := fun Γ => modification_ext fun m => by
      change (-1 : k) • Γ.1.as.app m + Γ.1.as.app m = 0
      simp
    nsmul := nsmulRec
    zsmul := zsmulRec }

variable (A B)

/-- The categories of module transformations and module modifications of a linear module
2-category are preadditive. -/
@[instance_reducible]
def homPreadditive (F G : ModuleTwoFunctor A B) : Preadditive (F ⟶ G) where
  homGroup _ _ := modificationGroup k
  add_comp _ _ _ _ _ _ := modification_ext fun _ => Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := modification_ext fun _ => Preadditive.comp_add _ _ _ _ _ _

/-- The categories of module transformations and module modifications of a linear module
2-category are linear. -/
@[instance_reducible]
def homLinear (F G : ModuleTwoFunctor A B) :
    letI := homPreadditive k A B F G
    Linear k (F ⟶ G) :=
  letI := homPreadditive k A B F G
  { homModule := fun _ _ =>
      { smul := smulModification k
        one_smul := fun _ => modification_ext fun _ => one_smul k _
        mul_smul := fun _ _ _ => modification_ext fun _ => mul_smul _ _ _
        smul_zero := fun _ => modification_ext fun _ => smul_zero _
        smul_add := fun _ _ _ => modification_ext fun _ => smul_add _ _ _
        add_smul := fun _ _ _ => modification_ext fun _ => add_smul _ _ _
        zero_smul := fun _ => modification_ext fun _ => zero_smul k _ }
    smul_comp := fun _ _ _ _ _ _ => modification_ext fun _ => Linear.smul_comp _ _ _ _ _ _
    comp_smul := fun _ _ _ _ _ _ => modification_ext fun _ => Linear.comp_smul _ _ _ _ _ _ }

end ModuleTwoFunctor

section End

variable (k : Type w) [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)]

/-- The objects of the 2-category `End_C(M)`: linear module 2-functors from `M` to itself. -/
def LinearModuleEnd (A : ModuleTwoCategory MC M) :=
  InducedBicategory (ModuleTwoFunctor A A)
    fun F : {F : ModuleTwoFunctor A A // F.toPseudofunctor.IsLinear k} => F.1

/-- The 2-category `End_C(M)` of a module 2-category `M` over `C`: linear module 2-functors from
`M` to itself, all module transformations between them and all module modifications.

See more: Décoppet, Finite semisimple module 2-categories, §2.1
Convention: 2-functors between linear 2-categories are linear on 2-morphisms. -/
instance LinearModuleEnd.bicategory (A : ModuleTwoCategory MC M) :
    Bicategory (LinearModuleEnd k A) :=
  InducedBicategory.bicategory

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k M]
  (A : ModuleTwoCategory MC M) [A.IsLinear k]

/-- The categories of 1-morphisms of `End_C(M)` are preadditive. -/
instance LinearModuleEnd.homPreadditive (F G : LinearModuleEnd k A) : Preadditive (F ⟶ G) :=
  letI : Preadditive (F.1 ⟶ G.1) := ModuleTwoFunctor.homPreadditive k A A F.1 G.1
  { homGroup := fun _ _ =>
      Equiv.addCommGroup (β := _ ⟶ _) ⟨fun x => x.hom, fun y => ⟨y⟩, fun _ => rfl, fun _ => rfl⟩
    add_comp := fun _ _ _ _ _ _ => InducedBicategory.hom₂_ext (Preadditive.add_comp _ _ _ _ _ _)
    comp_add := fun _ _ _ _ _ _ => InducedBicategory.hom₂_ext (Preadditive.comp_add _ _ _ _ _ _) }

/-- The categories of 1-morphisms of `End_C(M)` are linear. -/
instance LinearModuleEnd.homLinear (F G : LinearModuleEnd k A) : Linear k (F ⟶ G) :=
  letI : Preadditive (F.1 ⟶ G.1) := ModuleTwoFunctor.homPreadditive k A A F.1 G.1
  letI : Linear k (F.1 ⟶ G.1) := ModuleTwoFunctor.homLinear k A A F.1 G.1
  { homModule := fun _ _ =>
      { smul := fun r x => ⟨r • x.hom⟩
        one_smul := fun _ => InducedBicategory.hom₂_ext (one_smul k _)
        mul_smul := fun _ _ _ => InducedBicategory.hom₂_ext (mul_smul _ _ _)
        smul_zero := fun _ => InducedBicategory.hom₂_ext (smul_zero _)
        smul_add := fun _ _ _ => InducedBicategory.hom₂_ext (smul_add _ _ _)
        add_smul := fun _ _ _ => InducedBicategory.hom₂_ext (add_smul _ _ _)
        zero_smul := fun _ => InducedBicategory.hom₂_ext (zero_smul k _) }
    smul_comp := fun _ _ _ _ _ _ => InducedBicategory.hom₂_ext (Linear.smul_comp _ _ _ _ _ _)
    comp_smul := fun _ _ _ _ _ _ => InducedBicategory.hom₂_ext (Linear.comp_smul _ _ _ _ _ _) }

end End

end HigherFusion
