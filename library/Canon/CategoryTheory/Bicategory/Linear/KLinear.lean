import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory.Bicategory

namespace CategoryTheory

variable (k : Type w) [CommRing k]

section LinearFunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

class Pseudofunctor.IsLinear (F : Pseudofunctor A B) : Prop where
  additive : ∀ a b : A, (F.mapFunctor a b).Additive
  linear : ∀ a b : A, Functor.Linear k (F.mapFunctor a b)

variable (A B) in
open Pseudofunctor.StrongTrans in
def LinearPseudofunctor :=
  Bicategory.InducedBicategory (Pseudofunctor A B)
    fun F : {F : Pseudofunctor A B // F.IsLinear k} => F.1

variable (A B) in
open Pseudofunctor.StrongTrans in
instance : Bicategory (LinearPseudofunctor k A B) := by
  unfold LinearPseudofunctor; infer_instance

end LinearFunctor

namespace Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

variable (B) in
abbrev HomRel₂ := ∀ ⦃a b : B⦄, HomRel (a ⟶ b)

class Congruence (r : HomRel₂ B) : Prop where
  congruence : ∀ a b : B, CategoryTheory.Congruence (@r a b)
  whiskerLeft : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h}, r η θ → r (f ◁ η) (f ◁ θ)
  whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} {η θ : f ⟶ g} (h : b ⟶ c), r η θ → r (η ▷ h) (θ ▷ h)

inductive CongruenceClosure (r : HomRel₂ B) : HomRel₂ B
  | of {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g} : r η θ → CongruenceClosure r η θ
  | refl {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : CongruenceClosure r η η
  | symm {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g} :
      CongruenceClosure r η θ → CongruenceClosure r θ η
  | trans {a b : B} {f g : a ⟶ b} {η θ ζ : f ⟶ g} :
      CongruenceClosure r η θ → CongruenceClosure r θ ζ → CongruenceClosure r η ζ
  | comp_left {a b : B} {f g h : a ⟶ b} (ζ : f ⟶ g) {η θ : g ⟶ h} :
      CongruenceClosure r η θ → CongruenceClosure r (ζ ≫ η) (ζ ≫ θ)
  | comp_right {a b : B} {f g h : a ⟶ b} {η θ : f ⟶ g} (ζ : g ⟶ h) :
      CongruenceClosure r η θ → CongruenceClosure r (η ≫ ζ) (θ ≫ ζ)
  | whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h} :
      CongruenceClosure r η θ → CongruenceClosure r (f ◁ η) (f ◁ θ)
  | whiskerRight {a b c : B} {f g : a ⟶ b} {η θ : f ⟶ g} (h : b ⟶ c) :
      CongruenceClosure r η θ → CongruenceClosure r (η ▷ h) (θ ▷ h)

structure Quotient (r : HomRel₂ B) where
  as : B

namespace Quotient

variable (r : HomRel₂ B)

instance : CategoryStruct (Quotient r) where
  Hom a b := CategoryTheory.Quotient (@CongruenceClosure B _ r a.as b.as)
  id a := ⟨𝟙 a.as⟩
  comp f g := ⟨f.as ≫ g.as⟩

instance : Bicategory (Quotient r) where
  homCategory _ _ := CategoryTheory.Quotient.category _
  whiskerLeft {_ _ _} f {_ _} η := (CategoryTheory.Quotient.lift _
    (precomp _ f.as ⋙ CategoryTheory.Quotient.functor _)
    (by intro _ _ _ _ h; exact CategoryTheory.Quotient.sound _ (.whiskerLeft f.as h))).map η
  whiskerRight {_ _ _} {_ _} η h := (CategoryTheory.Quotient.lift _
    (postcomp _ h.as ⋙ CategoryTheory.Quotient.functor _)
    (by intro _ _ _ _ h'; exact CategoryTheory.Quotient.sound _ (.whiskerRight h.as h'))).map η
  associator f g h := (CategoryTheory.Quotient.functor _).mapIso (α_ f.as g.as h.as)
  leftUnitor f := (CategoryTheory.Quotient.functor _).mapIso (λ_ f.as)
  rightUnitor f := (CategoryTheory.Quotient.functor _).mapIso (ρ_ f.as)
  whiskerLeft_id := by intros; exact congrArg (Quot.mk _) (by exact whiskerLeft_id _ _)
  whiskerLeft_comp := by
    intro _ _ _ _ _ _ _ η θ; rcases η with ⟨η⟩; rcases θ with ⟨θ⟩
    exact congrArg (Quot.mk _) (by exact whiskerLeft_comp _ _ _)
  id_whiskerLeft := by
    intro _ _ _ _ η; rcases η with ⟨η⟩
    exact congrArg (Quot.mk _) (by exact id_whiskerLeft _)
  comp_whiskerLeft := by
    intro _ _ _ _ _ _ _ _ η; rcases η with ⟨η⟩
    exact congrArg (Quot.mk _) (by exact comp_whiskerLeft _ _ _)
  id_whiskerRight := by intros; exact congrArg (Quot.mk _) (by exact id_whiskerRight _ _)
  comp_whiskerRight := by
    intro _ _ _ _ _ _ η θ _; rcases η with ⟨η⟩; rcases θ with ⟨θ⟩
    exact congrArg (Quot.mk _) (by exact comp_whiskerRight _ _ _)
  whiskerRight_id := by
    intro _ _ _ _ η; rcases η with ⟨η⟩
    exact congrArg (Quot.mk _) (by exact whiskerRight_id _)
  whiskerRight_comp := by
    intro _ _ _ _ _ _ η _ _; rcases η with ⟨η⟩
    exact congrArg (Quot.mk _) (by exact whiskerRight_comp _ _ _)
  whisker_assoc := by
    intro _ _ _ _ _ _ _ η _; rcases η with ⟨η⟩
    exact congrArg (Quot.mk _) (by exact whisker_assoc _ _ _)
  whisker_exchange := by
    intro _ _ _ _ _ _ _ η θ; rcases η with ⟨η⟩; rcases θ with ⟨θ⟩
    exact congrArg (Quot.mk _) (by exact whisker_exchange _ _)
  pentagon := by intros; exact congrArg (Quot.mk _) (by exact pentagon _ _ _ _)
  triangle := by intros; exact congrArg (Quot.mk _) (by exact triangle _ _)

def functor : Pseudofunctor B (Quotient r) where
  obj a := ⟨a⟩
  map f := ⟨f⟩
  map₂ η := (CategoryTheory.Quotient.functor _).map η
  map₂_id := by intros; rfl
  map₂_comp := by intros; rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by
    intro _ _ _ f _ _ η
    exact congrArg (Quot.mk _) (show f ◁ η = 𝟙 _ ≫ f ◁ η ≫ 𝟙 _ by simp)
  map₂_whisker_right := by
    intro _ _ _ _ _ η h
    exact congrArg (Quot.mk _) (show η ▷ h = 𝟙 _ ≫ η ▷ h ≫ 𝟙 _ by simp)
  map₂_associator := by
    intro _ _ _ _ f g h
    exact congrArg (Quot.mk _) (show (α_ f g h).hom =
      𝟙 _ ≫ 𝟙 (f ≫ g) ▷ h ≫ (α_ f g h).hom ≫ f ◁ 𝟙 (g ≫ h) ≫ 𝟙 _ by simp)
  map₂_left_unitor := by
    intro _ _ f
    exact congrArg (Quot.mk _) (show (λ_ f).hom = 𝟙 _ ≫ 𝟙 (𝟙 _) ▷ f ≫ (λ_ f).hom by simp)
  map₂_right_unitor := by
    intro _ _ f
    exact congrArg (Quot.mk _) (show (ρ_ f).hom = 𝟙 _ ≫ f ◁ 𝟙 (𝟙 _) ≫ (ρ_ f).hom by simp)

def lift {C : Type u₂} [Bicategory.{w₂, v₂} C] (R : Pseudofunctor B C)
    (h : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄ (η θ : f ⟶ g), r η θ → R.map₂ η = R.map₂ θ) :
    Pseudofunctor (Quotient r) C where
  obj a := R.obj a.as
  map f := R.map f.as
  map₂ {a b _ _} η := (CategoryTheory.Quotient.lift (@CongruenceClosure B _ r a.as b.as)
      (R.mapFunctor a.as b.as) (by
    have key : ∀ {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g},
        CongruenceClosure r η θ → R.map₂ η = R.map₂ θ := by
      intro _ _ _ _ _ _ hr
      induction hr with
      | of hr => exact h _ _ hr
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | comp_left ζ _ ih => rw [R.map₂_comp, R.map₂_comp, ih]
      | comp_right ζ _ ih => rw [R.map₂_comp, R.map₂_comp, ih]
      | whiskerLeft f _ ih => rw [R.map₂_whisker_left, R.map₂_whisker_left, ih]
      | whiskerRight g _ ih => rw [R.map₂_whisker_right, R.map₂_whisker_right, ih]
    exact fun _ _ _ _ hr => key hr)).map η
  map₂_id _ := R.map₂_id _
  map₂_comp := by
    intro _ _ _ _ _ η θ; rcases η with ⟨η⟩; rcases θ with ⟨θ⟩
    exact R.map₂_comp η θ
  mapId a := R.mapId a.as
  mapComp f g := R.mapComp f.as g.as
  map₂_whisker_left := by
    intro _ _ _ f _ _ η; rcases η with ⟨η⟩
    exact R.map₂_whisker_left f.as η
  map₂_whisker_right := by
    intro _ _ _ _ _ η h; rcases η with ⟨η⟩
    exact R.map₂_whisker_right η h.as
  map₂_associator f g h := R.map₂_associator f.as g.as h.as
  map₂_left_unitor f := R.map₂_left_unitor f.as
  map₂_right_unitor f := R.map₂_right_unitor f.as

end Quotient

section Ideal

variable [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

inductive IdealSpan (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g)) :
    ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, (f ⟶ g) → Prop
  | of {a b : B} {f g : a ⟶ b} {η : f ⟶ g} : η ∈ @S a b f g → IdealSpan S η
  | zero {a b : B} {f g : a ⟶ b} : IdealSpan S (0 : f ⟶ g)
  | add {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g} :
      IdealSpan S η → IdealSpan S θ → IdealSpan S (η + θ)
  | smul {a b : B} {f g : a ⟶ b} (c : k) {η : f ⟶ g} : IdealSpan S η → IdealSpan S (c • η)
  | comp_left {a b : B} {f g h : a ⟶ b} (ζ : f ⟶ g) {η : g ⟶ h} :
      IdealSpan S η → IdealSpan S (ζ ≫ η)
  | comp_right {a b : B} {f g h : a ⟶ b} {η : f ⟶ g} (ζ : g ⟶ h) :
      IdealSpan S η → IdealSpan S (η ≫ ζ)
  | whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η : g ⟶ h} :
      IdealSpan S η → IdealSpan S (f ◁ η)
  | whiskerRight {a b c : B} {f g : a ⟶ b} {η : f ⟶ g} (h : b ⟶ c) :
      IdealSpan S η → IdealSpan S (η ▷ h)

def idealRel (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g)) : HomRel₂ B :=
  fun _ _ _ _ η θ => IdealSpan k S (η - θ)

variable (B) in
abbrev LinearQuotient (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g)) : Type u₁ :=
  Quotient (idealRel k S)

variable [BicategoryLinear k B] (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g))

instance LinearQuotient.preadditive (a b : LinearQuotient k B S) : Preadditive (a ⟶ b) :=
  letI : CategoryTheory.Congruence (@CongruenceClosure B _ (idealRel k S) a.as b.as) :=
    { equivalence := ⟨.refl, .symm, .trans⟩
      comp_left := fun ζ _ _ h => .comp_left ζ h
      comp_right := fun ζ h => .comp_right ζ h }
  CategoryTheory.Quotient.preadditive _ (fun _ _ f₁ f₂ g₁ g₂ h₁ h₂ => by
    have key : ∀ {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g},
        CongruenceClosure (idealRel k S) η θ → IdealSpan k S (η - θ) := by
      intro _ _ _ _ η θ h
      induction h with
      | of h => exact h
      | refl => rw [sub_self]; exact .zero
      | symm _ ih => rw [← neg_sub, ← neg_one_smul k]; exact .smul _ ih
      | trans _ _ ih₁ ih₂ => rw [← sub_add_sub_cancel]; exact .add ih₁ ih₂
      | comp_left ζ _ ih => rw [← Preadditive.comp_sub]; exact .comp_left ζ ih
      | comp_right ζ _ ih => rw [← Preadditive.sub_comp]; exact .comp_right ζ ih
      | @whiskerLeft _ _ _ f _ _ η θ _ ih =>
        have e : f ◁ (η - θ) = f ◁ η - f ◁ θ :=
          map_sub (AddMonoidHom.mk' (f ◁ ·) (BicategoryLinear.whiskerLeft_add (k := k) f)) η θ
        rw [← e]; exact .whiskerLeft f ih
      | @whiskerRight _ _ _ _ _ η θ g _ ih =>
        have e : (η - θ) ▷ g = η ▷ g - θ ▷ g :=
          map_sub (AddMonoidHom.mk' (· ▷ g)
            (fun x y => BicategoryLinear.add_whiskerRight (k := k) x y g)) η θ
        rw [← e]; exact .whiskerRight g ih
    refine .of (show IdealSpan k S (f₁ + g₁ - (f₂ + g₂)) from ?_)
    rw [add_sub_add_comm]; exact .add (key h₁) (key h₂))

instance LinearQuotient.linear (a b : LinearQuotient k B S) : Linear k (a ⟶ b) :=
  letI : CategoryTheory.Congruence (@CongruenceClosure B _ (idealRel k S) a.as b.as) :=
    { equivalence := ⟨.refl, .symm, .trans⟩
      comp_left := fun ζ _ _ h => .comp_left ζ h
      comp_right := fun ζ h => .comp_right ζ h }
  letI : Preadditive (CategoryTheory.Quotient (@CongruenceClosure B _ (idealRel k S) a.as b.as)) :=
    LinearQuotient.preadditive k S a b
  letI : (CategoryTheory.Quotient.functor
      (@CongruenceClosure B _ (idealRel k S) a.as b.as)).Additive := ⟨rfl⟩
  CategoryTheory.Quotient.linear k _ (fun t _ _ f₁ f₂ h => by
    have key : ∀ {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g}, CongruenceClosure (idealRel k S) η θ →
        CongruenceClosure (idealRel k S) (t • η) (t • θ) := by
      intro _ _ _ _ _ _ h
      induction h with
      | of h =>
        refine .of (show IdealSpan k S (t • _ - t • _) from ?_)
        rw [← smul_sub]; exact .smul t h
      | refl => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
      | comp_left ζ _ ih => rw [← Linear.comp_smul, ← Linear.comp_smul]; exact .comp_left ζ ih
      | comp_right ζ _ ih => rw [← Linear.smul_comp, ← Linear.smul_comp]; exact .comp_right ζ ih
      | whiskerLeft f _ ih =>
        rw [← BicategoryLinear.whiskerLeft_smul, ← BicategoryLinear.whiskerLeft_smul]
        exact .whiskerLeft f ih
      | whiskerRight g _ ih =>
        rw [← BicategoryLinear.smul_whiskerRight, ← BicategoryLinear.smul_whiskerRight]
        exact .whiskerRight g ih
    exact key h)

end Ideal

structure IsCokernel {a a' c : B} (b : a ⟶ a') (π : a' ⟶ c) : Prop where
  full : ∀ d : B, (precomp d π).Full
  faithful : ∀ d : B, (precomp d π).Faithful
  essImage_iff : ∀ {d : B} (g : a' ⟶ d), (precomp d π).essImage g ↔ Limits.IsZero (b ≫ g)

def IsKernel {a a' K : B} (b : a ⟶ a') (ι : K ⟶ a) : Prop :=
  IsCokernel (B := Bᵒᵖ) b.op ι.op

variable (B) in
class HasCokernels : Prop where
  exists_isCokernel : ∀ {a a' : B} (b : a ⟶ a'), ∃ (c : B) (π : a' ⟶ c), IsCokernel b π

variable (B) in
class HasKernels : Prop where
  exists_isKernel : ∀ {a a' : B} (b : a ⟶ a'), ∃ (K : B) (ι : K ⟶ a), IsKernel b ι

def IsThick {a a' : B} (b : a ⟶ a') : Prop :=
  ∃ (c : B) (π : a' ⟶ c), IsCokernel b π ∧ IsKernel π b

end Bicategory

end CategoryTheory
