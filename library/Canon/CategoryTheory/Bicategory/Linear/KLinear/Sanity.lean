import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Canon.Lemmas.Bicategory.SmallLinearExamples
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

universe w w' v u u' w₂ v₂

open CategoryTheory CategoryTheory.Bicategory Opposite

attribute [local instance] CategoryTheory.Bicategory.Congruence.congruence

namespace CategoryTheory

section Linear

variable (k : Type w) [CommRing k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

theorem Pseudofunctor.IsLinear.map₂_smul {C : Type u'} [Bicategory.{w₂, v₂} C]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] (F : Pseudofunctor B C)
    [F.IsLinear k] {a b : B} {f g : a ⟶ b} (t : k) (η : f ⟶ g) :
    F.map₂ (t • η) = t • F.map₂ η := by
  have := Pseudofunctor.IsLinear.linear (k := k) (F := F) a b
  exact (F.mapFunctor a b).map_smul t η

theorem Pseudofunctor.isLinear_id : (Pseudofunctor.id B).IsLinear k :=
  ⟨fun _ _ => ⟨rfl⟩, fun _ _ => ⟨fun _ _ => rfl⟩⟩

/-- Linear pseudofunctors are closed under composition. -/
theorem Pseudofunctor.isLinear_comp {C : Type u'} [Bicategory.{w₂, v₂} C]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {D : Type*} [Bicategory D]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] (F : Pseudofunctor B C)
    (G : Pseudofunctor C D) [F.IsLinear k] [G.IsLinear k] : (F.comp G).IsLinear k where
  additive a b := ⟨fun {f g η θ} => by
    have := IsLinear.additive (k := k) (F := F) a b
    have := IsLinear.additive (k := k) (F := G) (F.obj a) (F.obj b)
    exact (congrArg G.map₂ ((F.mapFunctor a b).map_add (f := η) (g := θ))).trans
      (G.mapFunctor (F.obj a) (F.obj b)).map_add⟩
  linear a b := ⟨fun η t =>
    (congrArg G.map₂ (IsLinear.map₂_smul k F t η)).trans (IsLinear.map₂_smul k G t _)⟩

theorem LinearPseudofunctor.nonempty : Nonempty (LinearPseudofunctor k B B) :=
  ⟨(⟨Pseudofunctor.id B, Pseudofunctor.isLinear_id k⟩ :
    {F : Pseudofunctor B B // F.IsLinear k})⟩

theorem LinearPseudofunctor.isLinear (F : LinearPseudofunctor k B B) :
    (show {F : Pseudofunctor B B // F.IsLinear k} from F).1.IsLinear k :=
  (show {F : Pseudofunctor B B // F.IsLinear k} from F).2

theorem Bicategory.idealRel_congruence [BicategoryLinear k B]
    (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g)) : Bicategory.Congruence (idealRel k S) where
  congruence _ _ :=
    { equivalence :=
        { refl := fun η => by
            show IdealSpan k S (η - η)
            rw [sub_self]; exact .zero
          symm := fun {η θ} h => by
            show IdealSpan k S (θ - η)
            rw [← neg_sub, ← neg_one_smul k (η - θ)]; exact .smul _ h
          trans := fun {η θ ζ} h₁ h₂ => by
            show IdealSpan k S (η - ζ)
            rw [show η - ζ = (η - θ) + (θ - ζ) by abel]; exact .add h₁ h₂ }
      comp_left := fun {_ _ _} ζ {η θ} h => by
        show IdealSpan k S (ζ ≫ η - ζ ≫ θ)
        rw [← Preadditive.comp_sub]; exact .comp_left ζ h
      comp_right := fun {_ _ _} {η θ} ζ h => by
        show IdealSpan k S (η ≫ ζ - θ ≫ ζ)
        rw [← Preadditive.sub_comp]; exact .comp_right ζ h }
  whiskerLeft := by
    intro _ _ _ f _ _ η θ h
    show IdealSpan k S (f ◁ η - f ◁ θ)
    have e : f ◁ (η - θ) = f ◁ η - f ◁ θ :=
      map_sub (AddMonoidHom.mk' (f ◁ ·) (BicategoryLinear.whiskerLeft_add (k := k) f)) η θ
    rw [← e]; exact .whiskerLeft f h
  whiskerRight := by
    intro _ _ _ _ _ η θ g h
    show IdealSpan k S (η ▷ g - θ ▷ g)
    have e : (η - θ) ▷ g = η ▷ g - θ ▷ g :=
      map_sub (AddMonoidHom.mk' (· ▷ g)
        (fun x y => BicategoryLinear.add_whiskerRight (k := k) x y g)) η θ
    rw [← e]; exact .whiskerRight g h

theorem Bicategory.IdealSpan.eq_zero_of_empty [BicategoryLinear k B] {a b : B} {f g : a ⟶ b}
    {x : f ⟶ g} (hx : IdealSpan k (fun _ _ _ _ => ∅) x) : x = 0 := by
  induction hx with
  | of h => simp at h
  | zero => rfl
  | add _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
  | smul t _ ih => rw [ih, smul_zero]
  | comp_left ζ _ ih => rw [ih, Limits.comp_zero]
  | comp_right ζ _ ih => rw [ih, Limits.zero_comp]
  | whiskerLeft f _ ih =>
    rw [ih]
    exact map_zero (AddMonoidHom.mk' (f ◁ ·) (BicategoryLinear.whiskerLeft_add (k := k) f))
  | whiskerRight h _ ih =>
    rw [ih]
    exact map_zero (AddMonoidHom.mk' (· ▷ h)
      (fun x y => BicategoryLinear.add_whiskerRight (k := k) x y h))

theorem Bicategory.idealRel_empty [BicategoryLinear k B] {a b : B} {f g : a ⟶ b}
    (η θ : f ⟶ g) : idealRel k (fun _ _ _ _ => ∅) η θ ↔ η = θ :=
  ⟨fun h => sub_eq_zero.mp (IdealSpan.eq_zero_of_empty k h), fun h => by
    subst h; show IdealSpan k _ (η - η); rw [sub_self]; exact .zero⟩

theorem Bicategory.idealRel_add_smul_whiskerLeft (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g))
    {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {s : g ⟶ h} (hs : s ∈ @S b c g h) (t : k)
    (η : f ≫ g ⟶ f ≫ h) : idealRel k S (η + t • (f ◁ s)) η := by
  show IdealSpan k S (η + t • (f ◁ s) - η)
  rw [show η + t • (f ◁ s) - η = t • (f ◁ s) by abel]
  exact .smul t (.whiskerLeft f (.of hs))

end Linear

namespace Bicategory

variable {B : Type u} [Bicategory.{w', v} B]

theorem Congruence.juxtaposition {r : HomRel₂ B} [Bicategory.Congruence r] {a b c : B}
    {f g : a ⟶ b} {f' g' : b ⟶ c} {η η' : f ⟶ g} {θ θ' : f' ⟶ g'} (hη : r η η')
    (hθ : r θ θ') : r (η ▷ f' ≫ g ◁ θ) (η' ▷ f' ≫ g ◁ θ') :=
  CategoryTheory.Congruence.equivalence.trans
    (HomRel.comp_right _ (Bicategory.Congruence.whiskerRight f' hη))
    (HomRel.comp_left _ (Bicategory.Congruence.whiskerLeft g hθ))

theorem Congruence.ofPseudofunctor {C : Type u'} [Bicategory.{w₂, v₂} C]
    (F : Pseudofunctor B C) :
    Bicategory.Congruence (fun _ _ _ _ η θ => F.map₂ η = F.map₂ θ : HomRel₂ B) where
  congruence a b := inferInstanceAs (CategoryTheory.Congruence (F.mapFunctor a b).homRel)
  whiskerLeft := by
    intro _ _ _ f _ _ η θ h
    simp only [Pseudofunctor.map₂_whisker_left] at h ⊢; rw [h]
  whiskerRight := by
    intro _ _ _ _ _ η θ g h
    simp only [Pseudofunctor.map₂_whisker_right] at h ⊢; rw [h]

theorem eqRel_congruence : Bicategory.Congruence (fun _ _ _ _ η θ => η = θ : HomRel₂ B) where
  congruence _ _ :=
    { equivalence := ⟨Eq.refl, Eq.symm, Eq.trans⟩
      comp_left := fun {_ _ _} ζ {_ _} h => congrArg (ζ ≫ ·) h
      comp_right := fun {_ _ _} {_ _} ζ h => congrArg (· ≫ ζ) h }
  whiskerLeft := fun {_ _ _} f {_ _ _ _} h => congrArg (f ◁ ·) h
  whiskerRight := fun {_ _ _ _ _ _ _} g h => congrArg (· ▷ g) h

theorem CongruenceClosure.congruence (r : HomRel₂ B) :
    Bicategory.Congruence (CongruenceClosure r) where
  congruence _ _ :=
    { equivalence := ⟨CongruenceClosure.refl, CongruenceClosure.symm, CongruenceClosure.trans⟩
      comp_left := fun {_ _ _} ζ {_ _} h => CongruenceClosure.comp_left ζ h
      comp_right := fun {_ _ _} {_ _} ζ h => CongruenceClosure.comp_right ζ h }
  whiskerLeft := fun {_ _ _} f {_ _ _ _} h => CongruenceClosure.whiskerLeft f h
  whiskerRight := fun {_ _ _ _ _ _ _} g h => CongruenceClosure.whiskerRight g h

theorem CongruenceClosure.le {r s : HomRel₂ B} [Bicategory.Congruence s]
    (h : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄ (η θ : f ⟶ g), r η θ → s η θ) {a b : B} {f g : a ⟶ b}
    {η θ : f ⟶ g} (hr : CongruenceClosure r η θ) : s η θ := by
  induction hr with
  | of h' => exact h _ _ h'
  | refl η => exact CategoryTheory.Congruence.equivalence.refl η
  | symm _ ih => exact CategoryTheory.Congruence.equivalence.symm ih
  | trans _ _ ih₁ ih₂ => exact CategoryTheory.Congruence.equivalence.trans ih₁ ih₂
  | comp_left ζ _ ih => exact HomRel.comp_left ζ ih
  | comp_right ζ _ ih => exact HomRel.comp_right ζ ih
  | whiskerLeft f _ ih => exact Bicategory.Congruence.whiskerLeft f ih
  | whiskerRight g _ ih => exact Bicategory.Congruence.whiskerRight g ih

theorem CongruenceClosure.empty_iff {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g) :
    CongruenceClosure (fun _ _ _ _ _ _ => False : HomRel₂ B) η θ ↔ η = θ := by
  have := eqRel_congruence (B := B)
  exact ⟨fun h => CongruenceClosure.le (s := fun _ _ _ _ η θ => η = θ)
    (fun _ _ _ _ _ _ h => h.elim) h, fun h => h ▸ CongruenceClosure.refl η⟩

theorem Quotient.functor_map₂_eq_iff {r : HomRel₂ B} [Bicategory.Congruence r] {a b : B}
    {f g : a ⟶ b} (η θ : f ⟶ g) :
    (Quotient.functor r).map₂ η = (Quotient.functor r).map₂ θ ↔ r η θ := by
  have := CongruenceClosure.congruence r
  exact (CategoryTheory.Quotient.functor_map_eq_iff _ η θ).trans
    ⟨fun h => CongruenceClosure.le (fun _ _ _ _ _ _ h => h) h, CongruenceClosure.of⟩

theorem Quotient.functor_comp_lift_map₂ {C : Type u'} [Bicategory.{w₂, v₂} C] (r : HomRel₂ B)
    (R : Pseudofunctor B C)
    (h : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄ (η θ : f ⟶ g), r η θ → R.map₂ η = R.map₂ θ) {a b : B}
    {f g : a ⟶ b} (η : f ⟶ g) :
    ((Quotient.functor r).comp (Quotient.lift r R h)).map₂ η = R.map₂ η :=
  rfl

abbrev totalRel : HomRel₂ B := fun _ _ _ _ _ _ => True

theorem Quotient.functor_map₂_total {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (Quotient.functor (totalRel (B := B))).map₂ η =
      (Quotient.functor (totalRel (B := B))).map₂ θ :=
  CategoryTheory.Quotient.sound _ (CongruenceClosure.of (r := totalRel) trivial)

theorem IsCokernel.isZero_comp {a a' c : B} {b : a ⟶ a'} {π : a' ⟶ c} (h : IsCokernel b π) :
    Limits.IsZero (b ≫ π) :=
  (h.essImage_iff π).mp ⟨𝟙 c, ⟨ρ_ π⟩⟩

theorem IsKernel.whiskerRight_injective {a a' K d : B} {b : a ⟶ a'} {ι : K ⟶ a}
    (h : IsKernel b ι) {u v : d ⟶ K} {θ θ' : u ⟶ v} (e : θ ▷ ι = θ' ▷ ι) : θ = θ' := by
  have h' : IsCokernel (B := Bᵒᵖ) b.op ι.op := h
  have := h'.faithful (op d)
  exact congrArg _root_.Bicategory.Opposite.Hom2.unop2
    ((precomp (op d) ι.op).map_injective (congrArg _root_.Bicategory.Opposite.op2 e))

theorem IsKernel.whiskerRight_surjective {a a' K d : B} {b : a ⟶ a'} {ι : K ⟶ a}
    (h : IsKernel b ι) {u v : d ⟶ K} (φ : u ≫ ι ⟶ v ≫ ι) : ∃ θ : u ⟶ v, θ ▷ ι = φ := by
  have h' : IsCokernel (B := Bᵒᵖ) b.op ι.op := h
  have := h'.full (op d)
  obtain ⟨θ, hθ⟩ := (precomp (op d) ι.op).map_surjective (_root_.Bicategory.Opposite.op2 φ)
  exact ⟨θ.unop2, congrArg _root_.Bicategory.Opposite.Hom2.unop2 hθ⟩

theorem HasCokernels.exists_isZero_comp [HasCokernels B] {a a' : B} (b : a ⟶ a') :
    ∃ (c : B) (π : a' ⟶ c), Limits.IsZero (b ≫ π) := by
  obtain ⟨c, π, h⟩ := HasCokernels.exists_isCokernel b
  exact ⟨c, π, (h.essImage_iff π).mp ⟨𝟙 c, ⟨ρ_ π⟩⟩⟩

theorem IsThick.whiskerRight_injective {a a' d : B} {b : a ⟶ a'} (h : IsThick b)
    {u v : d ⟶ a} {θ θ' : u ⟶ v} (e : θ ▷ b = θ' ▷ b) : θ = θ' := by
  obtain ⟨_, _, _, hk⟩ := h
  exact hk.whiskerRight_injective e

end Bicategory

section LocallyDiscrete

theorem locallyDiscreteNat_not_isZero {a b : LocallyDiscrete (SingleObj ℕ)} (X : a ⟶ b) :
    ¬Limits.IsZero X := fun hX =>
  Nat.zero_ne_one (congrArg Discrete.as
    ((LocallyDiscrete.eq_of_hom (hX.to_ (⟨(0 : ℕ)⟩ : a ⟶ b))).symm.trans
      (LocallyDiscrete.eq_of_hom (hX.to_ (⟨(1 : ℕ)⟩ : a ⟶ b)))))

theorem Bicategory.IsCokernel.not_locallyDiscreteNat {a a' c : LocallyDiscrete (SingleObj ℕ)}
    (b : a ⟶ a') (π : a' ⟶ c) : ¬IsCokernel b π := fun h =>
  locallyDiscreteNat_not_isZero _ ((h.essImage_iff π).mp ⟨𝟙 c, ⟨ρ_ π⟩⟩)

theorem Bicategory.not_hasCokernels_locallyDiscreteNat :
    ¬HasCokernels (LocallyDiscrete (SingleObj ℕ)) := fun h => by
  obtain ⟨c, π, hπ⟩ := h.exists_isCokernel (𝟙 (⟨SingleObj.star ℕ⟩ : LocallyDiscrete (SingleObj ℕ)))
  exact locallyDiscreteNat_not_isZero _ ((hπ.essImage_iff π).mp ⟨𝟙 c, ⟨ρ_ π⟩⟩)

theorem Bicategory.IsThick.not_locallyDiscreteNat {a a' : LocallyDiscrete (SingleObj ℕ)}
    (b : a ⟶ a') : ¬IsThick b := fun ⟨c, π, hc, _⟩ =>
  locallyDiscreteNat_not_isZero _ ((hc.essImage_iff π).mp ⟨𝟙 c, ⟨ρ_ π⟩⟩)

end LocallyDiscrete

section Inhabitants

variable (k : Type w) [CommRing k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g))

theorem Bicategory.congruenceClosure_idealRel_iff [BicategoryLinear k B] {a b : B}
    {f g : a ⟶ b} (η θ : f ⟶ g) :
    CongruenceClosure (idealRel k S) η θ ↔ idealRel k S η θ := by
  have := Bicategory.idealRel_congruence k S
  exact ⟨CongruenceClosure.le (fun _ _ _ _ _ _ h => h), CongruenceClosure.of⟩

theorem Bicategory.Quotient.functor_isLinear [BicategoryLinear k B] :
    Pseudofunctor.IsLinear k (Bicategory.Quotient.functor (idealRel k S)) :=
  ⟨fun _ _ => ⟨rfl⟩, fun _ _ => ⟨fun _ _ => rfl⟩⟩

theorem Bicategory.LinearQuotient.bicategoryLinear [BicategoryLinear k B] :
    BicategoryLinear k (LinearQuotient k B S) where
  whiskerLeft_add := by
    intro _ _ _ f _ _ η θ; rcases η with ⟨η⟩; rcases θ with ⟨θ⟩
    exact congrArg (Quot.mk _) (BicategoryLinear.whiskerLeft_add (k := k) f.as η θ)
  whiskerLeft_smul := by
    intro _ _ _ f _ _ t η; rcases η with ⟨η⟩
    exact congrArg (Quot.mk _) (BicategoryLinear.whiskerLeft_smul f.as t η)
  add_whiskerRight := by
    intro _ _ _ _ _ η θ h; rcases η with ⟨η⟩; rcases θ with ⟨θ⟩
    exact congrArg (Quot.mk _) (BicategoryLinear.add_whiskerRight (k := k) η θ h.as)
  smul_whiskerRight := by
    intro _ _ _ _ _ t η h; rcases η with ⟨η⟩
    exact congrArg (Quot.mk _) (BicategoryLinear.smul_whiskerRight t η h.as)

abbrev DeloopingModQ : Type := MonoidalSingleObj (ModuleCat.{0} ℚ)

instance (a b : DeloopingModQ) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (ModuleCat.{0} ℚ))

instance (a b : DeloopingModQ) : Linear ℚ (a ⟶ b) :=
  inferInstanceAs (Linear ℚ (ModuleCat.{0} ℚ))

instance deloopingModQ_linear : BicategoryLinear ℚ DeloopingModQ where
  whiskerLeft_add := by
    intros; exact MonoidalPreadditive.whiskerLeft_add (C := ModuleCat.{0} ℚ) _ _
  whiskerLeft_smul := by intros; exact MonoidalLinear.whiskerLeft_smul _ _ _
  add_whiskerRight := by
    intros; exact MonoidalPreadditive.add_whiskerRight (C := ModuleCat.{0} ℚ) _ _
  smul_whiskerRight := by intros; exact MonoidalLinear.smul_whiskerRight _ _ _

abbrev planeArrow (a b : DeloopingModQ) : a ⟶ b := ModuleCat.of ℚ (Fin 2 → ℚ)

noncomputable def firstProj (a b : DeloopingModQ) : planeArrow a b ⟶ planeArrow a b :=
  ModuleCat.ofHom ((LinearMap.single ℚ (fun _ : Fin 2 => ℚ) 0).comp (LinearMap.proj 0))

def firstProjSet : ∀ ⦃a b : DeloopingModQ⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g) :=
  fun a b f g => {η | ∃ (u : f ⟶ planeArrow a b) (w : planeArrow a b ⟶ g),
    η = u ≫ firstProj a b ≫ w}

theorem firstProj_mem (a b : DeloopingModQ) : firstProj a b ∈ @firstProjSet a b _ _ :=
  ⟨𝟙 _, 𝟙 _, by simp⟩

def deloopingModQ_quotientStar : Bicategory.Quotient (idealRel ℚ firstProjSet) :=
  ⟨MonoidalSingleObj.star (ModuleCat.{0} ℚ)⟩

abbrev quotientFunctorModQ :
    Pseudofunctor DeloopingModQ (LinearQuotient ℚ DeloopingModQ firstProjSet) :=
  Bicategory.Quotient.functor (idealRel ℚ firstProjSet)

instance quotientFunctorModQ_isLinear : Pseudofunctor.IsLinear ℚ quotientFunctorModQ :=
  Bicategory.Quotient.functor_isLinear ℚ firstProjSet

theorem deloopingModQ_quotientFunctor_firstProj (a b : DeloopingModQ) :
    quotientFunctorModQ.map₂ (firstProj a b) = quotientFunctorModQ.map₂ 0 :=
  CategoryTheory.Quotient.sound _ (CongruenceClosure.of (by
    show IdealSpan ℚ firstProjSet (firstProj a b - 0)
    rw [sub_zero]; exact .of (firstProj_mem a b)))

end Inhabitants

section ZeroObjects

open Limits ZeroObject

namespace KLinearSanity

set_option linter.checkUnivs false in
structure ZeroCat where
  carrier : Type u
  [str : Category.{v} carrier]
  [hasZero : HasZeroObject carrier]

attribute [instance] ZeroCat.str ZeroCat.hasZero

namespace ZeroCat

@[ext]
structure Hom (A B : ZeroCat.{v, u}) where
  toFunctor : A.carrier ⥤ B.carrier
  map_isZero : ∀ {X : A.carrier}, IsZero X → IsZero (toFunctor.obj X)

instance : Quiver ZeroCat.{v, u} := ⟨Hom⟩

structure Hom₂ {A B : ZeroCat.{v, u}} (F G : A ⟶ B) where
  toNatTrans : F.toFunctor ⟶ G.toFunctor

@[ext]
lemma Hom₂.ext' {A B : ZeroCat.{v, u}} {F G : A ⟶ B} {η θ : Hom₂ F G}
    (h : η.toNatTrans = θ.toNatTrans) : η = θ := by
  cases η; cases θ; cases h; rfl

instance homCategory (A B : ZeroCat.{v, u}) : Category (A ⟶ B) where
  Hom := Hom₂
  id F := ⟨𝟙 F.toFunctor⟩
  comp η θ := ⟨η.toNatTrans ≫ θ.toNatTrans⟩

@[ext]
lemma hom₂_ext {A B : ZeroCat.{v, u}} {F G : A ⟶ B} {η θ : F ⟶ G}
    (h : ∀ X, (Hom₂.toNatTrans η).app X = (Hom₂.toNatTrans θ).app X) : η = θ :=
  Hom₂.ext' (NatTrans.ext (funext h))

@[simp] lemma id_toNatTrans {A B : ZeroCat.{v, u}} (F : A ⟶ B) :
    Hom₂.toNatTrans (𝟙 F) = 𝟙 F.toFunctor := rfl

@[simp] lemma comp_toNatTrans {A B : ZeroCat.{v, u}} {F G H : A ⟶ B} (η : F ⟶ G) (θ : G ⟶ H) :
    Hom₂.toNatTrans (η ≫ θ) = Hom₂.toNatTrans η ≫ Hom₂.toNatTrans θ := rfl

@[simps]
def isoMk {A B : ZeroCat.{v, u}} {F G : A ⟶ B} (e : F.toFunctor ≅ G.toFunctor) : F ≅ G where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩

instance : Bicategory.{max v u, max v u} ZeroCat.{v, u} where
  id A := ⟨𝟭 _, id⟩
  comp F G := ⟨F.toFunctor ⋙ G.toFunctor, fun h => G.map_isZero (F.map_isZero h)⟩
  homCategory := homCategory
  whiskerLeft F _ _ η := ⟨Functor.whiskerLeft F.toFunctor η.toNatTrans⟩
  whiskerRight η H := ⟨Functor.whiskerRight η.toNatTrans H.toFunctor⟩
  associator F G H := isoMk (Functor.associator F.toFunctor G.toFunctor H.toFunctor)
  leftUnitor F := isoMk (Functor.leftUnitor F.toFunctor)
  rightUnitor F := isoMk (Functor.rightUnitor F.toFunctor)

lemma isZero_of_id_eq {C : Type u} [Category.{v} C] {Y Z : C} (hZ : IsZero Z) (p : Y ⟶ Z)
    (q : Z ⟶ Y) (h : p ≫ q = 𝟙 Y) : IsZero Y := by
  refine ⟨fun W => ⟨⟨⟨p ≫ hZ.to_ W⟩, fun f => ?_⟩⟩, fun W => ⟨⟨⟨hZ.from_ W ≫ q⟩, fun f => ?_⟩⟩⟩
  · rw [← Category.id_comp f, ← h, Category.assoc]; exact congrArg _ (hZ.eq_of_src _ _)
  · rw [← Category.comp_id f, ← h, ← Category.assoc]; exact congrArg (· ≫ q) (hZ.eq_of_tgt _ _)

noncomputable def zeroHom (A B : ZeroCat.{v, u}) : A ⟶ B :=
  ⟨(Functor.const A.carrier).obj 0, fun _ => isZero_zero _⟩

def appIso {A B : ZeroCat.{v, u}} {F G : A ⟶ B} (e : F ≅ G) (X : A.carrier) :
    F.toFunctor.obj X ≅ G.toFunctor.obj X where
  hom := (Hom₂.toNatTrans e.hom).app X
  inv := (Hom₂.toNatTrans e.inv).app X
  hom_inv_id := congrArg (fun η => (Hom₂.toNatTrans η).app X) e.hom_inv_id
  inv_hom_id := congrArg (fun η => (Hom₂.toNatTrans η).app X) e.inv_hom_id

noncomputable def toOfForall {A B : ZeroCat.{v, u}} {F : A ⟶ B}
    (h : ∀ X, IsZero (F.toFunctor.obj X)) (G : A ⟶ B) : F ⟶ G :=
  ⟨{ app := fun X => (h X).to_ _, naturality := fun _ _ _ => (h _).eq_of_src _ _ }⟩

noncomputable def fromOfForall {A B : ZeroCat.{v, u}} {F : A ⟶ B}
    (h : ∀ X, IsZero (F.toFunctor.obj X)) (G : A ⟶ B) : G ⟶ F :=
  ⟨{ app := fun X => (h X).from_ _, naturality := fun _ _ _ => (h _).eq_of_tgt _ _ }⟩

lemma isZero_of_forall {A B : ZeroCat.{v, u}} (F : A ⟶ B)
    (h : ∀ X, IsZero (F.toFunctor.obj X)) : IsZero F := by
  refine ⟨fun G => ⟨⟨⟨toOfForall h G⟩, fun η => ?_⟩⟩,
    fun G => ⟨⟨⟨fromOfForall h G⟩, fun η => ?_⟩⟩⟩
  · ext X; exact (h X).eq_of_src _ _
  · ext X; exact (h X).eq_of_tgt _ _

lemma isZero_iff {A B : ZeroCat.{v, u}} (F : A ⟶ B) :
    IsZero F ↔ ∀ X, IsZero (F.toFunctor.obj X) := by
  refine ⟨fun hF X => ?_, isZero_of_forall F⟩
  have e := hF.iso (isZero_of_forall (zeroHom A B) fun _ => isZero_zero _)
  exact (isZero_zero B.carrier).of_iso (appIso e X)

lemma eq_of_factor {C : Type u} [Category.{v} C] {X Y Z Z' : C} (hZ : IsZero Z) (hZ' : IsZero Z')
    (p : X ⟶ Z) (q : Z ⟶ Y) (p' : X ⟶ Z') (q' : Z' ⟶ Y) : p ≫ q = p' ≫ q' := by
  rw [hZ.eq_of_src q (hZ.to_ Z' ≫ q'), ← Category.assoc, hZ'.eq_of_tgt (p ≫ hZ.to_ Z') p']

lemma isZero_mk' {C : Type u} [Category.{v} C] {X : C}
    (h₁ : ∀ Y, Nonempty (X ⟶ Y) ∧ ∀ f g : X ⟶ Y, f = g)
    (h₂ : ∀ Y, Nonempty (Y ⟶ X) ∧ ∀ f g : Y ⟶ X, f = g) : IsZero X := by
  refine ⟨fun Y => ?_, fun Y => ?_⟩
  · obtain ⟨⟨f⟩, hf⟩ := h₁ Y; exact ⟨⟨⟨f⟩, fun g => hf g f⟩⟩
  · obtain ⟨⟨f⟩, hf⟩ := h₂ Y; exact ⟨⟨⟨f⟩, fun g => hf g f⟩⟩

section Cokernel

variable {A A' : ZeroCat.{v, u}} (F : A ⟶ A')

def FactorsThroughImage {X Y : A'.carrier} (f : X ⟶ Y) : Prop :=
  ∃ (a : A.carrier) (p : X ⟶ F.toFunctor.obj a) (q : F.toFunctor.obj a ⟶ Y), f = p ≫ q

def imageRel : HomRel A'.carrier :=
  fun _ _ f g => FactorsThroughImage F f ∧ FactorsThroughImage F g

lemma isZero_quotient_image (a : A.carrier) :
    IsZero ((Quotient.functor (imageRel F)).obj (F.toFunctor.obj a)) := by
  refine isZero_mk' (fun Y => ⟨⟨Quot.mk _ ((isZero_zero _).from_ _ ≫ (isZero_zero _).to_ Y.as)⟩,
    ?_⟩) (fun Y => ⟨⟨Quot.mk _ ((isZero_zero _).from_ Y.as ≫ (isZero_zero _).to_ _)⟩, ?_⟩)
  · rintro ⟨f⟩ ⟨g⟩
    exact Quotient.sound _ ⟨⟨a, 𝟙 _, f, by simp⟩, ⟨a, 𝟙 _, g, by simp⟩⟩
  · rintro ⟨f⟩ ⟨g⟩
    exact Quotient.sound _ ⟨⟨a, f, 𝟙 _, by simp⟩, ⟨a, g, 𝟙 _, by simp⟩⟩

def coker : ZeroCat.{v, u} where
  carrier := CategoryTheory.Quotient (imageRel F)
  hasZero := ⟨⟨_, isZero_quotient_image F 0⟩⟩

def cokerπ : A' ⟶ coker F where
  toFunctor := Quotient.functor (imageRel F)
  map_isZero hX := (isZero_quotient_image F 0).of_iso
    ((Quotient.functor (imageRel F)).mapIso (hX.iso (F.map_isZero (isZero_zero _))))

lemma isCokernel_cokerπ : IsCokernel F (cokerπ F) where
  full d := ⟨fun η => ⟨⟨Quotient.natTransLift _ (Hom₂.toNatTrans η)⟩, by ext; rfl⟩⟩
  faithful d := ⟨fun {G H} η θ h => by
    ext ⟨X⟩; exact congrArg (fun t => (Hom₂.toNatTrans t).app X) h⟩
  essImage_iff {d} g := by
    rw [isZero_iff]
    constructor
    · rintro ⟨h, ⟨e⟩⟩ a
      exact (h.map_isZero (isZero_quotient_image F a)).of_iso (appIso e _).symm
    · intro hz
      have H : ∀ (X Y : A'.carrier) (f₁ f₂ : X ⟶ Y), imageRel F f₁ f₂ →
          g.toFunctor.map f₁ = g.toFunctor.map f₂ := by
        rintro X Y _ _ ⟨⟨a, p, q, rfl⟩, ⟨a', p', q', rfl⟩⟩
        simp only [Functor.map_comp]
        exact eq_of_factor (hz a) (hz a') _ _ _ _
      refine ⟨⟨Quotient.lift _ g.toFunctor H, fun {X} hX => ?_⟩,
        ⟨isoMk (Quotient.lift.isLift _ g.toFunctor H)⟩⟩
      obtain ⟨X⟩ := X
      have e : (Quotient.functor (imageRel F)).map
          ((isZero_zero A'.carrier).from_ X ≫ (isZero_zero A'.carrier).to_ X) = 𝟙 _ :=
        hX.eq_of_src _ _
      have e' := congrArg (Quotient.lift _ g.toFunctor H).map e
      rw [Quotient.lift_map_functor_map, Functor.map_id, Functor.map_comp] at e'
      exact isZero_of_id_eq (g.map_isZero (isZero_zero _)) _ _ e'

instance hasCokernels : HasCokernels ZeroCat.{v, u} :=
  ⟨fun F => ⟨_, _, isCokernel_cokerπ F⟩⟩

end Cokernel

lemma isZero_op_iff {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) :
    IsZero f.op ↔ IsZero f := by
  constructor
  · intro hf
    refine ⟨fun Y => ?_, fun Y => ?_⟩
    · obtain ⟨u⟩ := hf.unique_to Y.op
      exact ⟨⟨⟨u.default.unop2⟩, fun η => congrArg Bicategory.Opposite.Hom2.unop2
        (u.uniq (Bicategory.Opposite.op2 η))⟩⟩
    · obtain ⟨u⟩ := hf.unique_from Y.op
      exact ⟨⟨⟨u.default.unop2⟩, fun η => congrArg Bicategory.Opposite.Hom2.unop2
        (u.uniq (Bicategory.Opposite.op2 η))⟩⟩
  · intro hf
    refine ⟨fun Y => ?_, fun Y => ?_⟩
    · obtain ⟨u⟩ := hf.unique_to Y.unop
      exact ⟨⟨⟨Bicategory.Opposite.op2 u.default⟩, fun η => congrArg Bicategory.Opposite.op2
        (u.uniq η.unop2)⟩⟩
    · obtain ⟨u⟩ := hf.unique_from Y.unop
      exact ⟨⟨⟨Bicategory.Opposite.op2 u.default⟩, fun η => congrArg Bicategory.Opposite.op2
        (u.uniq η.unop2)⟩⟩

section Kernel

variable {A A' : ZeroCat.{v, u}} (F : A ⟶ A')

def kerProp : ObjectProperty A.carrier := fun X => IsZero (F.toFunctor.obj X)

lemma isZero_ker_of_isZero (X : (kerProp F).FullSubcategory) (hX : IsZero X.obj) : IsZero X :=
  IsZero.of_full_of_faithful_of_isZero (kerProp F).ι X hX

def ker : ZeroCat.{v, u} where
  carrier := (kerProp F).FullSubcategory
  hasZero := ⟨⟨⟨0, F.map_isZero (isZero_zero _)⟩, isZero_ker_of_isZero F _ (isZero_zero _)⟩⟩

def kerι : ker F ⟶ A where
  toFunctor := (kerProp F).ι
  map_isZero hX := (isZero_zero A.carrier).of_iso ((kerProp F).ι.mapIso
    (hX.iso (isZero_ker_of_isZero F ⟨0, F.map_isZero (isZero_zero _)⟩ (isZero_zero _))))

lemma isKernel_kerι : IsKernel F (kerι F) where
  full d := ⟨fun η => ⟨Bicategory.Opposite.op2 ⟨((kerProp F).fullyFaithfulι.whiskeringRight
    _).preimage (Hom₂.toNatTrans η.unop2)⟩, by
      apply congrArg Bicategory.Opposite.op2; ext X
      exact (kerProp F).fullyFaithfulι.map_preimage _⟩⟩
  faithful d := ⟨fun {G H} η θ h => by
    have e : η.unop2 = θ.unop2 := by
      ext X
      exact (kerProp F).ι.map_injective
        (congrArg (fun t => (Hom₂.toNatTrans (Bicategory.Opposite.Hom2.unop2 t)).app X) h)
    exact congrArg Bicategory.Opposite.op2 e⟩
  essImage_iff {d} g := by
    change _ ↔ IsZero (g.unop ≫ F).op
    rw [isZero_op_iff, isZero_iff]
    constructor
    · rintro ⟨h, ⟨e⟩⟩ X
      exact (h.unop.toFunctor.obj X).property.of_iso (F.toFunctor.mapIso (appIso e.unop2 X)).symm
    · intro hz
      refine ⟨Quiver.Hom.op ⟨(kerProp F).lift g.unop.toFunctor hz, fun {X} hX => ?_⟩,
        ⟨Iso.op2_unop (isoMk (Iso.refl _))⟩⟩
      exact isZero_ker_of_isZero F _ (g.unop.map_isZero hX)

instance hasKernels : HasKernels ZeroCat.{v, u} :=
  ⟨fun F => ⟨_, _, isKernel_kerι F⟩⟩

end Kernel

def modQ : ZeroCat.{0, 1} := ⟨ModuleCat.{0} ℚ⟩

def modQId : Hom modQ modQ := 𝟙 modQ

def modQId₂ : Hom₂ (𝟙 modQ) (𝟙 modQ) := 𝟙 (𝟙 modQ)

theorem not_isZero_id_modQ : ¬IsZero (𝟙 modQ) := fun h =>
  (ModuleCat.isZero_of_iff_subsingleton.mp ((isZero_iff _).mp h (ModuleCat.of ℚ ℚ))).elim 0 1
    |> zero_ne_one

example : HasCokernels ZeroCat.{0, 1} := inferInstance

example : HasKernels ZeroCat.{0, 1} := inferInstance

theorem isZero_tensorLeft_obj (W : ModuleCat.{0} ℚ) {X : ModuleCat.{0} ℚ} (hX : IsZero X) :
    IsZero ((MonoidalCategory.tensorLeft W).obj X) := by
  rw [IsZero.iff_id_eq_zero, ← Functor.map_id, hX.eq_of_src (𝟙 X) 0]
  simp

def doubling : modQ ⟶ modQ where
  toFunctor :=
    (MonoidalCategory.tensorLeft (ModuleCat.of ℚ (Fin 2 → ℚ)) : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ)
  map_isZero hX := isZero_tensorLeft_obj _ hX

theorem isCokernel_doubling : IsCokernel doubling (cokerπ doubling) := isCokernel_cokerπ doubling

theorem hasCokernels_zeroCat : HasCokernels ZeroCat.{0, 1} := inferInstance

theorem hasKernels_zeroCat : HasKernels ZeroCat.{0, 1} := inferInstance

end ZeroCat

end KLinearSanity

end ZeroObjects

section EvenQuotient

abbrev DeloopingModZ : Type := MonoidalSingleObj (ModuleCat.{0} ℤ)

instance (a b : DeloopingModZ) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (ModuleCat.{0} ℤ))

instance deloopingModZ_linear : BicategoryLinear ℤ DeloopingModZ where
  whiskerLeft_add := by
    intros; exact MonoidalPreadditive.whiskerLeft_add (C := ModuleCat.{0} ℤ) _ _
  whiskerLeft_smul := by
    intro _ _ _ f _ _ r η
    exact map_zsmul (AddMonoidHom.mk' (f ◁ ·) fun x y => by
      exact MonoidalPreadditive.whiskerLeft_add (C := ModuleCat.{0} ℤ) x y) r η
  add_whiskerRight := by
    intros; exact MonoidalPreadditive.add_whiskerRight (C := ModuleCat.{0} ℤ) _ _
  smul_whiskerRight := by
    intro _ _ _ _ _ r η h
    exact map_zsmul (AddMonoidHom.mk' (· ▷ h) fun x y => by
      exact MonoidalPreadditive.add_whiskerRight (C := ModuleCat.{0} ℤ) x y) r η

abbrev intArrow (a b : DeloopingModZ) : a ⟶ b := ModuleCat.of ℤ ℤ

def evenSet : ∀ ⦃a b : DeloopingModZ⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g) :=
  fun _ _ _ _ => {η | ∃ φ, η = (2 : ℤ) • φ}

theorem evenSet_idealSpan {a b : DeloopingModZ} {f g : a ⟶ b} {η : f ⟶ g}
    (h : IdealSpan ℤ evenSet η) : ∃ φ : f ⟶ g, η = (2 : ℤ) • φ := by
  induction h with
  | of h => exact h
  | zero => exact ⟨0, (smul_zero _).symm⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨φ, rfl⟩ := ih₁; obtain ⟨ψ, rfl⟩ := ih₂; exact ⟨φ + ψ, (smul_add _ _ _).symm⟩
  | smul c _ ih => obtain ⟨φ, rfl⟩ := ih; exact ⟨c • φ, smul_comm c (2 : ℤ) φ⟩
  | comp_left ζ _ ih => obtain ⟨φ, rfl⟩ := ih; exact ⟨ζ ≫ φ, by rw [Preadditive.comp_zsmul]⟩
  | comp_right ζ _ ih => obtain ⟨φ, rfl⟩ := ih; exact ⟨φ ≫ ζ, by rw [Preadditive.zsmul_comp]⟩
  | whiskerLeft f _ ih =>
    obtain ⟨φ, rfl⟩ := ih; exact ⟨f ◁ φ, BicategoryLinear.whiskerLeft_smul f (2 : ℤ) φ⟩
  | whiskerRight h _ ih =>
    obtain ⟨φ, rfl⟩ := ih; exact ⟨φ ▷ h, BicategoryLinear.smul_whiskerRight (2 : ℤ) φ h⟩

abbrev quotientFunctorModZ :
    Pseudofunctor DeloopingModZ (LinearQuotient ℤ DeloopingModZ evenSet) :=
  Bicategory.Quotient.functor (idealRel ℤ evenSet)

theorem quotientFunctorModZ_two (a b : DeloopingModZ) :
    quotientFunctorModZ.map₂ ((2 : ℤ) • 𝟙 (intArrow a b)) = quotientFunctorModZ.map₂ 0 :=
  CategoryTheory.Quotient.sound _ (CongruenceClosure.of (by
    show IdealSpan ℤ evenSet ((2 : ℤ) • 𝟙 (intArrow a b) - 0)
    rw [sub_zero]; exact .of ⟨𝟙 _, rfl⟩))

theorem quotientFunctorModZ_id_ne_zero (a b : DeloopingModZ) :
    quotientFunctorModZ.map₂ (𝟙 (intArrow a b)) ≠ quotientFunctorModZ.map₂ 0 := by
  have := Bicategory.idealRel_congruence ℤ evenSet
  rw [Ne, Bicategory.Quotient.functor_map₂_eq_iff]
  intro h
  obtain ⟨φ, hφ⟩ := evenSet_idealSpan (show IdealSpan ℤ evenSet (𝟙 (intArrow a b) - 0) from h)
  let ψ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := φ
  have hφ' : (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) - 0 =
      (2 : ℤ) • ψ := hφ
  have h1 : (1 : ℤ) - 0 = (2 : ℤ) • ψ.hom (1 : ℤ) :=
    congrArg (fun t : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => t.hom (1 : ℤ)) hφ'
  rw [smul_eq_mul] at h1
  omega

theorem evenRel_congruence : Bicategory.Congruence (idealRel ℤ evenSet) :=
  Bicategory.idealRel_congruence ℤ evenSet

theorem quotientFunctorModZ_isLinear : Pseudofunctor.IsLinear ℤ quotientFunctorModZ := by
  have h := Bicategory.Quotient.functor_isLinear ℤ evenSet
  refine ⟨h.additive, fun a b => ?_⟩
  have := h.additive a b
  exact ⟨fun η r => (quotientFunctorModZ.mapFunctor a b).map_zsmul (f := η) (r := r)⟩

def deloopingModZ_quotientStar : Bicategory.Quotient (idealRel ℤ evenSet) :=
  ⟨MonoidalSingleObj.star (ModuleCat.{0} ℤ)⟩

end EvenQuotient

end CategoryTheory

namespace CategoryTheory

section FailingExamples

/-- The empty relation is not reflexive, so it is no congruence. -/
theorem Bicategory.not_congruence_false :
    ¬ Bicategory.Congruence (fun _ _ _ _ _ _ => False : HomRel₂ (ArrowBicat ℤ)) := fun h =>
  (h.congruence _ _).equivalence.refl (ArrowBicat.cell (1 : ℤ))

/-- A congruence on each category of 1-morphisms that left whiskering respects need not be respected
by right whiskering: here 2-morphisms are identified unless they end at the second object. -/
theorem Bicategory.not_congruence_eq_into_second :
    ¬ Bicategory.Congruence
      (fun _ b _ _ η θ => b.isSecond = true → η = θ : HomRel₂ (ArrowBicat ℤ)) := fun h => by
  have h' := h.whiskerRight (η := (1 : ℤ)) (θ := (0 : ℤ))
    (f := 𝟙 (ArrowBicat.src ℤ)) (g := 𝟙 (ArrowBicat.src ℤ)) (ArrowBicat.arrow ℤ)
    (fun h => Bool.noConfusion h) rfl
  exact one_ne_zero (α := ℤ) h'

/-- The ideal spanned by nothing does not contain an identity. -/
theorem Bicategory.not_idealSpan_empty_id :
    ¬ IdealSpan ℤ (fun _ _ _ _ => ∅ : ∀ ⦃a b : RingBicat ℤ⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g))
      (𝟙 (RingBicat.one ℤ)) := fun h => by
  suffices key : ∀ {a b : RingBicat ℤ} {f g : a ⟶ b} {η : f ⟶ g},
      IdealSpan ℤ (fun _ _ _ _ => ∅) η → (η : ℤ) = (0 : ℤ) from one_ne_zero (α := ℤ) (key h)
  intro a b f g η hη
  induction hη with
  | of h => exact h.elim
  | zero => rfl
  | add _ _ ih₁ ih₂ => rw [ih₁, ih₂]; rfl
  | smul c _ ih => rw [ih]; exact smul_zero c
  | comp_left ζ _ ih => rw [ih]; exact mul_zero (M₀ := ℤ) ζ
  | comp_right ζ _ ih => rw [ih]; exact zero_mul (M₀ := ℤ) ζ
  | whiskerLeft f _ ih => exact ih
  | whiskerRight h _ ih => exact ih

/-- A point of a two-point set is no cokernel of the empty map, as precomposition with it is not
injective on maps, hence not full. -/
theorem Bicategory.not_isCokernel_of_two_points :
    ¬ IsCokernel (B := LocallyDiscrete Type) (↾(Empty.elim : Empty → PUnit)).toLoc
      (↾(fun _ => true : PUnit → Bool)).toLoc := fun h => by
  obtain ⟨η, -⟩ := (h.full ⟨Bool⟩).map_surjective
    (X := (↾(id : Bool → Bool)).toLoc) (Y := (↾(fun _ => true : Bool → Bool)).toLoc)
    (eqToHom rfl)
  exact Bool.noConfusion (congrArg (fun t => t.as false) (LocallyDiscrete.eq_of_hom η))

/-- The identity is a cokernel of the map from the empty set. -/
theorem Bicategory.isCokernel_empty_id :
    IsCokernel (B := LocallyDiscrete Type) (↾(Empty.elim : Empty → Bool)).toLoc
      (↾(id : Bool → Bool)).toLoc where
  full _ := ⟨fun {u v} η => ⟨eqToHom ((Category.id_comp u).symm.trans
    ((LocallyDiscrete.eq_of_hom η).trans (Category.id_comp v))), Subsingleton.elim _ _⟩⟩
  faithful _ := ⟨fun _ => Subsingleton.elim _ _⟩
  essImage_iff g := ⟨fun _ => by
      have : ∀ u, u = (↾(Empty.elim : Empty → Bool)).toLoc ≫ g := fun u => by
        apply Discrete.ext; ext x; exact x.elim
      exact ⟨fun Y => ⟨⟨⟨eqToHom (this Y).symm⟩, fun _ => Subsingleton.elim _ _⟩⟩,
        fun Y => ⟨⟨⟨eqToHom (this Y)⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩,
    fun _ => ⟨g, ⟨eqToIso (Category.id_comp g)⟩⟩⟩

/-- In the order with two elements every arrow has a kernel, the identity of its source. -/
theorem Bicategory.hasKernels_locallyDiscrete_fin_two :
    HasKernels (LocallyDiscrete (Fin 2)) := by
  refine ⟨fun {a a'} b => ⟨a, 𝟙 a, ⟨fun d => ⟨fun {u v} η => ⟨?_, ?_⟩⟩,
    fun d => ⟨fun _ => ?_⟩, fun {d} g => ⟨fun _ => ?_, fun _ => ?_⟩⟩⟩⟩
  · exact eqToHom (Quiver.Hom.unop_inj (Discrete.ext (Subsingleton.elim _ _)))
  · exact congrArg _root_.Bicategory.Opposite.op2 (Subsingleton.elim _ _)
  · exact congrArg _root_.Bicategory.Opposite.op2 (Subsingleton.elim _ _)
  · have hh : ∀ Y : (op a' : (LocallyDiscrete (Fin 2))ᵒᵖ) ⟶ d, b.op ≫ g = Y :=
      fun Y => Quiver.Hom.unop_inj (Discrete.ext (Subsingleton.elim _ _))
    exact ⟨fun Y => ⟨⟨⟨eqToHom (hh Y)⟩, fun _ =>
        congrArg _root_.Bicategory.Opposite.op2 (Subsingleton.elim _ _)⟩⟩,
      fun Y => ⟨⟨⟨eqToHom (hh Y).symm⟩, fun _ =>
        congrArg _root_.Bicategory.Opposite.op2 (Subsingleton.elim _ _)⟩⟩⟩
  · exact ⟨g, ⟨eqToIso (Quiver.Hom.unop_inj (Discrete.ext (Subsingleton.elim _ _)))⟩⟩

/-- A pseudofunctor that is multiplicative and homogeneous on 2-morphisms need not be additive. -/
theorem Pseudofunctor.not_isLinear_conjunction :
    ¬ Pseudofunctor.IsLinear ℤ (RingBicat.mapMonoidHom RingBicat.conjunction) := fun h => by
  have e := (h.additive (RingBicat.star _) (RingBicat.star _)).map_add
    (f := RingBicat.cell ((1, 0) : ZMod 2 × ZMod 2)) (g := RingBicat.cell ((0, 1) : ZMod 2 × ZMod 2))
  change RingBicat.conjunction ((1, 0) + (0, 1)) =
    RingBicat.conjunction (1, 0) + RingBicat.conjunction (0, 1) at e
  revert e; decide

/-- Additivity is asked between any two objects: the pseudofunctor that keeps the dual numbers over
the identities and cubes those over the arrow between two objects is not linear. -/
theorem Pseudofunctor.not_isLinear_cube_arrow :
    ¬ Pseudofunctor.IsLinear ℤ (ArrowBicat.toPow (DualNumber (ZMod 2)) 2) := fun h => by
  let x : DualNumber (ZMod 2) := 1
  let y : DualNumber (ZMod 2) := DualNumber.eps
  have e : (x + y) ^ 3 ^ 1 = x ^ 3 ^ 1 + y ^ 3 ^ 1 := congrArg Subtype.val
    ((h.additive (ArrowBicat.src _) (ArrowBicat.tgt _)).map_add
      (f := ArrowBicat.cell x) (g := ArrowBicat.cell y))
  exact absurd (congrArg TrivSqZeroExt.snd e) (by decide)

/-- Conjugating the scalars between two objects, and not on their endomorphisms, makes the
identity fail to be linear. -/
theorem Pseudofunctor.not_isLinear_id_conjugate_arrow :
    ¬ @Pseudofunctor.IsLinear ℂ _ (ArrowBicat ℂ) _ (ArrowBicat ℂ) _ _
      (ArrowBicat.linearOfScalars (ArrowBicat.onArrow (RingHom.id ℂ))) _
      (ArrowBicat.linearOfScalars (ArrowBicat.onArrow (starRingEnd ℂ)))
      (Pseudofunctor.id (ArrowBicat ℂ)) := fun h => by
  have e := (h.linear (ArrowBicat.src ℂ) (ArrowBicat.tgt ℂ)).map_smul
    (ArrowBicat.cell (1 : ℂ)) Complex.I
  change Complex.I * 1 = starRingEnd ℂ Complex.I * 1 at e
  simp [Complex.ext_iff] at e
  linarith [e]

end FailingExamples

end CategoryTheory
