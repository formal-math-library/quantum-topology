import Canon.Other.Proofs.Category.Center.Basic
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.UnitRetract

/-!
# Non-zero modules over indecomposable multifusion categories are faithful at the unit

Let `C` be a cocomplete multifusion category in whose centre the unit has only scalar
endomorphisms. In a non-zero semisimple module category the unit acts faithfully, so it is a
direct summand of a value of a module functor to `C`.

* `BraidedDualizability.Objects.exists_retract_unit_of_indecomposable`.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction

namespace BraidedDualizability.Objects

open Canon

universe w v u₁ u₂

attribute [local instance] MonoidalCategory.selfLeftAction

variable {k : Type w} [Field k]

variable {C : Type u₁} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIndMultifusionCategory k C]
  {M : Type u₂} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
  [MonoidalLeftAction C M]

/-- Every morphism of a semisimple category is regular. -/
theorem exists_regular {D : Type u₁} [Category.{v} D] [Abelian D] [Linear k D]
    [IsIndFiniteSemisimple k D] {X Y : D} (f : X ⟶ Y) : ∃ r : Y ⟶ X, f ≫ r ≫ f = f := by
  obtain ⟨i, hi⟩ := IsIndFiniteSemisimple.exists_retraction_of_mono k (Abelian.image.ι f)
  have := IsIndFiniteSemisimple.projective k (Abelian.image f)
  obtain ⟨t, ht⟩ : ∃ t : Abelian.image f ⟶ X, t ≫ f = Abelian.image.ι f := by
    refine ⟨Projective.factorThru (𝟙 (Abelian.image f)) (Abelian.factorThruImage f), ?_⟩
    conv_lhs =>
      rhs
      rw [← Abelian.image.fac f]
    rw [← Category.assoc, Projective.factorThru_comp, Category.id_comp]
  refine ⟨i ≫ t, ?_⟩
  rw [Category.assoc, ht]
  exact ((Abelian.image.fac f).symm =≫ (i ≫ Abelian.image.ι f)).trans
    (by rw [Category.assoc, reassoc_of% hi, Abelian.image.fac])

/-- Natural endomorphisms of the identity that agree on simple objects agree everywhere. -/
theorem app_eq_of_simple {D : Type u₁} [Category.{v} D] [Abelian D] [Linear k D]
    [IsIndFiniteSemisimple k D] {F : D ⥤ D} (α β : 𝟭 D ⟶ F)
    (h : ∀ S : D, Simple S → α.app S = β.app S) (X : D) : α.app X = β.app X := by
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) X
  rw [← cancel_epi a.hom]
  refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
  have e : ∀ γ : 𝟭 D ⟶ F, c.inj i ≫ a.hom ≫ γ.app X = γ.app (f i) ≫ F.map (c.inj i ≫ a.hom) :=
    fun γ => by rw [← γ.naturality (c.inj i ≫ a.hom)]; simp
  rw [e, e, h _ (hf i)]

/-- The endomorphism of an object given by an endomorphism of the unit, from the left. -/
noncomputable def leftScalar (e : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ e ▷ X ≫ (λ_ X).hom

/-- The endomorphism of an object given by an endomorphism of the unit, from the right. -/
noncomputable def rightScalar (e : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ e ≫ (ρ_ X).hom

omit [Abelian C] [MonoidalPreadditive C] in
/-- Left scalars are natural. -/
theorem leftScalar_naturality (e : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    f ≫ leftScalar e Y = leftScalar e X ≫ f := by
  simp only [leftScalar, Category.assoc, ← leftUnitor_naturality, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc]

omit [Abelian C] [MonoidalPreadditive C] in
/-- Right scalars are natural. -/
theorem rightScalar_naturality (e : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    f ≫ rightScalar e Y = rightScalar e X ≫ f := by
  simp only [rightScalar, Category.assoc, ← rightUnitor_naturality,
    rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]

/-- A morphism of `C` that acts by zero on every object of the module. -/
def Kills (M : Type u₂) [Category.{v} M] [Limits.HasZeroMorphisms M] [MonoidalLeftAction C M]
    {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ m : M, f ⊵ₗ m = 0

variable (hMr : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m))
  (hMl : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M c))

section
variable {X Y Z : C} {f : X ⟶ Y}

omit [IsIndMultifusionCategory k C] [IsIndFiniteSemisimple k M] [Linear k C] [Abelian C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Killed morphisms absorb composition on the right. -/
theorem Kills.comp_right (h : Kills M f) (g : Y ⟶ Z) : Kills M (f ≫ g) := fun m => by
  rw [MonoidalLeftAction.comp_actionHomLeft, h m, zero_comp]

omit [IsIndMultifusionCategory k C] [IsIndFiniteSemisimple k M] [Linear k C] [Abelian C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Killed morphisms absorb composition on the left. -/
theorem Kills.comp_left (h : Kills M f) (g : Z ⟶ X) : Kills M (g ≫ f) := fun m => by
  rw [MonoidalLeftAction.comp_actionHomLeft, h m, comp_zero]

omit [IsIndMultifusionCategory k C] [IsIndFiniteSemisimple k M] [Linear k C] [Abelian C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Whiskering a killed morphism on the right gives a killed one. -/
theorem Kills.whiskerRight (h : Kills M f) (W : C) : Kills M (f ▷ W) := fun m => by
  rw [← cancel_epi (αₗ X W m).inv, comp_zero, ← cancel_mono (αₗ Y W m).hom, zero_comp,
    Category.assoc, ← MonoidalLeftAction.actionHomLeft_action, h]

omit [IsIndMultifusionCategory k C] [IsIndFiniteSemisimple k M] [Linear k C] [Abelian C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
include hMl in
/-- Whiskering a killed morphism on the left gives a killed one. -/
theorem Kills.whiskerLeft (h : Kills M f) (W : C) : Kills M (W ◁ f) := fun m => by
  have := (hMl W).additive
  have h0 : W ⊴ₗ (0 : X ⊙ₗ m ⟶ Y ⊙ₗ m) = 0 :=
    (MonoidalLeftAction.actionLeft M W).map_zero _ _
  rw [← cancel_mono (αₗ W Y m).hom, zero_comp, MonoidalLeftAction.whiskerLeft_actionHomLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, h, h0, comp_zero]

end

omit [IsIndFiniteSemisimple k M] in
include hMl in
/-- Left and right scalars by the largest killed idempotent agree on compact objects. -/
theorem leftScalar_eq_rightScalar {e : 𝟙_ C ⟶ 𝟙_ C} (he : Kills M e)
    (hmax : ∀ g : 𝟙_ C ⟶ 𝟙_ C, Kills M g → g ≫ e = g) (P : C)
    [IsFinitelyPresentable.{v} P] : leftScalar e P = rightScalar e P := by
  obtain ⟨⟨_⟩, ⟨_⟩⟩ := IsIndMultifusionCategory.hasDuals_of_compact (k := k) P ‹_›
  have hee : e ≫ e = e := hmax e he
  have hL : leftScalar e P ≫ leftScalar e P = leftScalar e P := by
    simp [leftScalar, ← comp_whiskerRight_assoc, hee]
  have hR : rightScalar e P ≫ rightScalar e P = rightScalar e P := by
    simp [rightScalar, ← MonoidalCategory.whiskerLeft_comp_assoc, hee]
  have hcomm : leftScalar e P ≫ rightScalar e P = rightScalar e P ≫ leftScalar e P :=
    rightScalar_naturality e (leftScalar e P)
  have hKL : Kills M (leftScalar e P) := ((he.whiskerRight P).comp_right _).comp_left _
  have hKR : Kills M (rightScalar e P) := ((he.whiskerLeft hMl P).comp_right _).comp_left _
  have h₁ : leftScalar e P ≫ (𝟙 P - rightScalar e P) = 0 := by
    let f := leftScalar e P ≫ (𝟙 P - rightScalar e P)
    have hf : rightScalar e P ≫ f = 0 := by
      have hRLR : rightScalar e P ≫ leftScalar e P ≫ rightScalar e P =
          rightScalar e P ≫ leftScalar e P := by
        rw [hcomm, ← Category.assoc, hR]
      simp only [f, Preadditive.comp_sub, Category.comp_id, hRLR, sub_self]
    have hfR : f ≫ rightScalar e P = 0 := by
      rw [rightScalar_naturality e f, hf]
    let θ := η_ (ᘁP) P ≫ (ᘁP) ◁ f
    have hθ : Kills M θ := ((hKL.comp_right _).whiskerLeft hMl _).comp_left _
    obtain ⟨r, hr⟩ := exists_regular (k := k) θ
    have hg : (θ ≫ r) ≫ e = θ ≫ r := hmax _ (hθ.comp_right r)
    have hz : θ ≫ rightScalar e ((ᘁP) ⊗ P) = 0 := by
      have e₁ : rightScalar e ((ᘁP) ⊗ P) = (ᘁP) ◁ rightScalar e P := by
        simp [rightScalar]
      rw [e₁, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hfR,
        MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    have he' : e ≫ θ = 0 := by
      have e₂ : rightScalar e (𝟙_ C) = e := by
        simp [rightScalar, ← unitors_equal, ← unitors_inv_equal, id_whiskerLeft]
      rw [← e₂, ← rightScalar_naturality, hz]
    have hθ0 : θ = 0 := by
      calc θ = (θ ≫ r) ≫ e ≫ θ := by rw [Category.assoc, reassoc_of% hg, hr]
        _ = 0 := by rw [he', comp_zero]
    have hf0 : f = (ρ_ P).inv ≫ P ◁ θ ≫ (α_ _ _ _).inv ≫ ε_ (ᘁP) P ▷ P ≫ (λ_ P).hom := by
      simp only [θ, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      simp [ExactPairing.coevaluation_evaluation_assoc]
    change f = 0
    rw [hf0, hθ0, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
  have h₂ : rightScalar e P ≫ (𝟙 P - leftScalar e P) = 0 := by
    let f := rightScalar e P ≫ (𝟙 P - leftScalar e P)
    have hf : leftScalar e P ≫ f = 0 := by
      have hLRL : leftScalar e P ≫ rightScalar e P ≫ leftScalar e P =
          leftScalar e P ≫ rightScalar e P := by
        rw [← hcomm, ← Category.assoc, hL]
      simp only [f, Preadditive.comp_sub, Category.comp_id, hLRL, sub_self]
    have hfL : f ≫ leftScalar e P = 0 := by
      rw [leftScalar_naturality e f, hf]
    let θ := η_ P (Pᘁ) ≫ f ▷ (Pᘁ)
    have hθ : Kills M θ := ((hKR.comp_right _).whiskerRight _).comp_left _
    obtain ⟨r, hr⟩ := exists_regular (k := k) θ
    have hg : (θ ≫ r) ≫ e = θ ≫ r := hmax _ (hθ.comp_right r)
    have hz : θ ≫ leftScalar e (P ⊗ (Pᘁ)) = 0 := by
      have e₁ : leftScalar e (P ⊗ (Pᘁ)) = leftScalar e P ▷ (Pᘁ) := by
        simp [leftScalar]
      rw [e₁, Category.assoc, ← comp_whiskerRight, hfL,
        MonoidalPreadditive.zero_whiskerRight, comp_zero]
    have he' : e ≫ θ = 0 := by
      have e₂ : leftScalar e (𝟙_ C) = e := by
        simp [leftScalar, unitors_equal, unitors_inv_equal, whiskerRight_id]
      rw [← e₂, ← leftScalar_naturality, hz]
    have hθ0 : θ = 0 := by
      calc θ = (θ ≫ r) ≫ e ≫ θ := by rw [Category.assoc, reassoc_of% hg, hr]
        _ = 0 := by rw [he', comp_zero]
    have hf0 : f = (λ_ P).inv ≫ θ ▷ P ≫ (α_ _ _ _).hom ≫ P ◁ ε_ P (Pᘁ) ≫ (ρ_ P).hom := by
      simp only [θ, comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
        ← whisker_exchange_assoc]
      simp [ExactPairing.evaluation_coevaluation_assoc]
    change f = 0
    rw [hf0, hθ0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h₁ h₂
  rw [h₁, hcomm]
  exact h₂.symm

include hMr hMl in
/-- If the unit of `C` has only scalar endomorphisms in the centre and the module is non-zero, the
unit is a direct summand of a value of a cocontinuous module functor to `C`. -/
theorem exists_retract_unit_of_indecomposable
    (hC : ∀ e : 𝟙_ C ⟶ 𝟙_ C, (∀ X, leftScalar e X = rightScalar e X) →
      ∃ c : k, c • 𝟙 (𝟙_ C) = e)
    (hM : ∃ m : M, ¬ IsZero m) :
    ∃ (φ : CocontinuousModuleFunctor k C M C) (m : M),
      Nonempty (Retract (𝟙_ C) (φ.obj.functor.obj m)) := by
  obtain ⟨n, r, hr, hrep⟩ := IsIndFiniteSemisimple.exists_finite_simple_family k (M := M)
  have := Abelian.hasFiniteBiproducts (C := M)
  let f : ULift.{v} (Fin n) → M := fun s => r s.down
  let g := ⨁ f
  have : IsFinitelyPresentable.{v} g :=
    isFinitelyPresentable_of_cofan (biproduct.isColimit f) fun s =>
      IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hr s.down)
  have hkill : ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ⊵ₗ g = 0 → Kills M e := fun e he m => by
    obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨a⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) m
    have := (hMl (𝟙_ C)).preservesColimits
    have := (hMl (𝟙_ C)).additive
    rw [← cancel_epi (𝟙_ C ⊴ₗ a.hom), comp_zero]
    refine (isColimitOfPreserves (MonoidalLeftAction.actionLeft M (𝟙_ C)) hc).hom_ext fun ⟨i⟩ => ?_
    obtain ⟨s, ⟨b⟩⟩ := hrep _ (hS i)
    change 𝟙_ C ⊴ₗ c.inj i ≫ 𝟙_ C ⊴ₗ a.hom ≫ e ⊵ₗ m = 𝟙_ C ⊴ₗ c.inj i ≫ 0
    rw [← MonoidalLeftAction.actionHomRight_comp_assoc, comp_zero,
      MonoidalLeftAction.action_exchange]
    have hs : e ⊵ₗ S i = 0 := by
      let p : g ⟶ S i := biproduct.π f ⟨s⟩ ≫ b.hom
      let j : S i ⟶ g := b.inv ≫ biproduct.ι f ⟨s⟩
      have hjp : j ≫ p = 𝟙 _ := by simp [j, p, f]
      rw [← Category.comp_id (e ⊵ₗ S i), ← MonoidalLeftAction.actionHomRight_id, ← hjp,
        MonoidalLeftAction.actionHomRight_comp, ← Category.assoc,
        ← MonoidalLeftAction.action_exchange, Category.assoc, he]
      simp
    rw [hs, zero_comp]
  obtain ⟨U, adj, -, -, -⟩ := exists_internalHom hMr hMl g
  let o := InternalEnd.one adj
  obtain ⟨p, hp⟩ := IsIndFiniteSemisimple.exists_retraction_of_mono k (kernel.ι o)
  have he₀ : Kills M (p ≫ kernel.ι o) := hkill _ (by
    have h0 : (p ≫ kernel.ι o ≫ o) ⊵ₗ g ≫ InternalEnd.ev adj g = 0 := by
      have := (hMr g).additive
      rw [kernel.condition, comp_zero]
      exact (congrArg (· ≫ InternalEnd.ev adj g)
        ((MonoidalLeftAction.actionRight C g).map_zero _ _)).trans zero_comp
    rw [← Category.assoc p, MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
      InternalEnd.one_ev] at h0
    exact (cancel_mono (λₗ[C] g).hom).1 (h0.trans zero_comp.symm))
  have hmax : ∀ e : 𝟙_ C ⟶ 𝟙_ C, Kills M e → e ≫ p ≫ kernel.ι o = e := fun e he => by
    have h : e ≫ o = 0 := InternalEnd.ext adj (by
      have := (hMr g).additive
      rw [MonoidalLeftAction.comp_actionHomLeft, he g, zero_comp]
      exact congrArg (· ≫ InternalEnd.ev adj g)
        ((MonoidalLeftAction.actionRight C g).map_zero _ _).symm)
    rw [← kernel.lift_ι _ e h, Category.assoc, reassoc_of% hp]
  obtain ⟨c, hc⟩ := hC _ fun X => app_eq_of_simple (k := k)
    (⟨fun X => leftScalar (p ≫ kernel.ι o) X, fun _ _ f => leftScalar_naturality _ f⟩ : 𝟭 C ⟶ 𝟭 C)
    (⟨fun X => rightScalar (p ≫ kernel.ι o) X, fun _ _ f => rightScalar_naturality _ f⟩)
    (fun S hS =>
      have := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) S hS
      leftScalar_eq_rightScalar hMl he₀ hmax S) X
  refine CocontinuousModuleFunctor.exists_retract_unit (k := k) hMr hMl g fun e he => ?_
  obtain ⟨m, hm⟩ := hM
  have hc0 : c = 0 := by
    by_contra hne
    refine hm ((IsZero.iff_id_eq_zero m).2 ?_)
    have := (hMr m).additive
    have := (hMr m).linear
    have h2 : (c • 𝟙 (𝟙_ C)) ⊵ₗ m = c • 𝟙 _ :=
      ((MonoidalLeftAction.actionRight C m).map_smul c _).trans
        (congrArg (c • ·) ((MonoidalLeftAction.actionRight C m).map_id _))
    have h3 := he₀ m
    rw [← hc, h2, smul_eq_zero_iff_right hne] at h3
    have h4 := (λₗ[C] m).inv ≫= h3 =≫ (λₗ[C] m).hom
    simpa using h4
  rw [← hmax e (hkill e he), ← hc, hc0, zero_smul, comp_zero]

end BraidedDualizability.Objects
