import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Types.Basic


namespace Aliases.CategoryD

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w₂ v₁ v₂ u₁ u₂ v u


theorem isIso_iff_exists_inverse {A : Type u} [Category.{v} A] {X Y : A} (f : X ⟶ Y) :
    (IsIso f ↔ ∃ g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) ∧
      (Nonempty (X ≅ Y) ↔ ∃ (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) :=
  ⟨⟨fun h => h.out, fun h => ⟨h⟩⟩,
    ⟨fun ⟨e⟩ => ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩,
      fun ⟨f, g, h₁, h₂⟩ => ⟨⟨f, g, h₁, h₂⟩⟩⟩⟩

theorem isIso_iff_exists_inverse_value :
    ∃ u : (Bool : Type) ≅ Bool, IsIso u.hom ∧ u.hom ≠ 𝟙 Bool := by
  refine ⟨Equiv.toIso (Equiv.swap true false), inferInstance, fun h => ?_⟩
  have := ConcreteCategory.congr_hom h true
  simp at this


section Lax

open Bicategory

theorem nonempty_laxTrans_iff {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] (F G : Pseudofunctor B C) :
    Nonempty (Lax.LaxTrans F.toLax G.toLax) ↔
      ∃ (σ : ∀ a : B, F.obj a ⟶ G.obj a)
        (σf : ∀ {a b : B} (f : a ⟶ b), σ a ≫ G.map f ⟶ F.map f ≫ σ b),
        (∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
          σf f ≫ F.map₂ η ▷ σ b = σ a ◁ G.map₂ η ≫ σf g) ∧
        (∀ a : B, σ a ◁ (G.mapId a).inv ≫ σf (𝟙 a) =
          (Bicategory.rightUnitor (σ a)).hom ≫ (Bicategory.leftUnitor (σ a)).inv ≫
            (F.mapId a).inv ▷ σ a) ∧
        (∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
          σ a ◁ (G.mapComp f g).inv ≫ σf (f ≫ g) =
            (Bicategory.associator (σ a) (G.map f) (G.map g)).inv ≫ σf f ▷ G.map g ≫
              (Bicategory.associator (F.map f) (σ b) (G.map g)).hom ≫ F.map f ◁ σf g ≫
              (Bicategory.associator (F.map f) (F.map g) (σ c)).inv ≫
              (F.mapComp f g).inv ▷ σ c) := by
  constructor
  · rintro ⟨σ⟩
    exact ⟨σ.app, fun f => σ.naturality f, fun η => σ.naturality_naturality η,
      fun a => σ.naturality_id a, fun f g => σ.naturality_comp f g⟩
  · rintro ⟨σ, σf, h₁, h₂, h₃⟩
    exact ⟨⟨σ, σf, h₁, h₂, h₃⟩⟩

end Lax


theorem leftAdjointMate_iff_selinger {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A B : C} [HasLeftDual A] [HasLeftDual B] (f : A ⟶ B) (g : (ᘁB) ⟶ (ᘁA)) :
    (g = (ᘁf) ↔ A ◁ g ≫ ε_ (ᘁA) A = f ▷ (ᘁB) ≫ ε_ (ᘁB) B) ∧
      (g = (ᘁf) ↔ η_ (ᘁB) B ≫ g ▷ B = η_ (ᘁA) A ≫ (ᘁA) ◁ f) := by
  refine ⟨⟨fun h => by subst h; exact leftAdjointMate_comp_evaluation f, fun h => ?_⟩,
    ⟨fun h => by subst h; exact coevaluation_comp_leftAdjointMate f, fun h => ?_⟩⟩
  · have := congrArg (tensorLeftHomEquiv (ᘁB) (ᘁA) A (𝟙_ C)) h
    rw [tensorLeftHomEquiv_whiskerLeft_comp_evaluation,
      tensorLeftHomEquiv_whiskerRight_comp_evaluation] at this
    exact (cancel_mono _).1 this
  · have := congrArg (tensorRightHomEquiv _ (ᘁB) _ _).symm h
    rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
      tensorRightHomEquiv_symm_coevaluation_comp_whiskerLeft] at this
    exact (cancel_epi _).1 this

theorem rightAdjointMate_iff_egno {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}
    (f : X ⟶ Y) :
    (∀ [HasRightDual X] [HasRightDual Y],
      (fᘁ) = (ρ_ (Yᘁ)).inv ≫ (Yᘁ) ◁ η_ X (Xᘁ) ≫ (α_ (Yᘁ) X (Xᘁ)).inv ≫
        ((Yᘁ) ◁ f) ▷ (Xᘁ) ≫ ε_ Y (Yᘁ) ▷ (Xᘁ) ≫ (λ_ (Xᘁ)).hom) ∧
    (∀ [HasLeftDual X] [HasLeftDual Y],
      (ᘁf) = (λ_ (ᘁY)).inv ≫ η_ (ᘁX) X ▷ (ᘁY) ≫ (α_ (ᘁX) X (ᘁY)).hom ≫
        (ᘁX) ◁ (f ▷ (ᘁY)) ≫ (ᘁX) ◁ ε_ (ᘁY) Y ≫ (ρ_ (ᘁX)).hom) ∧
    (∀ [HasRightDual X] [HasRightDual Y] (g : Yᘁ ⟶ Xᘁ),
      (g = (fᘁ) ↔ g ▷ X ≫ ε_ X (Xᘁ) = (Yᘁ) ◁ f ≫ ε_ Y (Yᘁ)) ∧
        (g = (fᘁ) ↔ η_ Y (Yᘁ) ≫ Y ◁ g = η_ X (Xᘁ) ≫ f ▷ (Xᘁ))) := by
  refine ⟨fun {_ _} => ?_, fun {_ _} => ?_, fun {_ _} g => ⟨⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · simp only [rightAdjointMate, associator_inv_naturality_middle_assoc]
  · simp only [leftAdjointMate, associator_naturality_middle_assoc]
  · subst h; exact rightAdjointMate_comp_evaluation f
  · have := congrArg (tensorRightHomEquiv (Yᘁ) X (Xᘁ) (𝟙_ C)) h
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
      tensorRightHomEquiv_whiskerLeft_comp_evaluation] at this
    exact (cancel_mono _).1 this
  · subst h; exact coevaluation_comp_rightAdjointMate f
  · have := congrArg (tensorLeftHomEquiv _ Y (Yᘁ) _).symm h
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
      tensorLeftHomEquiv_symm_coevaluation_comp_whiskerRight] at this
    exact (cancel_epi _).1 this


theorem nonempty_isLimit_binaryFan_iff {C : Type u} [Category.{v} C] {A B : C}
    (s : BinaryFan A B) :
    Nonempty (IsLimit s) ↔
      ∀ (Z : C) (f : Z ⟶ A) (g : Z ⟶ B), ∃! h : Z ⟶ s.pt, h ≫ s.fst = f ∧ h ≫ s.snd = g := by
  constructor
  · rintro ⟨t⟩ Z f g
    obtain ⟨l, hl⟩ := BinaryFan.IsLimit.lift' t f g
    exact ⟨l, hl, fun m hm =>
      BinaryFan.IsLimit.hom_ext t (hm.1.trans hl.1.symm) (hm.2.trans hl.2.symm)⟩
  · intro hu
    exact ⟨BinaryFan.IsLimit.mk s (fun f g => (hu _ f g).exists.choose)
      (fun f g => (hu _ f g).exists.choose_spec.1) (fun f g => (hu _ f g).exists.choose_spec.2)
      (fun f g _ h₁ h₂ => (hu _ f g).unique ⟨h₁, h₂⟩ (hu _ f g).exists.choose_spec)⟩

theorem nonempty_isLimit_binaryFan_iff_value {C : Type u} [Category.{v} C] {A B Z : C}
    [HasBinaryProduct A B] [HasBinaryProduct A A] (f : Z ⟶ A) (g : Z ⟶ B) :
    (∀ h : Z ⟶ prod A B, h ≫ prod.fst = f ∧ h ≫ prod.snd = g ↔ h = prod.lift f g) ∧
      diag A = prod.lift (𝟙 A) (𝟙 A) :=
  ⟨fun h => ⟨fun ⟨h₁, h₂⟩ => prod.hom_ext (by rw [h₁, prod.lift_fst])
      (by rw [h₂, prod.lift_snd]),
    fun e => e ▸ ⟨prod.lift_fst f g, prod.lift_snd f g⟩⟩, rfl⟩


lemma hasProduct_iff_exists {C : Type u} [Category.{v} C] {n : ℕ} (G : Fin n → C) :
    HasProduct G ↔ ∃ (P : C) (π : ∀ i, P ⟶ G i),
      ∀ (H : C) (f : ∀ i, H ⟶ G i), ∃! h : H ⟶ P, ∀ i, h ≫ π i = f i := by
  constructor
  · intro _
    refine ⟨∏ᶜ G, Pi.π G, fun H f => ⟨Pi.lift f, fun i => Pi.lift_π f i, fun h hh => ?_⟩⟩
    exact Pi.hom_ext _ _ fun i => by simpa using hh i
  · rintro ⟨P, π, hu⟩
    exact ⟨⟨⟨Fan.mk P π, Fan.IsLimit.mk _ (fun s => (hu s.pt s.proj).exists.choose)
      (fun s i => (hu s.pt s.proj).exists.choose_spec i)
      (fun s m hm => (hu s.pt s.proj).unique hm (hu s.pt s.proj).exists.choose_spec)⟩⟩⟩

theorem hasFiniteProducts_iff (C : Type u) [Category.{v} C] :
    (HasFiniteProducts C ↔ ∀ (n : ℕ) (G : Fin n → C), ∃ (P : C) (π : ∀ i, P ⟶ G i),
      ∀ (H : C) (f : ∀ i, H ⟶ G i), ∃! h : H ⟶ P, ∀ i, h ≫ π i = f i) ∧
      (HasFiniteProducts C → HasTerminal C) := by
  refine ⟨⟨fun _ n G => (hasProduct_iff_exists G).1 inferInstance, fun h => ?_⟩,
    fun _ => inferInstance⟩
  refine ⟨fun n => ⟨fun K => ?_⟩⟩
  have := (hasProduct_iff_exists (K.obj ∘ Discrete.mk)).2 (h n _)
  exact hasLimit_of_iso Discrete.natIsoFunctor.symm


lemma indecomposable_of_idempotents {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] (X : C) (h0 : ¬IsZero X)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Indecomposable X := by
  refine ⟨h0, fun Y Z i => ?_⟩
  have he : (i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv) ≫ (i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv)
      = i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv := by simp
  rcases h _ he with h' | h'
  · left
    have hY : biprod.inl ≫ i.inv ≫ (i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv) ≫ i.hom ≫
        biprod.fst = 𝟙 Y := by simp
    rw [h'] at hY
    exact (IsZero.iff_id_eq_zero Y).2 (by simpa using hY.symm)
  · right
    have hZ : biprod.inr ≫ i.inv ≫ (i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv) ≫ i.hom ≫
        biprod.snd = 0 := by simp
    rw [h'] at hZ
    exact (IsZero.iff_id_eq_zero Z).2 (by simpa using hZ)

lemma idempotents_of_indecomposable {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] [IsIdempotentComplete C] {X : C} (hX : Indecomposable X)
    (p : X ⟶ X) (hp : p ≫ p = p) : p = 0 ∨ p = 𝟙 X := by
  obtain ⟨Y, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split X p hp
  obtain ⟨Y', i', e', h₁', h₂'⟩ :=
    IsIdempotentComplete.idempotents_split X (𝟙 X - p) (Idempotents.idem_of_id_sub_idem p hp)
  have hi : i ≫ p = i := by rw [← h₂, reassoc_of% h₁]
  have hi' : i' ≫ (𝟙 X - p) = i' := by rw [← h₂', reassoc_of% h₁']
  have he : (𝟙 X - p) ≫ e' = e' := by rw [← h₂', Category.assoc, h₁', Category.comp_id]
  have he' : p ≫ e = e := by rw [← h₂, Category.assoc, h₁, Category.comp_id]
  have hp0 : p ≫ (𝟙 X - p) = 0 := by simp [hp]
  have hp1 : (𝟙 X - p) ≫ p = 0 := by simp [hp]
  have hie : i ≫ e' = 0 := by
    calc i ≫ e' = i ≫ (p ≫ (𝟙 X - p)) ≫ e' := by
          rw [Category.assoc, he, ← Category.assoc, hi]
      _ = 0 := by rw [hp0, zero_comp, comp_zero]
  have hie' : i' ≫ e = 0 := by
    calc i' ≫ e = i' ≫ ((𝟙 X - p) ≫ p) ≫ e := by
          rw [Category.assoc, he', ← Category.assoc, hi']
      _ = 0 := by rw [hp1, zero_comp, comp_zero]
  have iso : X ≅ Y ⊞ Y' :=
    { hom := biprod.lift e e'
      inv := biprod.desc i i'
      hom_inv_id := by simp [h₂, h₂']
      inv_hom_id := by ext <;> simp [h₁, h₁', hie, hie'] }
  rcases hX.2 Y Y' iso with hY | hY'
  · left
    rw [← h₂, hY.eq_of_tgt e 0, zero_comp]
  · right
    have : 𝟙 X - p = 0 := by rw [← h₂', hY'.eq_of_tgt e' 0, zero_comp]
    exact (sub_eq_zero.1 this).symm

theorem indecomposable_iff_idempotents {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] [IsIdempotentComplete C] (X : C) :
    (Indecomposable X ↔
        ¬IsZero X ∧ ¬∃ Y Z : C, ¬IsZero Y ∧ ¬IsZero Z ∧ Nonempty (X ≅ Y ⊞ Z)) ∧
      (Indecomposable X ↔ ¬IsZero X ∧ ∀ p : X ⟶ X, p ≫ p = p → p = 0 ∨ p = 𝟙 X) := by
  refine ⟨⟨fun h => ⟨h.1, fun ⟨Y, Z, hY, hZ, ⟨i⟩⟩ => (h.2 Y Z i).elim hY hZ⟩,
    fun ⟨h0, h⟩ => ⟨h0, fun Y Z i => ?_⟩⟩,
    ⟨fun h => ⟨h.1, fun p hp => idempotents_of_indecomposable h p hp⟩,
      fun ⟨h0, h⟩ => indecomposable_of_idempotents X h0 h⟩⟩
  exact or_iff_not_imp_left.2 fun hY =>
    Classical.byContradiction fun hZ => h ⟨Y, Z, hY, hZ, ⟨i⟩⟩

theorem indecomposable_iff_idempotents_value {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] (X Z : C) [Simple X] (hZ : IsZero Z) :
    Indecomposable X ∧ ¬Indecomposable Z :=
  ⟨indecomposable_of_simple X, fun h => h.1 hZ⟩


theorem nonempty_linear_iff_bilinear (k : Type w₁) [Field k] (C : Type u) [Category.{v} C] :
    (∃ P : Preadditive C, letI := P; Nonempty (Linear k C)) ↔
      ∃ A : ∀ X Y : C, AddCommGroup (X ⟶ Y), letI := A;
        ∃ M : ∀ X Y : C, Module k (X ⟶ Y), letI := M;
          ∀ X Y Z : C, ∃ b : (X ⟶ Y) →ₗ[k] (Y ⟶ Z) →ₗ[k] (X ⟶ Z),
            ∀ (f : X ⟶ Y) (g : Y ⟶ Z), b f g = f ≫ g := by
  constructor
  · rintro ⟨P, ⟨L⟩⟩
    exact ⟨P.homGroup, L.homModule, fun X Y Z => ⟨Linear.comp X Y Z, fun _ _ => rfl⟩⟩
  · rintro ⟨A, M, h⟩
    choose b hb using h
    let P : Preadditive C :=
      { homGroup := A
        add_comp := fun X Y Z f f' g => by
          rw [← hb, ← hb, ← hb, map_add, LinearMap.add_apply]
        comp_add := fun X Y Z f g g' => by
          rw [← hb, ← hb, ← hb, map_add] }
    let L : Linear k C :=
      { homModule := M
        smul_comp := fun X Y Z r f g => by
          rw [← hb, ← hb, map_smul, LinearMap.smul_apply]
        comp_smul := fun X Y Z f r g => by
          rw [← hb, ← hb, map_smul] }
    exact ⟨P, ⟨L⟩⟩

theorem nonempty_linear_iff_bilinear_value :
    (((1 / 2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ)).hom 1 = 1 / 2) ∧
      ((1 / 2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ)) ≫ ((2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ)) =
        𝟙 (ModuleCat.of ℚ ℚ) := by
  refine ⟨by simp, ?_⟩
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  norm_num


theorem monad_algebra_iff {C : Type u} [Category.{v} C] (T : Monad C) (X : C)
    (ξ : T.obj X ⟶ X) :
    (∃ A : T.Algebra, (⟨A.A, A.a⟩ : Σ Y : C, T.obj Y ⟶ Y) = ⟨X, ξ⟩) ↔
      T.η.app X ≫ ξ = 𝟙 X ∧ T.map ξ ≫ ξ = T.μ.app X ≫ ξ := by
  constructor
  · rintro ⟨⟨A, a, hu, ha⟩, h⟩
    cases h
    exact ⟨hu, ha.symm⟩
  · rintro ⟨hu, ha⟩
    exact ⟨⟨X, ξ, hu, ha.symm⟩, rfl⟩

theorem monad_algebra_iff_value {C : Type u} [Category.{v} C] (A : (Monad.id C).Algebra) :
    A.a = 𝟙 A.A :=
  (Category.id_comp A.a).symm.trans A.unit


theorem monObj_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C] (R : C) :
    (Nonempty (MonObj R) ↔ ∃ (μ : R ⊗ R ⟶ R) (η : 𝟙_ C ⟶ R),
      μ ▷ R ≫ μ = (α_ R R R).hom ≫ R ◁ μ ≫ μ ∧ η ▷ R ≫ μ = (λ_ R).hom ∧
        R ◁ η ≫ μ = (ρ_ R).hom) ∧
    (Nonempty (MonObj R) ↔ ∃ M : Mon C, M.X = R) ∧
    (∀ [BraidedCategory C] [MonObj R],
      IsCommMonObj R ↔ (β_ R R).hom ≫ MonObj.mul = MonObj.mul) := by
  refine ⟨⟨fun ⟨m⟩ => ⟨m.mul, m.one, m.mul_assoc, m.one_mul, m.mul_one⟩,
    fun ⟨μ, η, ha, hl, hr⟩ => ⟨⟨η, μ, hl, hr, ha⟩⟩⟩,
    ⟨fun ⟨m⟩ => ⟨⟨R⟩, rfl⟩, fun ⟨M, h⟩ => h ▸ ⟨M.mon⟩⟩,
    fun {_ _} => ⟨fun h => h.mul_comm, fun h => ⟨h⟩⟩⟩

end Aliases.CategoryD
