/-
Colours for counting arguments in skein modules, along a semilinear equivalence of ribbon
categories.
-/
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Colours
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Pivotal.BraidedMate
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Colours for counting along a semilinear equivalence

Let `F : C ⥤ D` be a braided monoidal equivalence of ribbon categories over `R` that preserves
the twists and is semilinear along an automorphism `σ` of `R`.  If `D` has colours for counting,
so has `C`.

The diagrams in the conditions are composites of braidings, twists, evaluations and
coevaluations.  A morphism of `C` *intertwines* with one of `D`, along isomorphisms of their
ends, when `F` carries the one to the other; each of these building blocks intertwines, and so
does every composite of them.

## Main statement

* `Canon.Skein.SkeinColours.nonempty_of_equivalence`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon.Skein

universe w v₁ v₂ u₁ u₂

namespace Transfer

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)

/-- The functor carries `f` to `g` along isomorphisms of their ends. -/
def Intertwines {X Y : C} {A B : D} (e : F.obj X ≅ A) (e' : F.obj Y ≅ B) (f : X ⟶ Y)
    (g : A ⟶ B) : Prop :=
  F.map f ≫ e'.hom = e.hom ≫ g

variable {F} {X Y Z X' Y' : C} {A B A₀ A' B' : D}

theorem Intertwines.id (e : F.obj X ≅ A) : Intertwines F e e (𝟙 X) (𝟙 A) := by
  simp [Intertwines]

theorem Intertwines.comp {e : F.obj X ≅ A} {e' : F.obj Y ≅ B} {e'' : F.obj Z ≅ A₀}
    {f : X ⟶ Y} {f' : Y ⟶ Z} {g : A ⟶ B} {g' : B ⟶ A₀} (h : Intertwines F e e' f g)
    (h' : Intertwines F e' e'' f' g') : Intertwines F e e'' (f ≫ f') (g ≫ g') := by
  rw [Intertwines, F.map_comp, Category.assoc, h', ← Category.assoc, h, Category.assoc]

theorem Intertwines.inv {e : F.obj X ≅ A} {e' : F.obj Y ≅ B} {f : X ≅ Y} {g : A ≅ B}
    (h : Intertwines F e e' f.hom g.hom) : Intertwines F e' e f.inv g.inv := by
  rw [Intertwines, ← cancel_epi (F.map f.hom), ← F.map_comp_assoc, f.hom_inv_id, F.map_id,
    Category.id_comp, reassoc_of% h, g.hom_inv_id, Category.comp_id]

variable (F) in
/-- The morphisms of `C` as morphisms of `D`, along isomorphisms of their ends. -/
def homEquiv [F.Full] [F.Faithful] (e : F.obj X ≅ A) (e' : F.obj Y ≅ B) :
    (X ⟶ Y) ≃ (A ⟶ B) where
  toFun f := e.inv ≫ F.map f ≫ e'.hom
  invFun g := F.preimage (e.hom ≫ g ≫ e'.inv)
  left_inv f := F.map_injective (by simp)
  right_inv g := by simp

theorem intertwines_iff [F.Full] [F.Faithful] {e : F.obj X ≅ A} {e' : F.obj Y ≅ B}
    {f : X ⟶ Y} {g : A ⟶ B} : Intertwines F e e' f g ↔ homEquiv F e e' f = g :=
  (Iso.inv_comp_eq e).symm

theorem intertwines_homEquiv [F.Full] [F.Faithful] (e : F.obj X ≅ A) (e' : F.obj Y ≅ B)
    (g : A ⟶ B) : Intertwines F e e' ((homEquiv F e e').symm g) g :=
  intertwines_iff.2 ((homEquiv F e e').apply_symm_apply g)

section Monoidal

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]

variable (F) in
/-- The comparison of a tensor product. -/
def tensorIso (e : F.obj X ≅ A) (e' : F.obj Y ≅ B) : F.obj (X ⊗ Y) ≅ A ⊗ B :=
  (Functor.Monoidal.μIso F X Y).symm ≪≫ (e ⊗ᵢ e')

@[simp]
theorem tensorIso_hom (e : F.obj X ≅ A) (e' : F.obj Y ≅ B) :
    (tensorIso F e e').hom = δ F X Y ≫ (e.hom ⊗ₘ e'.hom) :=
  rfl

variable (F) in
/-- The comparison of the unit. -/
def unitIso : F.obj (𝟙_ C) ≅ 𝟙_ D :=
  (Functor.Monoidal.εIso F).symm

@[simp]
theorem unitIso_hom : (unitIso F).hom = η F :=
  rfl

theorem Intertwines.tensor {a : F.obj X ≅ A} {b : F.obj Y ≅ B} {a' : F.obj X' ≅ A'}
    {b' : F.obj Y' ≅ B'} {f : X ⟶ X'} {g : A ⟶ A'} {f' : Y ⟶ Y'} {g' : B ⟶ B'}
    (h : Intertwines F a a' f g) (h' : Intertwines F b b' f' g') :
    Intertwines F (tensorIso F a b) (tensorIso F a' b') (f ⊗ₘ f') (g ⊗ₘ g') := by
  rw [Intertwines] at h h' ⊢
  simp only [tensorIso_hom, Category.assoc]
  rw [tensorHom_comp_tensorHom, ← h, ← h', ← tensorHom_comp_tensorHom,
    ← Category.assoc, ← Category.assoc, ← Functor.OplaxMonoidal.δ_natural]

theorem Intertwines.whiskerLeft (a : F.obj X' ≅ A') {b : F.obj X ≅ A} {b' : F.obj Y ≅ B}
    {f : X ⟶ Y} {g : A ⟶ B} (h : Intertwines F b b' f g) :
    Intertwines F (tensorIso F a b) (tensorIso F a b') (X' ◁ f) (A' ◁ g) := by
  simpa only [id_tensorHom] using (Intertwines.id a).tensor h

theorem Intertwines.whiskerRight {a : F.obj X ≅ A} {a' : F.obj Y ≅ B} (b : F.obj X' ≅ A')
    {f : X ⟶ Y} {g : A ⟶ B} (h : Intertwines F a a' f g) :
    Intertwines F (tensorIso F a b) (tensorIso F a' b) (f ▷ X') (g ▷ A') := by
  simpa only [tensorHom_id] using h.tensor (Intertwines.id b)

theorem intertwines_associator (a : F.obj X ≅ A) (b : F.obj Y ≅ B) (c : F.obj Z ≅ A₀) :
    Intertwines F (tensorIso F (tensorIso F a b) c) (tensorIso F a (tensorIso F b c))
      (α_ X Y Z).hom (α_ A B A₀).hom := by
  rw [Intertwines, Functor.Monoidal.map_associator]
  simp only [tensorIso_hom, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  congr 1
  simp [tensorHom_def, whisker_exchange_assoc]

theorem intertwines_leftUnitor (a : F.obj X ≅ A) :
    Intertwines F (tensorIso F (unitIso F) a) a (λ_ X).hom (λ_ A).hom := by
  rw [Intertwines, Functor.Monoidal.map_leftUnitor, tensorIso_hom, unitIso_hom, tensorHom_def]
  simp only [Category.assoc, leftUnitor_naturality]

theorem intertwines_rightUnitor (a : F.obj X ≅ A) :
    Intertwines F (tensorIso F a (unitIso F)) a (ρ_ X).hom (ρ_ A).hom := by
  rw [Intertwines, Functor.Monoidal.map_rightUnitor, tensorIso_hom, unitIso_hom, tensorHom_def']
  simp only [Category.assoc, rightUnitor_naturality]

variable [RightRigidCategory C] [RightRigidCategory D]

/-- The exact pairing that the comparison of `X` gives `A` and the image of `Xᘁ`. -/
@[reducible]
def imagePairing (e : F.obj X ≅ A) : ExactPairing A (F.obj (Xᘁ : C)) :=
  @exactPairingCongrLeft D _ _ A (F.obj X) (F.obj (Xᘁ : C))
    (Functor.Monoidal.mapExactPairing F X (Xᘁ : C)) e.symm

/-- The comparison of a dual object. -/
def dualIso (e : F.obj X ≅ A) : F.obj (Xᘁ : C) ≅ (Aᘁ : D) :=
  rightDualIso (imagePairing e) HasRightDual.exact

theorem dualIso_comp_evaluation (e : F.obj X ≅ A) :
    (dualIso e).hom ▷ A ≫ ε_ A Aᘁ =
      F.obj (Xᘁ : C) ◁ e.inv ≫ μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ η F := by
  let := imagePairing e
  have h := @rightAdjointMate_comp_evaluation D _ _ A A ⟨Aᘁ⟩ ⟨F.obj (Xᘁ : C)⟩ (𝟙 A)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

theorem coevaluation_comp_dualIso (e : F.obj X ≅ A) :
    (Functor.LaxMonoidal.ε F ≫ F.map (η_ X (Xᘁ : C)) ≫ δ F X (Xᘁ : C)) ≫
        e.hom ▷ F.obj (Xᘁ : C) ≫ A ◁ (dualIso e).hom = η_ A Aᘁ := by
  let := imagePairing e
  have h := @coevaluation_comp_rightAdjointMate D _ _ A A ⟨Aᘁ⟩ ⟨F.obj (Xᘁ : C)⟩ (𝟙 A)
  rw [id_whiskerRight, Category.comp_id] at h
  exact (Category.assoc _ _ _).symm.trans h

theorem Intertwines.dual {e : F.obj X ≅ A} {e' : F.obj Y ≅ B} {f : X ⟶ Y} {g : A ⟶ B}
    (h : Intertwines F e e' f g) : Intertwines F (dualIso e') (dualIso e) (rightAdjointMate f) (rightAdjointMate g) := by
  have h' : e.inv ≫ F.map f = g ≫ e'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact h
  refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := A) (X' := Aᘁ) ?_
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    dualIso_comp_evaluation, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, dualIso_comp_evaluation, μ_natural_left_assoc,
    ← F.map_comp_assoc, rightAdjointMate_comp_evaluation, F.map_comp_assoc,
    ← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h',
    MonoidalCategory.whiskerLeft_comp_assoc]

theorem intertwines_evaluation (e : F.obj X ≅ A) :
    Intertwines F (tensorIso F (dualIso e) e) (unitIso F) (ε_ X (Xᘁ : C)) (ε_ A Aᘁ) := by
  rw [Intertwines, tensorIso_hom, unitIso_hom, tensorHom_def', Category.assoc, Category.assoc,
    dualIso_comp_evaluation, ← MonoidalCategory.whiskerLeft_comp_assoc, e.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Functor.Monoidal.δ_μ_assoc]

theorem intertwines_coevaluation (e : F.obj X ≅ A) :
    Intertwines F (unitIso F) (tensorIso F e (dualIso e)) (η_ X (Xᘁ : C)) (η_ A Aᘁ) := by
  rw [Intertwines, tensorIso_hom, unitIso_hom, tensorHom_def, ← coevaluation_comp_dualIso e]
  simp only [Category.assoc, Functor.Monoidal.η_ε_assoc]

variable {κ : Type w} {obj : κ → C} {objD : κ → D}

/-- The comparison of a line of ends. -/
def endsIso (e : ∀ a, F.obj (obj a) ≅ objD a) :
    ∀ s : List (κ × Bool), F.obj (endsObject id (s.map (Prod.map obj id))) ≅
      endsObject id (s.map (Prod.map objD id))
  | [] => unitIso F
  | (a, true) :: s => tensorIso F (e a) (endsIso e s)
  | (a, false) :: s => tensorIso F (dualIso (e a)) (endsIso e s)

theorem intertwines_endsProj {C₀ : Type} {obj : C₀ → C} {objD : C₀ → D}
    (e : ∀ a, F.obj (obj a) ≅ objD a) {proj : ∀ a, obj a ⟶ obj a}
    {projD : ∀ a, objD a ⟶ objD a} (h : ∀ a, Intertwines F (e a) (e a) (proj a) (projD a)) :
    ∀ s : List (C₀ × Bool),
      Intertwines F (endsIso e s) (endsIso e s) (endsProj proj s) (endsProj projD s)
  | [] => Intertwines.id _
  | (a, true) :: s => (h a).tensor (intertwines_endsProj e h s)
  | (a, false) :: s => (h a).dual.tensor (intertwines_endsProj e h s)

end Monoidal

section Ribbon

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] [F.Braided]

omit [RightRigidCategory C] [RightRigidCategory D] in
theorem intertwines_braiding (a : F.obj X ≅ A) (b : F.obj Y ≅ B) :
    Intertwines F (tensorIso F a b) (tensorIso F b a) (β_ X Y).hom (β_ A B).hom := by
  rw [Intertwines]
  simp [Functor.map_braiding]

variable [RibbonCategory C] [RibbonCategory D]
  (hθ : ∀ X : C, F.map (RibbonCategory.twist X).hom = (RibbonCategory.twist (F.obj X)).hom)
include hθ

omit [F.Braided] in
theorem intertwines_twist (a : F.obj X ≅ A) :
    Intertwines F a a (RibbonCategory.twist X).hom (RibbonCategory.twist A).hom := by
  rw [Intertwines, hθ, RibbonCategory.twist_naturality]

theorem intertwines_leftEvaluation (a : F.obj X ≅ A) :
    Intertwines F (tensorIso F a (dualIso a)) (unitIso F) (RibbonCategory.leftEvaluation X)
      (RibbonCategory.leftEvaluation A) :=
  ((intertwines_twist hθ a).whiskerRight _).comp
    ((intertwines_braiding a _).comp (intertwines_evaluation a))

theorem intertwines_loopEndomorphism (a : F.obj X ≅ A) (b : F.obj Y ≅ B) {f : Y ⟶ Y}
    {g : B ⟶ B} (h : Intertwines F b b f g) :
    Intertwines F a a (loopEndomorphism X f) (loopEndomorphism A g) := by
  simp only [loopEndomorphism, rightPartialTrace, pivotalEvaluation_eq_leftEvaluation]
  exact (intertwines_rightUnitor a).inv.comp
    (((intertwines_coevaluation b).whiskerLeft a).comp
      ((intertwines_associator a b (dualIso b)).inv.comp
        ((((intertwines_braiding a b).comp
          ((h.whiskerRight a).comp (intertwines_braiding b a))).whiskerRight (dualIso b)).comp
          ((intertwines_associator a b (dualIso b)).comp
            (((intertwines_leftEvaluation hθ b).whiskerLeft a).comp
              (intertwines_rightUnitor a))))))

end Ribbon

section Linear

variable {R : Type w} [CommRing R] [Preadditive C] [Linear R C] [Preadditive D] [Linear R D]

theorem Intertwines.sum [F.Additive] {ι : Type*} {s : Finset ι} {e : F.obj X ≅ A}
    {e' : F.obj Y ≅ B} {f : ι → (X ⟶ Y)} {g : ι → (A ⟶ B)}
    (h : ∀ i ∈ s, Intertwines F e e' (f i) (g i)) :
    Intertwines F e e' (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Intertwines, F.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl h

variable (σ : R ≃+* R) (hσ : ∀ {X Y : C} (c : R) (f : X ⟶ Y), F.map (c • f) = σ c • F.map f)
include hσ

theorem Intertwines.smul {e : F.obj X ≅ A} {e' : F.obj Y ≅ B} {f : X ⟶ Y} {g : A ⟶ B}
    (h : Intertwines F e e' f g) (c : R) :
    Intertwines F e e' (σ.symm c • f) (c • g) := by
  rw [Intertwines, hσ, σ.apply_symm_apply, Linear.smul_comp, h, Linear.comp_smul]

theorem homEquiv_smul [F.Full] [F.Faithful] (e : F.obj X ≅ A) (e' : F.obj Y ≅ B) (c : R)
    (f : X ⟶ Y) : homEquiv F e e' (c • f) = σ c • homEquiv F e e' f := by
  simp [homEquiv, hσ]

theorem finite_hom [F.Full] [F.Faithful] [F.Additive] (e : F.obj X ≅ A) (e' : F.obj Y ≅ B)
    [Module.Finite R (A ⟶ B)] : Module.Finite R (X ⟶ Y) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := A ⟶ B)
  refine ⟨⟨S.image (homEquiv F e e').symm, eq_top_iff.2 fun f _ => ?_⟩⟩
  suffices key : ∀ g ∈ Submodule.span R (S : Set (A ⟶ B)), (homEquiv F e e').symm g ∈
      Submodule.span R ((S.image (homEquiv F e e').symm : Finset (X ⟶ Y)) : Set (X ⟶ Y)) by
    simpa using key (homEquiv F e e' f) (hS ▸ Submodule.mem_top)
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem _ hx)
  | zero =>
    convert Submodule.zero_mem _
    exact (Equiv.symm_apply_eq _).2 (by simp [homEquiv])
  | add x y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy
    refine (Equiv.symm_apply_eq _).2 ?_
    conv_lhs => rw [← (homEquiv F e e').apply_symm_apply x, ← (homEquiv F e e').apply_symm_apply y]
    simp [homEquiv, F.map_add]
  | smul c x _ hx =>
    convert Submodule.smul_mem _ (σ.symm c) hx
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [homEquiv_smul σ hσ, σ.apply_symm_apply, Equiv.apply_symm_apply]

variable [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory D] [RightRigidCategory D]
  [F.Monoidal] [F.Full] [F.Faithful] [F.Additive]

theorem endsRank_eq {C₀ : Type} {obj : C₀ → C} {objD : C₀ → D}
    (e : ∀ a, F.obj (obj a) ≅ objD a) {proj : ∀ a, obj a ⟶ obj a}
    {projD : ∀ a, objD a ⟶ objD a} (h : ∀ a, Intertwines F (e a) (e a) (proj a) (projD a))
    (s : List (C₀ × Bool)) : endsRank R proj s = endsRank R projD s := by
  let E : (endsObject id (s.map (Prod.map obj id)) ⟶ 𝟙_ C) ≃+
      (endsObject id (s.map (Prod.map objD id)) ⟶ 𝟙_ D) :=
    { homEquiv F (endsIso e s) (unitIso F) with
      map_add' := fun f g => by simp [homEquiv, F.map_add] }
  have hE : ∀ x, E (endsProj proj s ≫ x) = endsProj projD s ≫ E x := fun x =>
    intertwines_iff.1 ((intertwines_endsProj e h s).comp (intertwines_iff.2 rfl))
  let j : LinearMap.range (Linear.leftComp R (𝟙_ C) (endsProj proj s)) ≃+
      LinearMap.range (Linear.leftComp R (𝟙_ D) (endsProj projD s)) :=
    { toFun := fun x => ⟨E x, by
        obtain ⟨y, hy⟩ := x.2
        exact ⟨E y, by simp only [Linear.leftComp_apply] at hy ⊢; rw [← hE, hy]⟩⟩
      invFun := fun x => ⟨E.symm x, by
        obtain ⟨y, hy⟩ := x.2
        exact ⟨E.symm y, by
          simp only [Linear.leftComp_apply] at hy ⊢
          apply E.injective
          rw [hE, E.apply_symm_apply, E.apply_symm_apply, hy]⟩⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (E.apply_symm_apply x.1)
      map_add' := fun x y => Subtype.ext (E.map_add x.1 y.1) }
  have hr := lift_rank_eq_of_equiv_equiv σ j σ.bijective
    (fun r m => Subtype.ext (homEquiv_smul σ hσ _ _ r m.1))
  simpa only [endsRank, Module.finrank, Cardinal.toNat_lift] using congrArg Cardinal.toNat hr

theorem graphStateCount_eq {C₀ : Type} {obj : C₀ → C} {objD : C₀ → D}
    (e : ∀ a, F.obj (obj a) ≅ objD a) {proj : ∀ a, obj a ⟶ obj a}
    {projD : ∀ a, objD a ⟶ objD a} (h : ∀ a, Intertwines F (e a) (e a) (proj a) (projD a))
    (colours : ℕ → Finset C₀) {V E : Type} [Fintype V] [Fintype E]
    (ends : V → List (E × Bool)) (N : ℕ) :
    graphStateCount R proj colours ends N = graphStateCount R projD colours ends N := by
  simp only [graphStateCount, endsRank_eq σ hσ e h]

end Linear

end Transfer

open Transfer

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D]
  [RightRigidCategory D] [BraidedCategory D] [RibbonCategory D]
  {R : Type w} [CommRing R] [Linear R C] [Linear R D]

/-- Colours for counting pass along a semilinear equivalence of ribbon categories that preserves
the twists.

The level of an object of `C` is the least level of an object isomorphic to its image, so that
nothing is asked of the level function of `D` under isomorphisms. -/
theorem SkeinColours.nonempty_of_equivalence (F : C ⥤ D) [F.Braided] [F.IsEquivalence]
    [F.Additive] (σ : R ≃+* R)
    (hσ : ∀ {X Y : C} (c : R) (f : X ⟶ Y), F.map (c • f) = σ c • F.map f)
    (hθ : ∀ X : C, F.map (RibbonCategory.twist X).hom = (RibbonCategory.twist (F.obj X)).hom)
    (h : SkeinColours D R) : Nonempty (SkeinColours C R) := by
  let obj : h.Colour → C := fun a => F.objPreimage (h.obj a)
  let e : ∀ a, F.obj (obj a) ≅ h.obj a := fun a => F.objObjPreimageIso (h.obj a)
  let proj : ∀ a, obj a ⟶ obj a := fun a => (homEquiv F (e a) (e a)).symm (h.proj a)
  have hproj : ∀ a, Intertwines F (e a) (e a) (proj a) (h.proj a) := fun a =>
    intertwines_homEquiv _ _ _
  let lvl : C → ℕ := fun X => sInf {n | ∃ Y : D, Nonempty (F.obj X ≅ Y) ∧ h.lvl Y = n}
  have hle : ∀ {X : C} {Y : D}, (F.obj X ≅ Y) → lvl X ≤ h.lvl Y := fun i =>
    Nat.sInf_le ⟨_, ⟨i⟩, rfl⟩
  have hmin : ∀ X : C, ∃ Y : D, Nonempty (F.obj X ≅ Y) ∧ h.lvl Y = lvl X := fun X =>
    Nat.sInf_mem (s := {n | ∃ Y : D, Nonempty (F.obj X ≅ Y) ∧ h.lvl Y = n})
      ⟨_, F.obj X, ⟨Iso.refl _⟩, rfl⟩
  choose best hbest hlvl using hmin
  have hz : ∀ {X Y : C} {A B : D} (i : F.obj X ≅ A) (i' : F.obj Y ≅ B) {f : X ⟶ Y} {g : A ⟶ B},
      Intertwines F i i' f g → (f = 0 ↔ g = 0) := fun i i' f g hi => by
    rw [intertwines_iff] at hi
    rw [← hi, ← (homEquiv F i i').injective.eq_iff]
    simp [homEquiv]
  refine ⟨{
    Colour := h.Colour
    obj := obj
    proj := proj
    colours := h.colours
    lvl := lvl
    lvl_endsObject := fun s => ?_
    colours_mono := h.colours_mono
    lvl_obj := fun N a ha => (hle (e a)).trans (h.lvl_obj N a ha)
    exists_proj_comp := fun a => ?_
    exists_decomposition := fun X => ?_
    finite_hom := fun X Y =>
      haveI := h.finite_hom (F.obj X) (F.obj Y)
      Transfer.finite_hom σ hσ (Iso.refl (F.obj X)) (Iso.refl (F.obj Y))
    smul_eq_zero := fun c f hf => ?_
    scalar_bijective := ?_
    exists_pairing := fun {X} ψ hψ => ?_
    exists_loops := ?_
    one_le_stateCount := fun p ends hp N => ?_
    exists_frequently_stateCount_le := fun p₁ p₂ ends₁ ends₂ h₁ h₂ c₁ c₂ hb k => ?_ }⟩
  · have key := hle (endsIso (obj := id) (objD := best) (fun X => (hbest X).some) s)
    rw [Prod.map_id, List.map_id] at key
    refine key.trans ((h.lvl_endsObject _).trans (le_of_eq ?_))
    simp [List.map_map, Function.comp_def, hlvl]
  · obtain ⟨r, hr, hcomp⟩ := h.exists_proj_comp a
    refine ⟨σ.symm r, by simpa using hr, ?_⟩
    refine (homEquiv F (e a) (e a)).injective ?_
    rw [intertwines_iff.1 ((hproj a).comp (hproj a)),
      intertwines_iff.1 ((hproj a).smul σ hσ r), hcomp]
  · obtain ⟨c, m, a, p, i, hc, ha, hd⟩ := h.exists_decomposition (best X)
    let b := (hbest X).some
    refine ⟨σ.symm c, m, a, fun k => (homEquiv F b (e (a k))).symm (p k),
      fun k => (homEquiv F (e (a k)) b).symm (i k), by simpa using hc,
      fun k => hlvl X ▸ ha k, (homEquiv F b b).injective ?_⟩
    rw [intertwines_iff.1 ((Intertwines.id b).smul σ hσ c),
      intertwines_iff.1 (Intertwines.sum fun k _ => (intertwines_homEquiv b _ (p k)).comp
        ((hproj (a k)).comp (intertwines_homEquiv _ b (i k)))), hd]
  · have hf' : F.map (c • f) = 0 := by rw [hf, F.map_zero]
    rw [hσ] at hf'
    exact (h.smul_eq_zero _ _ hf').imp (by simp) fun h0 => F.map_injective (h0.trans (F.map_zero _ _).symm)
  · have hs : (fun c : R => c • 𝟙 (𝟙_ C)) = (homEquiv F (unitIso F) (unitIso F)).symm ∘
        (fun c : R => c • 𝟙 (𝟙_ D)) ∘ σ := funext fun c => by
      rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply,
        ← intertwines_iff]
      simpa using (Intertwines.id (unitIso F)).smul σ hσ (σ c)
    rw [hs]
    exact (Equiv.bijective _).comp (h.scalar_bijective.comp σ.bijective)
  · obtain ⟨φ, hφ⟩ := h.exists_pairing (homEquiv F (Iso.refl _) (unitIso F) ψ)
      fun h0 => hψ ((hz _ _ (intertwines_iff.2 rfl)).2 h0)
    exact ⟨(homEquiv F (unitIso F) (Iso.refl _)).symm φ, fun h0 => hφ
      ((hz _ _ ((intertwines_homEquiv _ _ φ).comp (intertwines_iff.2 rfl))).1 h0)⟩
  · obtain ⟨K, hK⟩ := h.exists_loops
    refine ⟨K, fun N => ?_⟩
    obtain ⟨m, W, f, w, hW, hne, heq⟩ := hK N
    let b := fun j => F.objObjPreimageIso (W j)
    let pair : ∀ a a', F.obj (obj a ⊗ (obj a')ᘁ) ≅ h.obj a ⊗ (h.obj a')ᘁ := fun a a' =>
      tensorIso F (e a) (dualIso (e a'))
    let f' := fun j => (homEquiv F (b j) (b j)).symm (f j)
    have hlhs : ∀ a a', Intertwines F (pair a a') (pair a a')
        ((proj a ⊗ₘ (proj a')ᘁ) ≫
          ∑ j, σ.symm (w j) • loopEndomorphism (obj a ⊗ (obj a')ᘁ) (f' j))
        ((h.proj a ⊗ₘ (h.proj a')ᘁ) ≫
          ∑ j, w j • loopEndomorphism (h.obj a ⊗ (h.obj a')ᘁ) (f j)) := fun a a' =>
      ((hproj a).tensor (hproj a').dual).comp (Intertwines.sum fun j _ =>
        (intertwines_loopEndomorphism hθ _ _ (intertwines_homEquiv (b j) (b j) (f j))).smul σ hσ _)
    refine ⟨m, fun j => F.objPreimage (W j), f', fun j => σ.symm (w j),
      fun j => (hle (b j)).trans (hW j), fun a ha a' ha' hn =>
        (hz _ _ (hlhs a a')).2 (hne a ha a' ha' hn), fun a ha => ?_⟩
    obtain ⟨z, hz0, hzeq⟩ := heq a ha
    refine ⟨σ.symm z, by simpa using hz0, (homEquiv F (pair a a) (pair a a)).injective ?_⟩
    rw [intertwines_iff.1 (hlhs a a), hzeq]
    exact (intertwines_iff.1 ((((hproj a).tensor (hproj a).dual).comp
      ((intertwines_leftEvaluation hθ (e a)).comp ((intertwines_coevaluation (e a)).comp
        ((hproj a).tensor (hproj a).dual)))).smul σ hσ z)).symm
  · rw [graphStateCount_eq σ hσ e hproj]
    exact h.one_le_stateCount p ends hp N
  · simp only [graphStateCount_eq σ hσ e hproj]
    exact h.exists_frequently_stateCount_le p₁ p₂ ends₁ ends₂ h₁ h₂ c₁ c₂ hb k

end Canon.Skein

end
