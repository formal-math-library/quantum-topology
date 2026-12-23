/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalFunctorDim
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid

/-!
# Closed braids with coupons under a functor of crossed categories

A functor of braided `G`-crossed categories carries the rows of moved colours, the crossings and
the levels of coupons to those of the images of the colours.  So a linear pivotal one keeps the
invariants of coloured closed braids with coupons.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.IsCrossedFunctor`: a monoidal functor, with isomorphisms, is one of braided
  `G`-crossed categories.
* `FieldTheoryResults.SurgeryHQFT.mapRowIso`: the image of the object of a row.

## Main results

* `FieldTheoryResults.SurgeryHQFT.IsCrossedFunctor.couponBraidTrace_map`: the invariants of closed braids with
  coupons are kept.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' u u'

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A morphism of the first two of three factors, under a monoidal functor. -/
theorem map_assoc_whiskerRight {A B A' B' : C} (c : A ⊗ B ⟶ B' ⊗ A') (R : C) :
    F.map ((α_ A B R).inv ≫ c ▷ R ≫ (α_ B' A' R).hom) ≫ δ F B' (A' ⊗ R) ≫ F.obj B' ◁ δ F A' R =
      δ F A (B ⊗ R) ≫ F.obj A ◁ δ F B R ≫ (α_ _ _ _).inv ≫
        (μ F A B ≫ F.map c ≫ δ F B' A') ▷ F.obj R ≫ (α_ _ _ _).hom := by
  simp only [Functor.map_comp, Category.assoc, comp_whiskerRight]
  rw [← Functor.OplaxMonoidal.associativity F B' A' R,
    Functor.OplaxMonoidal.associativity_inv_assoc F A B R]
  simp [δ_natural_left_assoc]

/-- The exchange of the first two of three factors, under a monoidal functor. -/
theorem map_exchange_first {A B A' B' R : C} {X Y X' Y' Z : D} {c : A ⊗ B ⟶ B' ⊗ A'}
    {c' : X ⊗ Y ⟶ Y' ⊗ X'} {u : F.obj A ⟶ X} {v : F.obj B ⟶ Y} {u' : F.obj A' ⟶ X'}
    {v' : F.obj B' ⟶ Y'} (r : F.obj R ⟶ Z)
    (h : F.map c ≫ δ F B' A' ≫ (v' ⊗ₘ u') = δ F A B ≫ (u ⊗ₘ v) ≫ c') :
    F.map ((α_ A B R).inv ≫ c ▷ R ≫ (α_ B' A' R).hom) ≫ δ F B' (A' ⊗ R) ≫
        (v' ⊗ₘ (δ F A' R ≫ (u' ⊗ₘ r))) =
      (δ F A (B ⊗ R) ≫ (u ⊗ₘ (δ F B R ≫ (v ⊗ₘ r)))) ≫ (α_ X Y Z).inv ≫ c' ▷ Z ≫
        (α_ Y' X' Z).hom := by
  have h₁ : ∀ {P Q P' : D} {A B : C} (f : P ⟶ P') (g : F.obj A ⊗ F.obj B ⟶ Q),
      f ⊗ₘ (δ F A B ≫ g) = P ◁ δ F A B ≫ (f ⊗ₘ g) := fun f g => by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ := map_assoc_whiskerRight F c R
  have h₃ : μ F A B ≫ F.map c ≫ δ F B' A' ≫ (v' ⊗ₘ u') = (u ⊗ₘ v) ≫ c' := by
    rw [h, Functor.Monoidal.μ_δ_assoc]
  rw [h₁, h₁, reassoc_of% h₂]
  simp only [Category.assoc]
  rw [← associator_naturality, associator_inv_naturality_assoc, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, Category.assoc, Category.assoc, h₃]

end Monoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (S : BraidedGCrossed k G C) (S' : BraidedGCrossed k G D) (F : C ⥤ D) [F.Monoidal]
  (θ : ∀ g, S.action.F g ⋙ F ≅ F ⋙ S'.action.F g)

/-- The monoidal functor `F` with the isomorphisms `θ_g : F T_g ≅ T'_g F` is a functor of braided
`G`-crossed categories: it keeps degrees, the isomorphisms are monoidal and compatible with those of
the actions, and the crossed braiding is carried to the crossed braiding. -/
structure IsCrossedFunctor : Prop where
  component : ∀ (g : G) (X : C), S.grading.component g X → S'.grading.component g (F.obj X)
  isMonoidal : ∀ g, NatTrans.IsMonoidal (θ g).hom
  map_γ : ∀ (g h : G) (X : C),
    (θ g).hom.app ((S.action.F h).obj X) ≫ (S'.action.F g).map ((θ h).hom.app X) ≫
        (S'.action.γ g h).hom.app (F.obj X) =
      F.map ((S.action.γ g h).hom.app X) ≫ (θ (g * h)).hom.app X
  map_braiding : ∀ (g : G) (X : C) (hX : S.grading.component g X) (Y : C),
    F.map (S.braiding g X hX Y).hom ≫ δ F ((S.action.F g).obj Y) X ≫ (θ g).hom.app Y ▷ F.obj X =
      δ F X Y ≫ (S'.braiding g (F.obj X) (component g X hX) (F.obj Y)).hom

variable {ι : Type} (V : ι → C)

/-- The image of the object of a row is that of the row of the images of the colours. -/
def mapRowIso : ∀ r : List (G × ι), F.obj (rowObj S V r) ≅ rowObj S' (fun a => F.obj (V a)) r
  | [] => (Functor.Monoidal.εIso F).symm
  | a :: r => (Functor.Monoidal.μIso F _ _).symm ≪≫ tensorIso ((θ a.1).app (V a.2)) (mapRowIso r)

variable {S S' F θ}

/-- Rows that agree up to a renaming of the labels have the same image. -/
theorem map_eqToHom_mapRowIso {ι' : Type} {V : ι → C} {V' : ι' → C} (f : ι' → ι)
    (hV : ∀ a, V (f a) = V' a) {r : List (G × ι)} {r' : List (G × ι')}
    (hr : r = r'.map (Prod.map id f)) (h : rowObj S V r = rowObj S V' r') :
    ∃ h' : rowObj S' (fun a => F.obj (V a)) r = rowObj S' (fun a => F.obj (V' a)) r',
      F.map (eqToHom h) ≫ (mapRowIso S S' F θ V' r').hom =
        (mapRowIso S S' F θ V r).hom ≫ eqToHom h' := by
  obtain rfl : (fun a => V (f a)) = V' := funext hV
  subst hr
  refine ⟨rowObj_map S' (fun a => F.obj (V a)) f r', ?_⟩
  have key : ∀ r' : List (G × ι'), F.map (eqToHom (rowObj_map S V f r')) ≫
      (mapRowIso S S' F θ (fun a => V (f a)) r').hom =
        (mapRowIso S S' F θ V (r'.map (Prod.map id f))).hom ≫
          eqToHom (rowObj_map S' (fun a => F.obj (V a)) f r') := by
    intro r'
    induction r' with
    | nil =>
      exact (congrArg (· ≫ η F) (F.map_id _)).trans ((Category.id_comp _).trans
        (Category.comp_id _).symm)
    | cons a r' ih =>
      have key : ∀ {A R R' : C} {X Z Z' : D} (u : F.obj A ⟶ X) (ρ : F.obj R ⟶ Z)
          (ρ' : F.obj R' ⟶ Z') (e : R = R') (e' : Z = Z'),
          F.map (eqToHom e) ≫ ρ' = ρ ≫ eqToHom e' →
          F.map (eqToHom (congrArg (A ⊗ ·) e)) ≫ δ F A R' ≫ (u ⊗ₘ ρ') =
            (δ F A R ≫ (u ⊗ₘ ρ)) ≫ eqToHom (congrArg (X ⊗ ·) e') := by
        rintro A R _ X Z _ u ρ ρ' rfl rfl h
        simp_all
      exact key _ _ _ _ _ ih
  exact key r'

/-- Two rows side by side are carried to the images side by side. -/
theorem map_rowAppendIso : ∀ r r' : List (G × ι),
    F.map (rowAppendIso S V r r').hom ≫ δ F _ _ ≫
        ((mapRowIso S S' F θ V r).hom ⊗ₘ (mapRowIso S S' F θ V r').hom) =
      (mapRowIso S S' F θ V (r ++ r')).hom ≫ (rowAppendIso S' (fun a => F.obj (V a)) r r').hom
  | [], r' => by
    have h : ∀ {R : C} {Z : D} (ρ : F.obj R ⟶ Z), F.map (λ_ R).inv ≫ δ F (𝟙_ C) R ≫ (η F ⊗ₘ ρ) =
        ρ ≫ (λ_ Z).inv := fun {R Z} ρ => by
      rw [MonoidalCategory.tensorHom_def, ← Functor.OplaxMonoidal.left_unitality_assoc,
        leftUnitor_inv_naturality]
    exact h _
  | a :: r, r' => by
    have key : ∀ {A R R' Q : C} {X Y Y' Y'' : D} (i : Q ⟶ R ⊗ R') (i' : Y'' ⟶ Y ⊗ Y')
        (u : F.obj A ⟶ X) (ρ : F.obj R ⟶ Y) (ρ' : F.obj R' ⟶ Y') (σ : F.obj Q ⟶ Y''),
        F.map i ≫ δ F R R' ≫ (ρ ⊗ₘ ρ') = σ ≫ i' →
        F.map (A ◁ i ≫ (α_ A R R').inv) ≫ δ F (A ⊗ R) R' ≫ ((δ F A R ≫ (u ⊗ₘ ρ)) ⊗ₘ ρ') =
          (δ F A Q ≫ (u ⊗ₘ σ)) ≫ X ◁ i' ≫ (α_ X Y Y').inv := by
      intro A R R' Q X Y Y' Y'' i i' u ρ ρ' σ h
      have h₁ : (δ F A R ≫ (u ⊗ₘ ρ)) ⊗ₘ ρ' = δ F A R ▷ F.obj R' ≫ ((u ⊗ₘ ρ) ⊗ₘ ρ') := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      rw [h₁, Functor.map_comp, Category.assoc,
        ← Functor.OplaxMonoidal.associativity_inv_assoc F A R R', ← associator_inv_naturality,
        ← Functor.OplaxMonoidal.δ_natural_right_assoc]
      simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.id_comp,
        Category.comp_id, h]
    exact key _ _ _ _ _ _ (map_rowAppendIso r r')

/-- Morphisms of two rows side by side are carried to the images side by side. -/
theorem map_rowAppendIso_conj {r₁ r₂ s₁ s₂ : List (G × ι)} {f : rowObj S V r₁ ⟶ rowObj S V r₂}
    {f' : rowObj S' (fun a => F.obj (V a)) r₁ ⟶ rowObj S' (fun a => F.obj (V a)) r₂}
    {l : rowObj S V s₁ ⟶ rowObj S V s₂}
    {l' : rowObj S' (fun a => F.obj (V a)) s₁ ⟶ rowObj S' (fun a => F.obj (V a)) s₂}
    (hf : F.map f ≫ (mapRowIso S S' F θ V r₂).hom = (mapRowIso S S' F θ V r₁).hom ≫ f')
    (hl : F.map l ≫ (mapRowIso S S' F θ V s₂).hom = (mapRowIso S S' F θ V s₁).hom ≫ l') :
    F.map ((rowAppendIso S V r₁ s₁).hom ≫ (f ⊗ₘ l) ≫ (rowAppendIso S V r₂ s₂).inv) ≫
        (mapRowIso S S' F θ V (r₂ ++ s₂)).hom =
      (mapRowIso S S' F θ V (r₁ ++ s₁)).hom ≫ (rowAppendIso S' (fun a => F.obj (V a)) r₁ s₁).hom ≫
        (f' ⊗ₘ l') ≫ (rowAppendIso S' (fun a => F.obj (V a)) r₂ s₂).inv := by
  have h₁ := map_rowAppendIso (θ := θ) V r₁ s₁
  have h₂ : F.map (rowAppendIso S V r₂ s₂).inv ≫ (mapRowIso S S' F θ V (r₂ ++ s₂)).hom =
      δ F _ _ ≫ ((mapRowIso S S' F θ V r₂).hom ⊗ₘ (mapRowIso S S' F θ V s₂).hom) ≫
        (rowAppendIso S' (fun a => F.obj (V a)) r₂ s₂).inv := by
    have h : (F.mapIso (rowAppendIso S V r₂ s₂)).hom ≫ _ = _ := map_rowAppendIso (θ := θ) V r₂ s₂
    exact (CommSq.horiz_inv ⟨h⟩).w.trans (Category.assoc _ _ _)
  simp only [Functor.map_comp, Category.assoc]
  rw [h₂, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, hf, hl,
    ← tensorHom_comp_tensorHom_assoc, reassoc_of% h₁]

namespace IsCrossedFunctor

variable (h𝓕 : IsCrossedFunctor S S' F θ)
include h𝓕

/-- The exchange of two moved colours is carried to that of the images. -/
theorem map_exchange (g h : G) {A : C} (hA : S.grading.component g A) {A' : D} (α : F.obj A ≅ A')
    (hA' : S'.grading.component g A') (W : C) :
    F.map ((S.braiding g A hA ((S.action.F h).obj W)).hom ≫ (S.action.γ g h).hom.app W ▷ A) ≫
        δ F _ A ≫ ((θ (g * h)).hom.app W ⊗ₘ α.hom) =
      δ F A _ ≫ (α.hom ⊗ₘ (θ h).hom.app W) ≫
        (S'.braiding g A' hA' ((S'.action.F h).obj (F.obj W))).hom ≫
          (S'.action.γ g h).hom.app (F.obj W) ▷ A' := by
  have h₁ : F.map ((S.action.γ g h).hom.app W ▷ A) ≫ δ F _ A =
      δ F _ A ≫ F.map ((S.action.γ g h).hom.app W) ▷ F.obj A := (δ_natural_left F _ _).symm
  have h₃ : (S'.braiding g (F.obj A) (h𝓕.component g A hA)
        (F.obj ((S.action.F h).obj W))).hom ≫ ((S'.action.F g).map ((θ h).hom.app W) ⊗ₘ α.hom) =
      (α.hom ⊗ₘ (θ h).hom.app W) ≫ (S'.braiding g A' hA' ((S'.action.F h).obj (F.obj W))).hom := by
    have n₁ := S'.braiding_naturality_left g (h𝓕.component g A hA) hA' α.hom
      ((S'.action.F h).obj (F.obj W))
    have n₂ := S'.braiding_naturality_right g (F.obj A) (h𝓕.component g A hA) ((θ h).hom.app W)
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def', Category.assoc]
    exact ((reassoc_of% n₂) _).symm.trans (congrArg (_ ≫ ·) n₁.symm)
  calc
    _ = (F.map (S.braiding g A hA ((S.action.F h).obj W)).hom ≫ δ F _ A ≫
          (θ g).hom.app ((S.action.F h).obj W) ▷ F.obj A) ≫
            ((S'.action.F g).map ((θ h).hom.app W) ⊗ₘ α.hom) ≫
              (S'.action.γ g h).hom.app (F.obj W) ▷ A' := by
      rw [Functor.map_comp, Category.assoc, reassoc_of% h₁, ← tensorHom_id,
        tensorHom_comp_tensorHom, ← h𝓕.map_γ, Category.id_comp]
      simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id]
    _ = _ := by
      rw [h𝓕.map_braiding g A hA]
      simp only [Category.assoc]
      rw [reassoc_of% h₃]

/-- The inverse exchange of two moved colours is carried to that of the images. -/
theorem map_exchange_inv (g m : G) {B : C} (hB : S.grading.component g B) {B' : D}
    (β : F.obj B ≅ B') (hB' : S'.grading.component g B') (W : C) :
    F.map ((eqToHom (congrArg (fun l => (S.action.F l).obj W) (mul_inv_cancel_left g m).symm) ≫
          (S.action.γ g (g⁻¹ * m)).inv.app W) ▷ B ≫
            (S.braiding g B hB ((S.action.F (g⁻¹ * m)).obj W)).inv) ≫
        δ F B _ ≫ (β.hom ⊗ₘ (θ (g⁻¹ * m)).hom.app W) =
      δ F _ B ≫ ((θ m).hom.app W ⊗ₘ β.hom) ≫
        (eqToHom (congrArg (fun l => (S'.action.F l).obj (F.obj W))
            (mul_inv_cancel_left g m).symm) ≫ (S'.action.γ g (g⁻¹ * m)).inv.app (F.obj W)) ▷
              B' ≫ (S'.braiding g B' hB' ((S'.action.F (g⁻¹ * m)).obj (F.obj W))).inv := by
  have h := h𝓕.map_exchange g (g⁻¹ * m) hB β hB' W
  have e : ∀ l (hl : m = l),
      F.map (eqToHom (congrArg (fun l => (S.action.F l).obj W) hl)) ≫ (θ l).hom.app W =
        (θ m).hom.app W ≫ eqToHom (congrArg (fun l => (S'.action.F l).obj (F.obj W)) hl) := by
    rintro l rfl
    simp
  have h' : F.map ((S.action.γ g (g⁻¹ * m)).inv.app W ▷ B ≫
        (S.braiding g B hB ((S.action.F (g⁻¹ * m)).obj W)).inv) ≫ δ F B _ ≫
          (β.hom ⊗ₘ (θ (g⁻¹ * m)).hom.app W) =
      δ F _ B ≫ ((θ (g * (g⁻¹ * m))).hom.app W ⊗ₘ β.hom) ≫
        (S'.action.γ g (g⁻¹ * m)).inv.app (F.obj W) ▷ B' ≫
          (S'.braiding g B' hB' ((S'.action.F (g⁻¹ * m)).obj (F.obj W))).inv := by
    let i := S.braiding g B hB ((S.action.F (g⁻¹ * m)).obj W) ≪≫
      whiskerRightIso ((S.action.γ g (g⁻¹ * m)).app W) B
    let i' := S'.braiding g B' hB' ((S'.action.F (g⁻¹ * m)).obj (F.obj W)) ≪≫
      whiskerRightIso ((S'.action.γ g (g⁻¹ * m)).app (F.obj W)) B'
    have h₁ : (F.mapIso i).hom ≫ _ = _ ≫ i'.hom := h.trans (Category.assoc _ _ _).symm
    exact (CommSq.horiz_inv ⟨h₁⟩).w.trans (Category.assoc _ _ _)
  have n : ∀ {A A' : C} (f : A ⟶ A'), F.map (f ▷ B) ≫ δ F A' B = δ F A B ≫ F.map f ▷ F.obj B :=
    fun f => (δ_natural_left F f B).symm
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, Functor.map_comp,
    Category.assoc, h', reassoc_of% n]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
  rw [reassoc_of% e _ (mul_inv_cancel_left g m).symm]

variable {d : ι → G} (hV : ∀ c, S.grading.component (d c) (V c))

/-- The morphism of a crossing is carried to that of the images of the colours. -/
theorem map_crossHom : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    F.map (crossHom S d V hV i e r) ≫ (mapRowIso S S' F θ V (crossRow d i e r)).hom =
      (mapRowIso S S' F θ V r).hom ≫
        crossHom S' d (fun a => F.obj (V a)) (fun c => h𝓕.component _ _ (hV c)) i e r
  | 0, true, a :: b :: r =>
    map_exchange_first F (mapRowIso S S' F θ V r).hom
      (h𝓕.map_exchange (strandDegree d a) b.1 (S.map_component a.1 (d a.2) _ (hV a.2))
        ((θ a.1).app (V a.2)) (S'.map_component a.1 (d a.2) _ (h𝓕.component _ _ (hV a.2))) (V b.2))
  | 0, false, a :: b :: r =>
    map_exchange_first F (mapRowIso S S' F θ V r).hom
      (h𝓕.map_exchange_inv (strandDegree d b) a.1 (S.map_component b.1 (d b.2) _ (hV b.2))
        ((θ b.1).app (V b.2)) (S'.map_component b.1 (d b.2) _ (h𝓕.component _ _ (hV b.2))) (V a.2))
  | _ + 1, _, [] => by simp [crossHom, crossRow]
  | i + 1, e, a :: r => by
    have key : ∀ {A R R' : C} {X Z Z' : D} (u : F.obj A ⟶ X) (f : R ⟶ R') (r : F.obj R ⟶ Z)
        (r' : F.obj R' ⟶ Z') (f' : Z ⟶ Z'), F.map f ≫ r' = r ≫ f' →
        F.map (A ◁ f) ≫ δ F A R' ≫ (u ⊗ₘ r') = (δ F A R ≫ (u ⊗ₘ r)) ≫ X ◁ f' := by
      intro A R R' X Z Z' u f r r' f' h
      rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← id_tensorHom, ← id_tensorHom,
        tensorHom_comp_tensorHom, Category.assoc, tensorHom_comp_tensorHom, h, Category.comp_id,
        Category.id_comp]
    exact key _ _ _ _ _ (map_crossHom i e r)
  | 0, true, [] => by simp [crossHom, crossRow]
  | 0, true, [_] => by simp [crossHom, crossRow]
  | 0, false, [] => by simp [crossHom, crossRow]
  | 0, false, [_] => by simp [crossHom, crossRow]

/-- The morphism of a braid word is carried to that of the images of the colours. -/
theorem map_wordHom {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    F.map (wordHom S d V hV w r) ≫ (mapRowIso S S' F θ V (wordRow d w r)).hom =
      (mapRowIso S S' F θ V r).hom ≫
        wordHom S' d (fun a => F.obj (V a)) (fun c => h𝓕.component _ _ (hV c)) w r
  | [], r => by simp [wordHom, wordRow]
  | a :: w, r => by
    refine ((congrArg (· ≫ _) (F.map_comp _ _)).trans (Category.assoc _ _ _)).trans ?_
    refine (congrArg (_ ≫ ·) (h𝓕.map_crossHom V hV a.1.val a.2 (wordRow d w r))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (map_wordHom w r)).trans (Category.assoc _ _ _))

/-- A moved row is carried to the moved row of the images. -/
theorem map_rowMoveIso (g : G) : ∀ r : List (G × ι),
    F.map (rowMoveIso S V g r).hom ≫ (θ g).hom.app (rowObj S V r) ≫
        (S'.action.F g).map (mapRowIso S S' F θ V r).hom =
      (mapRowIso S S' F θ V (r.map (moveLabel g))).hom ≫
        (rowMoveIso S' (fun a => F.obj (V a)) g r).hom
  | [] => by
    have h : ε F ≫ F.map (ε (S.action.F g)) ≫ (θ g).hom.app (𝟙_ C) =
        ε (S'.action.F g) ≫ (S'.action.F g).map (ε F) := by
      have := (h𝓕.isMonoidal g).unit
      simpa using this
    change F.map (ε (S.action.F g)) ≫ (θ g).hom.app (𝟙_ C) ≫ (S'.action.F g).map (η F) =
      η F ≫ ε (S'.action.F g)
    rw [← cancel_epi (ε F), reassoc_of% h, ← Functor.map_comp]
    simp
  | a :: r => by
    have hm : ∀ A R : C, F.map (μ (S.action.F g) A R) ≫ (θ g).hom.app (A ⊗ R) =
        δ F _ _ ≫ ((θ g).hom.app A ⊗ₘ (θ g).hom.app R) ≫ μ (S'.action.F g) _ _ ≫
          (S'.action.F g).map (μ F A R) := fun A R => by
      have := (h𝓕.isMonoidal g).tensor A R
      rw [← cancel_epi (μ F _ _), Functor.Monoidal.μ_δ_assoc]
      simpa using this
    have hγ : F.map ((S.action.γ g a.1).inv.app (V a.2)) ≫ (θ g).hom.app _ ≫
        (S'.action.F g).map ((θ a.1).hom.app (V a.2)) =
          (θ (g * a.1)).hom.app (V a.2) ≫ (S'.action.γ g a.1).inv.app (F.obj (V a.2)) := by
      rw [← cancel_mono ((S'.action.γ g a.1).hom.app (F.obj (V a.2)))]
      simp only [Category.assoc]
      rw [h𝓕.map_γ g a.1 (V a.2), ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
        Iso.inv_hom_id_app]
      simp
    have key : ∀ {A A₁ R R₁ : C} {X X₁ Y Y₁ : D} (c : A₁ ⟶ (S.action.F g).obj A)
        (i : R₁ ⟶ (S.action.F g).obj R) (c' : X₁ ⟶ (S'.action.F g).obj X)
        (i' : Y₁ ⟶ (S'.action.F g).obj Y) (u : F.obj A ⟶ X) (ρ : F.obj R ⟶ Y)
        (u₁ : F.obj A₁ ⟶ X₁) (ρ₁ : F.obj R₁ ⟶ Y₁),
        F.map c ≫ (θ g).hom.app A ≫ (S'.action.F g).map u = u₁ ≫ c' →
        F.map i ≫ (θ g).hom.app R ≫ (S'.action.F g).map ρ = ρ₁ ≫ i' →
        F.map ((c ⊗ₘ i) ≫ μ (S.action.F g) A R) ≫ (θ g).hom.app (A ⊗ R) ≫
            (S'.action.F g).map (δ F A R ≫ (u ⊗ₘ ρ)) =
          (δ F A₁ R₁ ≫ (u₁ ⊗ₘ ρ₁)) ≫ (c' ⊗ₘ i') ≫ μ (S'.action.F g) X Y := by
      intro A A₁ R R₁ X X₁ Y Y₁ c i c' i' u ρ u₁ ρ₁ hc hi
      have h₁ : (S'.action.F g).map (μ F A R) ≫ (S'.action.F g).map (δ F A R ≫ (u ⊗ₘ ρ)) =
          (S'.action.F g).map (u ⊗ₘ ρ) := by
        rw [← Functor.map_comp, Functor.Monoidal.μ_δ_assoc]
      rw [Functor.map_comp, Category.assoc, reassoc_of% hm, h₁, ← μ_natural,
        ← δ_natural_assoc]
      simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, hc, hi]
    exact key _ _ _ _ _ _ _ _ hγ (map_rowMoveIso g r)

variable {m : ℕ} {inputs outputs : Fin m → List (G × ι)} {shift : Fin m → G}

/-- The morphism of a level of coupons is carried to that of the images. -/
theorem map_layerHom (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    (f' : ∀ c, rowObj S' (fun a => F.obj (V a)) (inputs c) ⟶
      rowObj S' (fun a => F.obj (V a)) (outputs c))
    (hf : ∀ c, F.map (f c) ≫ (mapRowIso S S' F θ V (outputs c)).hom =
      (mapRowIso S S' F θ V (inputs c)).hom ≫ f' c) : ∀ segs : List (Fin m ⊕ (G × ι)),
    F.map (layerHom S V inputs outputs shift f segs) ≫
        (mapRowIso S S' F θ V (layerBottom outputs shift segs)).hom =
      (mapRowIso S S' F θ V (layerTop inputs shift segs)).hom ≫
        layerHom S' (fun a => F.obj (V a)) inputs outputs shift f' segs
  | [] => by simp [layerHom, layerTop, layerBottom]
  | .inl c :: r => by
    refine map_rowAppendIso_conj V ?_ (map_layerHom f f' hf r)
    have h₁ := h𝓕.map_rowMoveIso V (shift c) (inputs c)
    have h₂ : F.map (rowMoveIso S V (shift c) (outputs c)).inv ≫
        (mapRowIso S S' F θ V ((outputs c).map (moveLabel (shift c)))).hom =
          (θ (shift c)).hom.app _ ≫ (S'.action.F (shift c)).map
            (mapRowIso S S' F θ V (outputs c)).hom ≫
              (rowMoveIso S' (fun a => F.obj (V a)) (shift c) (outputs c)).inv := by
      have h : (F.mapIso (rowMoveIso S V (shift c) (outputs c))).hom ≫ _ = _ :=
        h𝓕.map_rowMoveIso V (shift c) (outputs c)
      exact (CommSq.horiz_inv ⟨h⟩).w.trans (Category.assoc _ _ _)
    simp only [Functor.map_comp, Category.assoc]
    have n : F.map ((S.action.F (shift c)).map (f c)) ≫ (θ (shift c)).hom.app _ =
        (θ (shift c)).hom.app _ ≫ (S'.action.F (shift c)).map (F.map (f c)) :=
      (θ (shift c)).hom.naturality (f c)
    rw [h₂, reassoc_of% n, ← Functor.map_comp_assoc, hf, Functor.map_comp_assoc, reassoc_of% h₁]
  | .inr a :: r => map_rowAppendIso_conj V (by simp) (map_layerHom f f' hf r)

variable [RightRigidCategory C] [PivotalCategoryB C] [RightRigidCategory D] [PivotalCategoryB D]
  [F.Linear k]

omit h𝓕 in
/-- A linear pivotal functor preserves scalar traces. -/
theorem _root_.TensorCat.IsPivotalFunctor.scalarTrace_map (hp : IsPivotalFunctor F)
    (hC : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hD : 𝟙 (𝟙_ D) ≠ 0) {X : C}
    (f : X ⟶ X) :
    PivotalCategoryB.scalarTrace k (F.map f) = PivotalCategoryB.scalarTrace k f := by
  rw [PivotalCategoryB.scalarTrace, hp.leftTrace_map,
    ← endScalar_smul_id_eq hC (PivotalCategoryB.leftTrace f), F.map_smul, F.map_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η,
    endScalar_smul_id k hD]
  rfl

/-- **A crossed functor keeps the invariants of closed braids with coupons.** -/
theorem couponBraidTrace_map (hp : IsPivotalFunctor F)
    (hC : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hD : 𝟙 (𝟙_ D) ≠ 0)
    (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    (f' : ∀ c, rowObj S' (fun a => F.obj (V a)) (inputs c) ⟶
      rowObj S' (fun a => F.obj (V a)) (outputs c))
    (hf : ∀ c, F.map (f c) ≫ (mapRowIso S S' F θ V (outputs c)).hom =
      (mapRowIso S S' F θ V (inputs c)).hom ≫ f' c) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs) :
    couponBraidTrace S' (fun a => F.obj (V a)) inputs outputs shift f' d
        (fun c => h𝓕.component _ _ (hV c)) w segs h =
      couponBraidTrace S V inputs outputs shift f d hV w segs h := by
  have e : ∀ {r r' : List (G × ι)} (h : r = r'),
      F.map (eqToHom (congrArg (rowObj S V) h)) ≫ (mapRowIso S S' F θ V r').hom =
        (mapRowIso S S' F θ V r).hom ≫
          eqToHom (congrArg (rowObj S' fun a => F.obj (V a)) h) := by
    rintro r _ rfl
    simp
  have key : F.map (wordHom S d V hV w (layerBottom outputs shift segs) ≫
      eqToHom (congrArg (rowObj S V) h) ≫ layerHom S V inputs outputs shift f segs) ≫
        (mapRowIso S S' F θ V (layerBottom outputs shift segs)).hom =
      (mapRowIso S S' F θ V (layerBottom outputs shift segs)).hom ≫
        wordHom S' d (fun a => F.obj (V a)) (fun c => h𝓕.component _ _ (hV c)) w _ ≫
          eqToHom (congrArg (rowObj S' fun a => F.obj (V a)) h) ≫
            layerHom S' (fun a => F.obj (V a)) inputs outputs shift f' segs := by
    simp only [Functor.map_comp, Category.assoc]
    rw [h𝓕.map_layerHom V f f' hf segs, reassoc_of% e h, reassoc_of% h𝓕.map_wordHom V hV w _]
  rw [couponBraidTrace, couponBraidTrace, ← hp.scalarTrace_map hC hD,
    ← (Iso.inv_comp_eq _).2 key, PivotalCategoryB.scalarTrace_comp_comm, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end IsCrossedFunctor

end FieldTheoryResults.SurgeryHQFT

end
