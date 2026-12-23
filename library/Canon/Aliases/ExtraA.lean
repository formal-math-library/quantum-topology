import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic


namespace Aliases.ExtraA

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod Ordinal

universe w u v u₁ u₂ u₃



section Transfinite

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

theorem isStableUnderTransfiniteCompositionOfShape_iff_source [W.RespectsIso]
    (J : Type w) [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J] :
    W.IsStableUnderTransfiniteCompositionOfShape J ↔
      ∀ (F : J ⥤ C), F.IsWellOrderContinuous →
        (∀ j : J, ¬IsMax j → W (F.map (homOfLE (Order.le_succ j)))) →
          ∀ c : Cocone F, IsColimit c → W (c.ι.app ⊥) := by
  constructor
  · intro h F hF hmem c hc
    exact h.le (c.ι.app ⊥)
      ⟨{ F := F, isoBot := Iso.refl _, isWellOrderContinuous := hF, incl := c.ι,
         isColimit := hc, map_mem := hmem }⟩
  · intro h
    refine ⟨fun X Y f ⟨t⟩ => ?_⟩
    rw [← t.fac]
    exact (MorphismProperty.cancel_left_of_respectsIso W _ _).2
      (h t.F inferInstance t.map_mem _ t.isColimit)

theorem isStableUnderTransfiniteComposition_iff_source [W.RespectsIso] :
    MorphismProperty.IsStableUnderTransfiniteComposition.{w} W ↔
      ∀ (J : Type w) [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
        (F : J ⥤ C), F.IsWellOrderContinuous →
          (∀ j : J, ¬IsMax j → W (F.map (homOfLE (Order.le_succ j)))) →
            ∀ c : Cocone F, IsColimit c → W (c.ι.app ⊥) :=
  ⟨fun h J _ _ _ _ => (isStableUnderTransfiniteCompositionOfShape_iff_source W J).1
      (h.isStableUnderTransfiniteCompositionOfShape J),
    fun h => ⟨fun J _ _ _ _ => (isStableUnderTransfiniteCompositionOfShape_iff_source W J).2
      (h J)⟩⟩

theorem source_mem_transfiniteCompositions
    (J : Type w) [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
    (F : J ⥤ C) (hF : F.IsWellOrderContinuous)
    (hmem : ∀ j : J, ¬IsMax j → W (F.map (homOfLE (Order.le_succ j))))
    (c : Cocone F) (hc : IsColimit c) :
    Nonempty (W.TransfiniteCompositionOfShape J (c.ι.app ⊥)) ∧
      MorphismProperty.transfiniteCompositions.{w} W (c.ι.app ⊥) := by
  have t : W.TransfiniteCompositionOfShape J (c.ι.app ⊥) :=
    { F := F, isoBot := Iso.refl _, isWellOrderContinuous := hF, incl := c.ι,
      isColimit := hc, map_mem := hmem }
  exact ⟨⟨t⟩, W.transfiniteCompositionsOfShape_le_transfiniteCompositions J _ t.mem⟩

theorem isStableUnderInfiniteComposition_iff_source [W.RespectsIso] :
    W.IsStableUnderInfiniteComposition ↔
      ∀ F : ℕ ⥤ C, (∀ n : ℕ, W (F.map (homOfLE (Nat.le_succ n)))) →
        ∀ c : Cocone F, IsColimit c → W (c.ι.app 0) := by
  rw [MorphismProperty.IsStableUnderInfiniteComposition,
    isStableUnderTransfiniteCompositionOfShape_iff_source]
  exact ⟨fun h F hF => h F inferInstance (fun j _ => hF j),
    fun h F _ hF => h F (fun n => hF n (not_isMax n))⟩

end Transfinite


section Enveloping

variable (R : Type u₁) (L : Type u₂) [CommRing R] [LieRing L] [LieAlgebra R L]
variable (A : Type u₃) [Ring A] [Algebra R A]

attribute [local instance 100] LieRing.ofAssociativeRing

theorem universalEnvelopingAlgebra_agreement :
    (∀ f : L →ₗ[R] A, ∃! F : TensorAlgebra R L →ₐ[R] A, ∀ x, F (TensorAlgebra.ι R x) = f x) ∧
    (∀ x y : L, UniversalEnvelopingAlgebra.mkAlgHom R L
        (TensorAlgebra.ι R ⁅x, y⁆ -
          (TensorAlgebra.ι R x * TensorAlgebra.ι R y - TensorAlgebra.ι R y * TensorAlgebra.ι R x))
          = 0) ∧
    Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom R L) ∧
    (∀ x : L, UniversalEnvelopingAlgebra.ι R x =
        UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)) ∧
    (∀ φ : L →ₗ⁅R⁆ A, ∃! F : UniversalEnvelopingAlgebra R L →ₐ[R] A,
        ∀ x, F (UniversalEnvelopingAlgebra.ι R x) = φ x) := by
  refine ⟨fun f => ⟨TensorAlgebra.lift R f, fun x => by simp,
      fun g hg => (TensorAlgebra.lift_unique f g).1 (LinearMap.ext hg)⟩, fun x y => ?_, ?_,
      fun x => UniversalEnvelopingAlgebra.ι_apply R x,
      fun φ => ⟨UniversalEnvelopingAlgebra.lift R φ,
        fun x => UniversalEnvelopingAlgebra.lift_ι_apply R φ x,
        fun g hg => (UniversalEnvelopingAlgebra.lift_unique R φ g).1 (funext hg)⟩⟩
  · have h := (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).map_lie x y
    rw [Ring.lie_def] at h
    simp only [UniversalEnvelopingAlgebra.ι_apply, map_sub, map_mul] at h ⊢
    rw [h, sub_self]
  · intro u
    obtain ⟨a, rfl⟩ := Quot.exists_rep u
    exact ⟨a, rfl⟩

end Enveloping


section Monoidal

variable {C : Type u} [Category.{v} C]

lemma comp_inv_of_comp_hom {X Y X' Y' : C} {A : X ⟶ X'} {B : Y ⟶ Y'} {e : X ≅ Y}
    {e' : X' ≅ Y'} (h : A ≫ e'.hom = e.hom ≫ B) : B ≫ e'.inv = e.inv ≫ A := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma inv_of_comp₃ {X₀ X₁ X₂ X₃ Y : C} {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂} {h : X₂ ⟶ X₃}
    {k : X₀ ⟶ Y} {l : Y ⟶ X₃} {f' : X₁ ⟶ X₀} {g' : X₂ ⟶ X₁} {h' : X₃ ⟶ X₂}
    {k' : Y ⟶ X₀} {l' : X₃ ⟶ Y} (hf : f ≫ f' = 𝟙 _) (hg : g ≫ g' = 𝟙 _) (hh : h ≫ h' = 𝟙 _)
    (hk : k' ≫ k = 𝟙 _) (hl : l' ≫ l = 𝟙 _) (H : f ≫ g ≫ h = k ≫ l) :
    h' ≫ g' ≫ f' = l' ≫ k' := by
  calc h' ≫ g' ≫ f' = l' ≫ k' ≫ (f ≫ g ≫ h) ≫ h' ≫ g' ≫ f' := by
        rw [H]; simp [reassoc_of% hk, reassoc_of% hl]
    _ = l' ≫ k' := by simp [hf, reassoc_of% hg, reassoc_of% hh]

lemma inv_of_comp₂ {X₀ X₁ X₂ : C} {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂} {k : X₀ ⟶ X₂}
    {f' : X₁ ⟶ X₀} {g' : X₂ ⟶ X₁} {k' : X₂ ⟶ X₀} (hf : f ≫ f' = 𝟙 _) (hg : g ≫ g' = 𝟙 _)
    (hk : k' ≫ k = 𝟙 _) (H : f ≫ g = k) : g' ≫ f' = k' := by
  calc g' ≫ f' = k' ≫ (f ≫ g) ≫ g' ≫ f' := by rw [H]; simp [reassoc_of% hk]
    _ = k' := by simp [hf, reassoc_of% hg]

lemma map_prod_hom_inv (T : C × C ⥤ C) {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    T.map (e.hom ×ₘ e'.hom) ≫ T.map (e.inv ×ₘ e'.inv) = 𝟙 _ :=
  (T.mapIso (Iso.prod e e')).hom_inv_id

lemma map_prod_inv_hom (T : C × C ⥤ C) {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    T.map (e.inv ×ₘ e'.inv) ≫ T.map (e.hom ×ₘ e'.hom) = 𝟙 _ :=
  (T.mapIso (Iso.prod e e')).inv_hom_id

theorem monoidalCategory_agreement :
    Nonempty (MonoidalCategory.{v} C) ↔
      ∃ (T : C × C ⥤ C) (I : C)
        (a : ∀ V W U : C, T.obj (V, T.obj (W, U)) ≅ T.obj (T.obj (V, W), U))
        (ℓ : ∀ V : C, V ≅ T.obj (V, I)) (r : ∀ V : C, V ≅ T.obj (I, V)),
        (∀ {V V' W W' U U' : C} (f : V ⟶ V') (g : W ⟶ W') (h : U ⟶ U'),
          T.map (f ×ₘ T.map (g ×ₘ h)) ≫ (a V' W' U').hom =
            (a V W U).hom ≫ T.map (T.map (f ×ₘ g) ×ₘ h)) ∧
        (∀ {V V' : C} (f : V ⟶ V'), f ≫ (ℓ V').hom = (ℓ V).hom ≫ T.map (f ×ₘ 𝟙 I)) ∧
        (∀ {V V' : C} (f : V ⟶ V'), f ≫ (r V').hom = (r V).hom ≫ T.map (𝟙 I ×ₘ f)) ∧
        (∀ U V W X : C, T.map (𝟙 U ×ₘ (a V W X).hom) ≫ (a U (T.obj (V, W)) X).hom ≫
            T.map ((a U V W).hom ×ₘ 𝟙 X) =
          (a U V (T.obj (W, X))).hom ≫ (a (T.obj (U, V)) W X).hom) ∧
        (∀ V W : C, T.map (𝟙 V ×ₘ (r W).hom) ≫ (a V I W).hom = T.map ((ℓ V).hom ×ₘ 𝟙 W)) := by
  constructor
  · rintro ⟨M⟩
    refine ⟨tensor C, 𝟙_ C, fun V W U => (α_ V W U).symm, fun V => (ρ_ V).symm,
      fun V => (λ_ V).symm, ?_, ?_, ?_, ?_, ?_⟩
    · intros; simp
    · intros; simp
    · intros; simp
    · intros; simp
    · intros; simp
  · rintro ⟨T, I, a, ℓ, r, ha, hℓ, hr, hp, ht⟩
    let : MonoidalCategoryStruct C :=
      { tensorObj := fun X Y => T.obj (X, Y)
        whiskerLeft := fun X _ _ f => T.map (𝟙 X ×ₘ f)
        whiskerRight := fun f Y => T.map (f ×ₘ 𝟙 Y)
        tensorHom := fun f g => T.map (f ×ₘ g)
        tensorUnit := I
        associator := fun X Y Z => (a X Y Z).symm
        leftUnitor := fun X => (r X).symm
        rightUnitor := fun X => (ℓ X).symm }
    exact ⟨MonoidalCategory.ofTensorHom
      (id_tensorHom_id := fun X Y => T.map_id (X, Y))
      (id_tensorHom := fun _ _ _ _ => rfl)
      (tensorHom_id := fun _ _ => rfl)
      (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (T.map_comp (f₁ ×ₘ f₂) (g₁ ×ₘ g₂)).symm)
      (associator_naturality := fun f₁ f₂ f₃ => comp_inv_of_comp_hom (ha f₁ f₂ f₃))
      (leftUnitor_naturality := fun f => (comp_inv_of_comp_hom (hr f)))
      (rightUnitor_naturality := fun f => (comp_inv_of_comp_hom (hℓ f)))
      (pentagon := fun W X Y Z => inv_of_comp₃
        (map_prod_hom_inv T (Iso.refl W) (a X Y Z)) (a _ _ _).hom_inv_id
        (map_prod_hom_inv T (a W X Y) (Iso.refl Z)) (a _ _ _).inv_hom_id
        (a _ _ _).inv_hom_id (hp W X Y Z))
      (triangle := fun X Y => inv_of_comp₂
        (map_prod_hom_inv T (Iso.refl X) (r Y)) (a _ _ _).hom_inv_id
        (map_prod_inv_hom T (ℓ X) (Iso.refl Y)) (ht X Y))⟩

end Monoidal


section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

theorem exactPairing_iff_source (V Vs : C) :
    Nonempty (ExactPairing V Vs) ↔
      ∃ (ev : Vs ⊗ V ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ V ⊗ Vs),
        (λ_ V).inv ≫ b ▷ V ≫ (α_ V Vs V).hom ≫ V ◁ ev ≫ (ρ_ V).hom = 𝟙 V ∧
        (ρ_ Vs).inv ≫ Vs ◁ b ≫ (α_ Vs V Vs).inv ≫ ev ▷ Vs ≫ (λ_ Vs).hom = 𝟙 Vs := by
  constructor
  · rintro ⟨P⟩
    refine ⟨ε_ V Vs, η_ V Vs, ?_, ?_⟩
    · rw [reassoc_of% ExactPairing.evaluation_coevaluation V Vs]; simp
    · rw [reassoc_of% ExactPairing.coevaluation_evaluation V Vs]; simp
  · rintro ⟨ev, b, h₁, h₂⟩
    refine ⟨⟨b, ev, ?_, ?_⟩⟩
    · rw [Iso.eq_comp_inv, ← Category.comp_id (ρ_ Vs).hom, ← Iso.inv_comp_eq]
      simpa only [Category.assoc] using h₂
    · rw [Iso.eq_comp_inv, ← Category.comp_id (λ_ V).hom, ← Iso.inv_comp_eq]
      simpa only [Category.assoc] using h₁

theorem rightRigidCategory_agreement :
    Nonempty (RightRigidCategory C) ↔
      ∀ V : C, ∃ (Vs : C) (ev : Vs ⊗ V ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ V ⊗ Vs),
        (λ_ V).inv ≫ b ▷ V ≫ (α_ V Vs V).hom ≫ V ◁ ev ≫ (ρ_ V).hom = 𝟙 V ∧
        (ρ_ Vs).inv ≫ Vs ◁ b ≫ (α_ Vs V Vs).inv ≫ ev ▷ Vs ≫ (λ_ Vs).hom = 𝟙 Vs := by
  constructor
  · rintro ⟨R⟩ V
    have hV : HasRightDual V := R.rightDual V
    exact ⟨Vᘁ, (exactPairing_iff_source V Vᘁ).1 ⟨hV.exact⟩⟩
  · intro h
    choose Vs P using fun V => (fun ⟨Vs, hVs⟩ => ⟨Vs, (exactPairing_iff_source V Vs).2 hVs⟩ :
      (∃ Vs, _) → ∃ Vs, Nonempty (ExactPairing V Vs)) (h V)
    exact ⟨{ rightDual := fun V => { rightDual := Vs V, exact := (P V).some } }⟩

end Rigid

end Aliases.ExtraA
