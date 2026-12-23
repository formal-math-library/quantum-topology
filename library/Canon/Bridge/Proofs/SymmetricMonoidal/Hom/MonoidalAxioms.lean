/-
The monoidal axioms of homomorphism data, in unbundled form.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Data

/-!
# The monoidal axioms of a symmetric monoidal homomorphism, unbundled

The axioms (HTA1) and (HTA2) of a homomorphism between bundled symmetric monoidal bicategories
are those of its unbundled data.

## Main results

* `Canon.Bridge.Hom.homData_hta1`, `Canon.Bridge.Hom.homData_hta2`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge.Hom

/-- The two readings of (HTA1) over plain cells, from the upper and from the lower path. -/
theorem hta1_core {C : Type*} [Bicategory C]
    {O P₁ P₂ P₃ P₄ P₅ Z S₁ S₂ S₃ S₄ S₅ L₁ Q₁ Q₂ Q B₁ B₂ M₁ N₁ M₂ : C}
    {p₁ : O ⟶ P₁} {p₂ : P₁ ⟶ P₂} {p₃ : P₂ ⟶ P₃} {w₄ : P₃ ⟶ P₄} {w₅ : P₄ ⟶ P₅} {w₆ : P₅ ⟶ Z}
    {s₁ : O ⟶ S₁} {s₂ : S₁ ⟶ S₂} {s₃ : S₂ ⟶ S₃} {e₁ : S₃ ⟶ S₄} {e₂ : S₄ ⟶ S₅} {e₃ : S₅ ⟶ Z}
    {f₁ : S₃ ⟶ N₁} {f₂ : N₁ ⟶ Z} {l₁ : O ⟶ L₁} {l₂ : L₁ ⟶ P₃}
    {q₂ : P₁ ⟶ Q₁} {q₃ : Q₁ ⟶ Q₂} {g₁ : S₂ ⟶ Q₂} {c₁ : Q₂ ⟶ S₄}
    {a₂ : Q₁ ⟶ B₁} {b₁ : P₂ ⟶ B₁} {b₂ : B₁ ⟶ B₂} {c₂ : B₂ ⟶ S₅} {g₃ : B₂ ⟶ P₅}
    {l₁' : S₁ ⟶ M₁} {m₂ : M₁ ⟶ M₂} {m₃ : M₂ ⟶ N₁} {n₁ : L₁ ⟶ M₁}
    {o₁ : L₁ ⟶ Q} {o₂ : Q ⟶ M₂} {l₂' : Q ⟶ P₄}
    (F₁ : g₁ ≫ c₁ ≅ s₃ ≫ e₁) (T₁ : p₁ ≫ q₂ ≫ q₃ ≅ s₁ ≫ s₂ ≫ g₁)
    (W₁ : a₂ ≫ b₂ ≫ c₂ ≅ q₃ ≫ c₁ ≫ e₂) (A₂ : q₂ ≫ a₂ ≅ p₂ ≫ b₁)
    (F₃ : g₃ ≫ w₆ ≅ c₂ ≫ e₃) (T₃ : p₃ ≫ w₄ ≫ w₅ ≅ b₁ ≫ b₂ ≫ g₃)
    (N : p₁ ≫ p₂ ≫ p₃ ≅ l₁ ≫ l₂) (k : e₁ ≫ e₂ ≫ e₃ ⟶ f₁ ≫ f₂)
    (W₂ : l₁' ≫ m₂ ≫ m₃ ≅ s₂ ≫ s₃ ≫ f₁) (A₄ : s₁ ≫ l₁' ≅ l₁ ≫ n₁) (I : n₁ ≫ m₂ ≅ o₁ ≫ o₂)
    (W₃ : l₂' ≫ w₅ ≫ w₆ ≅ o₂ ≫ m₃ ≫ f₂) (A₅ : o₁ ≫ l₂' ≅ l₂ ≫ w₄)
    :
    𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ e₁ ≫ e₂ ≫ e₃) ⊗≫ (s₁ ≫ s₂) ◁ F₁.inv ▷ (e₂ ≫ e₃) ⊗≫ T₁.inv ▷ (c₁ ≫ e₂ ≫ e₃) ⊗≫
        (p₁ ≫ q₂) ◁ W₁.inv ▷ e₃ ⊗≫ p₁ ◁ A₂.hom ▷ (b₂ ≫ c₂ ≫ e₃) ⊗≫
        (p₁ ≫ p₂ ≫ b₁ ≫ b₂) ◁ F₃.inv ⊗≫ (p₁ ≫ p₂) ◁ T₃.inv ▷ w₆ ⊗≫
        N.hom ▷ (w₄ ≫ w₅ ≫ w₆) ⊗≫ 𝟙 (l₁ ≫ l₂ ≫ w₄ ≫ w₅ ≫ w₆) =
      (𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ e₁ ≫ e₂ ≫ e₃) ⊗≫ (s₁ ≫ s₂ ≫ s₃) ◁ k ⊗≫ s₁ ◁ W₂.inv ▷ f₂ ⊗≫
        A₄.hom ▷ (m₂ ≫ m₃ ≫ f₂) ⊗≫ l₁ ◁ I.hom ▷ (m₃ ≫ f₂) ⊗≫ (l₁ ≫ o₁) ◁ W₃.inv ⊗≫
        l₁ ◁ A₅.hom ▷ (w₅ ≫ w₆) ⊗≫ 𝟙 (l₁ ≫ l₂ ≫ w₄ ≫ w₅ ≫ w₆)) ↔
    𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ w₄ ≫ w₅ ≫ w₆) ⊗≫ N.hom ▷ (w₄ ≫ w₅ ≫ w₆) ⊗≫
        l₁ ◁ A₅.inv ▷ (w₅ ≫ w₆) ⊗≫ l₁ ◁ o₁ ◁ W₃.hom ⊗≫ l₁ ◁ I.inv ▷ (m₃ ≫ f₂) ⊗≫
        A₄.inv ▷ (m₂ ≫ m₃ ≫ f₂) ⊗≫ s₁ ◁ W₂.hom ▷ f₂ ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ f₁ ≫ f₂) =
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ w₄ ≫ w₅ ≫ w₆) ⊗≫ p₁ ◁ p₂ ◁ T₃.hom ▷ w₆ ⊗≫
        p₁ ◁ p₂ ◁ b₁ ◁ b₂ ◁ F₃.hom ⊗≫ p₁ ◁ A₂.inv ▷ (b₂ ≫ c₂ ≫ e₃) ⊗≫
        p₁ ◁ q₂ ◁ W₁.hom ▷ e₃ ⊗≫ T₁.hom ▷ (c₁ ≫ e₂ ≫ e₃) ⊗≫
        s₁ ◁ s₂ ◁ F₁.hom ▷ (e₂ ≫ e₃) ⊗≫ s₁ ◁ s₂ ◁ s₃ ◁ k ⊗≫
        𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ f₁ ≫ f₂) := by
  let A := whiskerLeftIso (s₁ ≫ s₂) (whiskerRightIso F₁ (e₂ ≫ e₃)).symm ≪⊗≫
    whiskerRightIso T₁.symm (c₁ ≫ e₂ ≫ e₃) ≪⊗≫
    whiskerLeftIso (p₁ ≫ q₂) (whiskerRightIso W₁.symm e₃) ≪⊗≫
    whiskerLeftIso p₁ (whiskerRightIso A₂ (b₂ ≫ c₂ ≫ e₃)) ≪⊗≫
    whiskerLeftIso (p₁ ≫ p₂ ≫ b₁ ≫ b₂) F₃.symm ≪⊗≫
    whiskerLeftIso (p₁ ≫ p₂) (whiskerRightIso T₃.symm w₆)
  let B := whiskerLeftIso s₁ (whiskerRightIso W₂.symm f₂) ≪⊗≫
    whiskerRightIso A₄ (m₂ ≫ m₃ ≫ f₂) ≪⊗≫ whiskerLeftIso l₁ (whiskerRightIso I (m₃ ≫ f₂)) ≪⊗≫
    whiskerLeftIso (l₁ ≫ o₁) W₃.symm ≪⊗≫ whiskerLeftIso l₁ (whiskerRightIso A₅ (w₅ ≫ w₆))
  constructor
  · intro h
    calc _ = 𝟙 _ ⊗≫ (A.inv ≫ A.hom) ⊗≫ N.hom ▷ (w₄ ≫ w₅ ≫ w₆) ⊗≫ B.inv ⊗≫
          𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ f₁ ≫ f₂) := by
          rw [A.inv_hom_id]
          simp [B, bicategoricalIsoComp]
          bicategory
      _ = 𝟙 _ ⊗≫ A.inv ⊗≫ (𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ e₁ ≫ e₂ ≫ e₃) ⊗≫
          (s₁ ≫ s₂) ◁ F₁.inv ▷ (e₂ ≫ e₃) ⊗≫ T₁.inv ▷ (c₁ ≫ e₂ ≫ e₃) ⊗≫
          (p₁ ≫ q₂) ◁ W₁.inv ▷ e₃ ⊗≫ p₁ ◁ A₂.hom ▷ (b₂ ≫ c₂ ≫ e₃) ⊗≫
          (p₁ ≫ p₂ ≫ b₁ ≫ b₂) ◁ F₃.inv ⊗≫ (p₁ ≫ p₂) ◁ T₃.inv ▷ w₆ ⊗≫
          N.hom ▷ (w₄ ≫ w₅ ≫ w₆) ⊗≫ 𝟙 (l₁ ≫ l₂ ≫ w₄ ≫ w₅ ≫ w₆)) ⊗≫ B.inv ⊗≫
          𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ f₁ ≫ f₂) := by
          simp only [A, B, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
            Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
            whiskerRightIso_inv]
          bicategory
      _ = 𝟙 _ ⊗≫ A.inv ⊗≫ (s₁ ≫ s₂ ≫ s₃) ◁ k ⊗≫ (B.hom ≫ B.inv) ⊗≫
          𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ f₁ ≫ f₂) := by
          rw [h]
          simp only [A, B, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
            Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
            whiskerRightIso_inv]
          bicategory
      _ = _ := by
          rw [B.hom_inv_id]
          simp [A, bicategoricalIsoComp]
          bicategory
  · intro h
    calc _ = 𝟙 _ ⊗≫ A.hom ⊗≫ N.hom ▷ (w₄ ≫ w₅ ≫ w₆) ⊗≫ (B.inv ≫ B.hom) ⊗≫
          𝟙 (l₁ ≫ l₂ ≫ w₄ ≫ w₅ ≫ w₆) := by
          rw [B.inv_hom_id]
          simp only [A, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom, whiskerRightIso_inv]
          bicategory
      _ = 𝟙 _ ⊗≫ A.hom ⊗≫ (𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ w₄ ≫ w₅ ≫ w₆) ⊗≫ N.hom ▷ (w₄ ≫ w₅ ≫ w₆) ⊗≫
        l₁ ◁ A₅.inv ▷ (w₅ ≫ w₆) ⊗≫ l₁ ◁ o₁ ◁ W₃.hom ⊗≫ l₁ ◁ I.inv ▷ (m₃ ≫ f₂) ⊗≫
        A₄.inv ▷ (m₂ ≫ m₃ ≫ f₂) ⊗≫ s₁ ◁ W₂.hom ▷ f₂ ⊗≫ 𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ f₁ ≫ f₂)) ⊗≫ B.hom ⊗≫
          𝟙 (l₁ ≫ l₂ ≫ w₄ ≫ w₅ ≫ w₆) := by
          simp only [A, B, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
            Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
            whiskerRightIso_inv]
          bicategory
      _ = 𝟙 _ ⊗≫ (A.hom ≫ A.inv) ⊗≫ (s₁ ≫ s₂ ≫ s₃) ◁ k ⊗≫ B.hom ⊗≫
          𝟙 (l₁ ≫ l₂ ≫ w₄ ≫ w₅ ≫ w₆) := by
          rw [h]
          simp only [A, B, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
            Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
            whiskerRightIso_inv]
          bicategory
      _ = _ := by
          rw [A.hom_inv_id]
          simp [B, bicategoricalIsoComp]
          bicategory

/-- The image of a cell between two composites of three, with two of the composites
contracted. -/
theorem map₂_contract₃ {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D)
    {a b c d b' c' : C} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {e : b ⟶ d} {r : a ⟶ d}
    {f' : a ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d} {e' : b' ⟶ d} {r' : a ⟶ d}
    (i : g ≫ h ≅ e) (j : f ≫ e ≅ r) (m : r ⟶ r') (i' : g' ≫ h' ≅ e') (j' : f' ≫ e' ≅ r') :
    (whiskerLeftIso (T.map f) ((T.mapComp g h).symm ≪≫ T.map₂Iso i) ≪≫ (T.mapComp f e).symm ≪≫
          T.map₂Iso j).hom ≫ T.map₂ m ≫
        (whiskerLeftIso (T.map f') ((T.mapComp g' h').symm ≪≫ T.map₂Iso i') ≪≫
          (T.mapComp f' e').symm ≪≫ T.map₂Iso j').inv =
      T.map f ◁ (T.mapComp g h).inv ≫ (T.mapComp f (g ≫ h)).inv ≫
        T.map₂ (f ◁ i.hom ≫ j.hom ≫ m ≫ j'.inv ≫ f' ◁ i'.inv) ≫
        (T.mapComp f' (g' ≫ h')).hom ≫ T.map f' ◁ (T.mapComp g' h').hom := by
  simp [Pseudofunctor.map₂_whisker_left]

/-- A threefold tensor with an identity on the right, pasted from the tensorator. -/
theorem tensorIso33_right {B : Type*} [Bicategory B] (S : TensorAssociator B)
    {a b c d b' c' e : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'}
    {y₃ : c' ⟶ d} (η : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    (whiskerLeftIso _ (tensorator S.tensor x₂ x₃ (𝟙 e) (𝟙 e) ≪≫
          S.tensorHomIso (Iso.refl _) (λ_ (𝟙 e))) ≪≫ tensorator S.tensor x₁ _ (𝟙 e) (𝟙 e) ≪≫
          S.tensorHomIso (Iso.refl _) (λ_ (𝟙 e))).hom ≫
        S.tensor.map₂ (η.hom ×ₘ 𝟙 (𝟙 e)) ≫
      (whiskerLeftIso _ (tensorator S.tensor y₂ y₃ (𝟙 e) (𝟙 e) ≪≫
          S.tensorHomIso (Iso.refl _) (λ_ (𝟙 e))) ≪≫ tensorator S.tensor y₁ _ (𝟙 e) (𝟙 e) ≪≫
          S.tensorHomIso (Iso.refl _) (λ_ (𝟙 e))).inv =
      (S.tensorIso33 η.symm (Iso.refl (𝟙 e ≫ 𝟙 e ≫ 𝟙 e))).inv := by
  refine (map₂_contract₃ S.tensor (f := x₁ ×ₘ 𝟙 e) (g := x₂ ×ₘ 𝟙 e) (h := x₃ ×ₘ 𝟙 e)
    (f' := y₁ ×ₘ 𝟙 e) (g' := y₂ ×ₘ 𝟙 e) (h' := y₃ ×ₘ 𝟙 e)
    (Iso.prod (Iso.refl (x₂ ≫ x₃)) (λ_ (𝟙 e))) (Iso.prod (Iso.refl (x₁ ≫ x₂ ≫ x₃)) (λ_ (𝟙 e)))
    (η.hom ×ₘ 𝟙 (𝟙 e))
    (Iso.prod (Iso.refl (y₂ ≫ y₃)) (λ_ (𝟙 e)))
    (Iso.prod (Iso.refl (y₁ ≫ y₂ ≫ y₃)) (λ_ (𝟙 e)))).trans ?_
  simp only [TensorAssociator.tensorIso33, TensorAssociator.tensorHomIso, tensorator,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
  congr! 3
  refine congrArg S.tensor.map₂ (Prod.ext ?_ ?_)
  all_goals simp

/-- A threefold tensor with an identity on the left, pasted from the tensorator. -/
theorem tensorIso33_left {B : Type*} [Bicategory B] (S : TensorAssociator B)
    {a b c d b' c' e : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'}
    {y₃ : c' ⟶ d} (η : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    (whiskerLeftIso _ (tensorator S.tensor (𝟙 e) (𝟙 e) x₂ x₃ ≪≫
          S.tensorHomIso (λ_ (𝟙 e)) (Iso.refl _)) ≪≫ tensorator S.tensor (𝟙 e) (𝟙 e) x₁ _ ≪≫
          S.tensorHomIso (λ_ (𝟙 e)) (Iso.refl _)).hom ≫
        S.tensor.map₂ (𝟙 (𝟙 e) ×ₘ η.hom) ≫
      (whiskerLeftIso _ (tensorator S.tensor (𝟙 e) (𝟙 e) y₂ y₃ ≪≫
          S.tensorHomIso (λ_ (𝟙 e)) (Iso.refl _)) ≪≫ tensorator S.tensor (𝟙 e) (𝟙 e) y₁ _ ≪≫
          S.tensorHomIso (λ_ (𝟙 e)) (Iso.refl _)).inv =
      (S.tensorIso33 (Iso.refl (𝟙 e ≫ 𝟙 e ≫ 𝟙 e)) η.symm).inv := by
  refine (map₂_contract₃ S.tensor (f := 𝟙 e ×ₘ x₁) (g := 𝟙 e ×ₘ x₂) (h := 𝟙 e ×ₘ x₃)
    (f' := 𝟙 e ×ₘ y₁) (g' := 𝟙 e ×ₘ y₂) (h' := 𝟙 e ×ₘ y₃)
    (Iso.prod (λ_ (𝟙 e)) (Iso.refl (x₂ ≫ x₃))) (Iso.prod (λ_ (𝟙 e)) (Iso.refl (x₁ ≫ x₂ ≫ x₃)))
    (𝟙 (𝟙 e) ×ₘ η.hom)
    (Iso.prod (λ_ (𝟙 e)) (Iso.refl (y₂ ≫ y₃)))
    (Iso.prod (λ_ (𝟙 e)) (Iso.refl (y₁ ≫ y₂ ≫ y₃)))).trans ?_
  simp only [TensorAssociator.tensorIso33, TensorAssociator.tensorHomIso, tensorator,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
  congr! 3
  refine congrArg S.tensor.map₂ (Prod.ext ?_ ?_)
  all_goals simp

/-- The two readings of (HTA2) over plain cells, from the upper and from the lower path. -/
theorem hta2_core {C : Type*} [Bicategory C]
    {O U₁ U₂ T₂' S₂' S₃' Q₁ R₁ R₂ R₃ : C}
    {u₁ : O ⟶ U₁} {u₂ : U₁ ⟶ U₂} {u₃' : U₂ ⟶ O}
    {χ₁ : O ⟶ T₂'} {e₁ : T₂' ⟶ S₂'} {e₂ : S₂' ⟶ S₃'} {e₃ : S₃' ⟶ T₂'}
    {g₁ : O ⟶ Q₁} {c₁ : Q₁ ⟶ S₂'} {q₂ : U₁ ⟶ R₁} {q₃ : R₁ ⟶ Q₁}
    {a₂ : R₁ ⟶ R₂} {b₁ : U₂ ⟶ R₂} {b₂ : R₂ ⟶ R₃} {c₂ : R₃ ⟶ S₃'} {g₃ : R₃ ⟶ O}
    (F₁ : g₁ ≫ c₁ ≅ χ₁ ≫ e₁) (T₁ : g₁ ≅ u₁ ≫ q₂ ≫ q₃)
    (W₁ : a₂ ≫ b₂ ≫ c₂ ≅ q₃ ≫ c₁ ≫ e₂) (A₂ : q₂ ≫ a₂ ≅ u₂ ≫ b₁)
    (F₃ : g₃ ≫ χ₁ ≅ c₂ ≫ e₃) (T₃ : u₃' ≅ b₁ ≫ b₂ ≫ g₃)
    (μ : u₁ ≫ u₂ ≫ u₃' ≅ 𝟙 O) (k : e₁ ≫ e₂ ≫ e₃ ⟶ 𝟙 T₂')
    :
    𝟙 (χ₁ ≫ e₁ ≫ e₂ ≫ e₃) ⊗≫ F₁.inv ▷ (e₂ ≫ e₃) ⊗≫ T₁.hom ▷ (c₁ ≫ e₂ ≫ e₃) ⊗≫
        (u₁ ≫ q₂) ◁ W₁.inv ▷ e₃ ⊗≫ u₁ ◁ A₂.hom ▷ (b₂ ≫ c₂ ≫ e₃) ⊗≫
        (u₁ ≫ u₂ ≫ b₁ ≫ b₂) ◁ F₃.inv ⊗≫ (u₁ ≫ u₂) ◁ T₃.inv ▷ χ₁ ⊗≫ μ.hom ▷ χ₁ ⊗≫ 𝟙 χ₁ =
      𝟙 (χ₁ ≫ e₁ ≫ e₂ ≫ e₃) ⊗≫ χ₁ ◁ k ⊗≫ 𝟙 χ₁ ↔
    𝟙 (u₁ ≫ u₂ ≫ u₃' ≫ χ₁) ⊗≫ μ.hom ▷ χ₁ ⊗≫ 𝟙 χ₁ =
      𝟙 (u₁ ≫ u₂ ≫ u₃' ≫ χ₁) ⊗≫ u₁ ◁ u₂ ◁ T₃.hom ▷ χ₁ ⊗≫ u₁ ◁ u₂ ◁ b₁ ◁ b₂ ◁ F₃.hom ⊗≫
        u₁ ◁ A₂.inv ▷ (b₂ ≫ c₂ ≫ e₃) ⊗≫ u₁ ◁ q₂ ◁ W₁.hom ▷ e₃ ⊗≫
        T₁.inv ▷ (c₁ ≫ e₂ ≫ e₃) ⊗≫ F₁.hom ▷ (e₂ ≫ e₃) ⊗≫ χ₁ ◁ k ⊗≫ 𝟙 χ₁ := by
  let A := (whiskerRightIso F₁ (e₂ ≫ e₃)).symm ≪⊗≫ whiskerRightIso T₁ (c₁ ≫ e₂ ≫ e₃) ≪⊗≫
    whiskerLeftIso (u₁ ≫ q₂) (whiskerRightIso W₁.symm e₃) ≪⊗≫
    whiskerLeftIso u₁ (whiskerRightIso A₂ (b₂ ≫ c₂ ≫ e₃)) ≪⊗≫
    whiskerLeftIso (u₁ ≫ u₂ ≫ b₁ ≫ b₂) F₃.symm ≪⊗≫
    whiskerLeftIso (u₁ ≫ u₂) (whiskerRightIso T₃.symm χ₁)
  constructor
  · intro h
    calc _ = 𝟙 _ ⊗≫ (A.inv ≫ A.hom) ⊗≫ μ.hom ▷ χ₁ ⊗≫ 𝟙 χ₁ := by
          rw [A.inv_hom_id]
          bicategory
      _ = 𝟙 _ ⊗≫ A.inv ⊗≫ (𝟙 (χ₁ ≫ e₁ ≫ e₂ ≫ e₃) ⊗≫ F₁.inv ▷ (e₂ ≫ e₃) ⊗≫
          T₁.hom ▷ (c₁ ≫ e₂ ≫ e₃) ⊗≫ (u₁ ≫ q₂) ◁ W₁.inv ▷ e₃ ⊗≫
          u₁ ◁ A₂.hom ▷ (b₂ ≫ c₂ ≫ e₃) ⊗≫ (u₁ ≫ u₂ ≫ b₁ ≫ b₂) ◁ F₃.inv ⊗≫
          (u₁ ≫ u₂) ◁ T₃.inv ▷ χ₁ ⊗≫ μ.hom ▷ χ₁ ⊗≫ 𝟙 χ₁) := by
          simp only [A, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
            Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
            whiskerRightIso_inv]
          bicategory
      _ = _ := by
          rw [h]
          simp only [A, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
            whiskerRightIso_hom, whiskerRightIso_inv]
          bicategory
  · intro h
    calc _ = 𝟙 _ ⊗≫ A.hom ⊗≫ (𝟙 (u₁ ≫ u₂ ≫ u₃' ≫ χ₁) ⊗≫ μ.hom ▷ χ₁ ⊗≫ 𝟙 χ₁) ⊗≫ 𝟙 χ₁ := by
          simp only [A, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom, whiskerRightIso_inv]
          bicategory
      _ = 𝟙 _ ⊗≫ (A.hom ≫ A.inv) ⊗≫ χ₁ ◁ k ⊗≫ 𝟙 χ₁ := by
          rw [h]
          simp only [A, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
            Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
            whiskerRightIso_inv]
          bicategory
      _ = _ := by
          rw [A.hom_inv_id]
          bicategory

/-- The image of a cell out of a composite of three, with two of the composites contracted. -/
theorem map₂_contract₃_left {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D)
    {a b c d : C} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {e : b ⟶ d} {r r' : a ⟶ d}
    (i : g ≫ h ≅ e) (j : f ≫ e ≅ r) (m : r ⟶ r') :
    (whiskerLeftIso (T.map f) ((T.mapComp g h).symm ≪≫ T.map₂Iso i) ≪≫ (T.mapComp f e).symm ≪≫
          T.map₂Iso j).hom ≫ T.map₂ m =
      T.map f ◁ (T.mapComp g h).inv ≫ (T.mapComp f (g ≫ h)).inv ≫
        T.map₂ (f ◁ i.hom ≫ j.hom ≫ m) := by
  simp [Pseudofunctor.map₂_whisker_left]

/-- A cell into a threefold tensor with an identity on the right. -/
theorem tensorIso13_right {B : Type*} [Bicategory B] (S : TensorAssociator B)
    {a d b' c' e : B} {x : a ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    (η : x ≅ y₁ ≫ y₂ ≫ y₃) :
    (whiskerLeftIso _ (tensorator S.tensor y₂ y₃ (𝟙 e) (𝟙 e) ≪≫
          S.tensorHomIso (Iso.refl _) (λ_ (𝟙 e))) ≪≫ tensorator S.tensor y₁ _ (𝟙 e) (𝟙 e) ≪≫
          S.tensorHomIso (Iso.refl _) (λ_ (𝟙 e))).hom ≫ S.tensor.map₂ (η.inv ×ₘ 𝟙 (𝟙 e)) =
      (S.tensorIso13 η (λ_ (𝟙 e ≫ 𝟙 e) ≪≫ λ_ (𝟙 e)).symm).inv := by
  refine (map₂_contract₃_left S.tensor (f := y₁ ×ₘ 𝟙 e) (g := y₂ ×ₘ 𝟙 e) (h := y₃ ×ₘ 𝟙 e)
    (Iso.prod (Iso.refl (y₂ ≫ y₃)) (λ_ (𝟙 e))) (Iso.prod (Iso.refl (y₁ ≫ y₂ ≫ y₃)) (λ_ (𝟙 e)))
    (η.inv ×ₘ 𝟙 (𝟙 e))).trans ?_
  simp only [TensorAssociator.tensorIso13, TensorAssociator.tensorHomIso, tensorator,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
  congr! 3
  refine congrArg S.tensor.map₂ (Prod.ext ?_ ?_) <;> simp
  bicategory

/-- A cell from a threefold tensor with an identity on the left. -/
theorem tensorIso13_left {B : Type*} [Bicategory B] (S : TensorAssociator B)
    {a d b' c' e : B} {x : a ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    (η : x ≅ y₁ ≫ y₂ ≫ y₃) :
    S.tensor.map₂ (𝟙 (𝟙 e) ×ₘ η.hom) ≫
      (whiskerLeftIso _ (tensorator S.tensor (𝟙 e) (𝟙 e) y₂ y₃ ≪≫
          S.tensorHomIso (λ_ (𝟙 e)) (Iso.refl _)) ≪≫ tensorator S.tensor (𝟙 e) (𝟙 e) y₁ _ ≪≫
          S.tensorHomIso (λ_ (𝟙 e)) (Iso.refl _)).inv =
      (S.tensorIso13 (λ_ (𝟙 e ≫ 𝟙 e) ≪≫ λ_ (𝟙 e)).symm η).hom := by
  have key : (whiskerLeftIso _ (tensorator S.tensor (𝟙 e) (𝟙 e) y₂ y₃ ≪≫
          S.tensorHomIso (λ_ (𝟙 e)) (Iso.refl _)) ≪≫ tensorator S.tensor (𝟙 e) (𝟙 e) y₁ _ ≪≫
          S.tensorHomIso (λ_ (𝟙 e)) (Iso.refl _)).hom ≫ S.tensor.map₂ (𝟙 (𝟙 e) ×ₘ η.inv) =
      (S.tensorIso13 (λ_ (𝟙 e ≫ 𝟙 e) ≪≫ λ_ (𝟙 e)).symm η).inv := by
    refine (map₂_contract₃_left S.tensor (f := 𝟙 e ×ₘ y₁) (g := 𝟙 e ×ₘ y₂) (h := 𝟙 e ×ₘ y₃)
      (Iso.prod (λ_ (𝟙 e)) (Iso.refl (y₂ ≫ y₃))) (Iso.prod (λ_ (𝟙 e)) (Iso.refl (y₁ ≫ y₂ ≫ y₃)))
      (𝟙 (𝟙 e) ×ₘ η.inv)).trans ?_
    simp only [TensorAssociator.tensorIso13, TensorAssociator.tensorHomIso, tensorator,
      Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
    congr! 3
    refine congrArg S.tensor.map₂ (Prod.ext ?_ ?_) <;> simp
    bicategory
  have key' : (whiskerLeftIso _ (tensorator S.tensor (𝟙 e) (𝟙 e) y₂ y₃ ≪≫
          S.tensorHomIso (λ_ (𝟙 e)) (Iso.refl _)) ≪≫ tensorator S.tensor (𝟙 e) (𝟙 e) y₁ _ ≪≫
          S.tensorHomIso (λ_ (𝟙 e)) (Iso.refl _)) ≪≫
        S.tensor.map₂Iso (Iso.prod (Iso.refl (𝟙 e)) η.symm) =
      (S.tensorIso13 (λ_ (𝟙 e ≫ 𝟙 e) ≪≫ λ_ (𝟙 e)).symm η).symm := Iso.ext key
  exact congrArg Iso.inv key'

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}} (H : OurData M N)

set_option maxHeartbeats 2000000 in
-- the pastings on both sides are compared cell by cell
/-- (HTA1) holds for homomorphism data exactly when it holds for their unbundled data. -/
theorem homData_hta1 :
    H.toMonoidalHomomorphismData.HTA1 M.monoidal N.monoidal ↔ ∀ a b c d : M.carrier,
    @Canon.SymmetricMonoidalHomomorphismData.HTA1 M.carrier _ (symMonData M) N.carrier _
      (symMonData N) (homData H) a b c d := by
  refine forall₄_congr fun a b c d => ?_
  let S' := N.monoidal.toTensorAssociator
  let S := M.monoidal.toTensorAssociator
  have := hta1_core
    (whiskerRightIso (S'.tensorHomIso (Iso.refl (H.map (S.assocApp a b c))) (H.mapId d).symm)
      (H.χApp (S.tensorObj a (S.tensorObj b c)) d) ≪≫ H.χNat (S.assocApp a b c) (𝟙 d))
    (S'.tensorIso33 (H.ωFig a b c).symm
      (Iso.refl (𝟙 (H.obj d) ≫ 𝟙 (H.obj d) ≫ 𝟙 (H.obj d)))).symm
    (H.ωFig a (S.tensorObj b c) d)
    (S'.assocNat (𝟙 (H.obj a)) (H.χApp b c) (𝟙 (H.obj d)))
    (whiskerRightIso (S'.tensorHomIso (H.mapId a).symm (Iso.refl (H.map (S.assocApp b c d))))
      (H.χApp a (S.tensorObj b (S.tensorObj c d))) ≪≫ H.χNat (𝟙 a) (S.assocApp b c d))
    (S'.tensorIso33 (Iso.refl (𝟙 (H.obj a) ≫ 𝟙 (H.obj a) ≫ 𝟙 (H.obj a)))
      (H.ωFig b c d).symm).symm
    (N.monoidal.pentagonator.app (H.obj a) (H.obj b) (H.obj c) (H.obj d))
    ((H.mapComp₃ _ _ _).inv ≫ H.map₂ (M.monoidal.pentagonator.app a b c d).hom ≫
      (H.mapComp _ _).hom)
    (H.ωFig (S.tensorObj a b) c d)
    (S'.assocNat (H.χApp a b) (𝟙 (H.obj c)) (𝟙 (H.obj d)) ≪≫ whiskerLeftIso _
      (S'.tensorHomIso (Iso.refl (H.χApp a b)) (S'.tensorIdIso (H.obj c) (H.obj d))))
    (S'.tensorNat (idNat (H.χApp a b)) (idNat (H.χApp c d)).symm)
    (H.ωFig a b (S.tensorObj c d))
    (whiskerRightIso (S'.tensorHomIso (S'.tensorIdIso (H.obj a) (H.obj b)).symm
      (Iso.refl (H.χApp c d))) _ ≪≫ S'.assocNat (𝟙 (H.obj a)) (𝟙 (H.obj b)) (H.χApp c d))
  rw [Iso.symm_hom, Iso.symm_hom, ← tensorIso33_left, ← tensorIso33_right] at this
  exact this

set_option maxHeartbeats 2000000 in
-- the pastings on both sides are compared cell by cell
/-- (HTA2) holds for homomorphism data exactly when it holds for their unbundled data. -/
theorem homData_hta2 :
    H.toMonoidalHomomorphismData.HTA2 M.monoidal N.monoidal ↔ ∀ a b : M.carrier,
    @Canon.SymmetricMonoidalHomomorphismData.HTA2 M.carrier _ (symMonData M) N.carrier _
      (symMonData N) (homData H) a b := by
  refine forall₂_congr fun a b => ?_
  let S' := N.monoidal.toTensorAssociator
  let S := M.monoidal.toTensorAssociator
  let U := M.monoidal.tensorUnit
  have := hta2_core
    (whiskerRightIso (S'.tensorHomIso (Iso.refl (H.map (U.rInvApp a))) (H.mapId b).symm)
      (H.χApp (S.tensorObj a U.unit) b) ≪≫ H.χNat (U.rInvApp a) (𝟙 b))
    (S'.tensorIso13 (H.δFig a)
      (λ_ (𝟙 (H.obj b) ≫ 𝟙 (H.obj b)) ≪≫ λ_ (𝟙 (H.obj b))).symm)
    (H.ωFig a U.unit b) (S'.assocNat (𝟙 (H.obj a)) H.ι.hom (𝟙 (H.obj b)))
    (whiskerRightIso (S'.tensorHomIso (H.mapId a).symm (Iso.refl (H.map (U.lApp b))))
      (H.χApp a b) ≪≫ H.χNat (𝟙 a) (U.lApp b))
    (S'.tensorIso13 (λ_ (𝟙 (H.obj a) ≫ 𝟙 (H.obj a)) ≪≫ λ_ (𝟙 (H.obj a))).symm
      (H.γFig b).symm)
    (N.monoidal.twoUnitors.μFig (H.obj a) (H.obj b))
    ((H.mapComp₃ _ _ _).inv ≫ H.map₂ (M.monoidal.twoUnitors.μFig a b).hom ≫
      (H.mapId (S.tensorObj a b)).hom) 
  rw [← tensorIso13_left, ← tensorIso13_right] at this
  exact this

end Canon.Bridge.Hom
