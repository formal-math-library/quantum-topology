/-
Two exchanges of pairs of letters in front of a forest.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ExchangeTwice
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Involution
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairBehind

/-!
# Exchanges of pairs of letters

Two letters of one colour pass two letters of another by four exchanges in front of a forest.  The
exchanges one way and back cancel by the cancellation of two exchanges of pairs.

## Main definitions

* `Push.Forest.blockExchangeCell`: the four exchanges.

## Main results

* `Push.Forest.exchangeCell_natural`: an exchange commutes with a cell behind its two letters.
* `Push.Forest.blockExchangeCell_flip`: the four exchanges one way and back cancel.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

/-- Eight cells cancelled in pairs around one slide. -/
theorem cancel_eight {B : Type u} [Bicategory.{w, v} B] {A X : B} {n₁ n₂ n₃ n₄ : A ⟶ A}
    {O₀ O₁ P₁ P₂ P₃ Q₂ : A ⟶ X}
    (b₄ : n₄ ≫ O₀ ⟶ P₁) (b₃ : n₃ ≫ P₁ ⟶ P₂) (b₂ : n₂ ≫ P₂ ⟶ P₃) (b₁ : n₁ ≫ P₃ ⟶ O₁)
    (a₄ : n₄ ≫ O₁ ⟶ P₃) (a₃ : n₃ ≫ P₃ ⟶ Q₂) (a₂ : n₂ ≫ Q₂ ⟶ P₁) (a₁ : n₁ ≫ P₁ ⟶ O₀)
    (c₃ : n₃ ≫ P₂ ⟶ P₁) (c₂ : n₂ ≫ P₁ ⟶ Q₂)
    (I₄₁ : n₄ ≫ n₁ ≅ 𝟙 A) (I₁₄ : n₁ ≫ n₄ ≅ 𝟙 A) (I₂₂ : n₂ ≫ n₂ ≅ 𝟙 A) (I₃₃ : n₃ ≫ n₃ ≅ 𝟙 A)
    (σ : n₃ ≫ n₂ ≅ n₂ ≫ n₃)
    (h₄₁ : n₄ ◁ b₁ ≫ a₄ = (α_ _ _ _).inv ≫ I₄₁.hom ▷ P₃ ≫ (λ_ _).hom)
    (h₁₄ : n₁ ◁ b₄ ≫ a₁ = (α_ _ _ _).inv ≫ I₁₄.hom ▷ O₀ ≫ (λ_ _).hom)
    (h₂₂ : n₂ ◁ c₂ ≫ a₂ = (α_ _ _ _).inv ≫ I₂₂.hom ▷ P₁ ≫ (λ_ _).hom)
    (h₃₃ : n₃ ◁ b₃ ≫ c₃ = (α_ _ _ _).inv ≫ I₃₃.hom ▷ P₁ ≫ (λ_ _).hom)
    (hσ : n₃ ◁ b₂ ≫ a₃ = (α_ _ _ _).inv ≫ σ.hom ▷ P₂ ≫ (α_ _ _ _).hom ≫ n₂ ◁ c₃ ≫ c₂) :
    𝟙 (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ O₀) ⊗≫
        (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ n₁ ≫ n₂ ≫ n₃) ◁ b₄ ⊗≫ (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ n₁ ≫ n₂) ◁ b₃ ⊗≫
        (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ n₁) ◁ b₂ ⊗≫ (n₁ ≫ n₂ ≫ n₃ ≫ n₄) ◁ b₁ ⊗≫
        (n₁ ≫ n₂ ≫ n₃) ◁ a₄ ⊗≫ (n₁ ≫ n₂) ◁ a₃ ⊗≫ n₁ ◁ a₂ ⊗≫ a₁ =
      𝟙 (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ O₀) ⊗≫
        (n₁ ≫ n₂ ≫ n₃) ◁ I₄₁.hom ▷ (n₂ ≫ n₃ ≫ n₄ ≫ O₀) ⊗≫
        (n₁ ≫ n₂) ◁ σ.hom ▷ (n₃ ≫ n₄ ≫ O₀) ⊗≫ n₁ ◁ I₂₂.hom ▷ (n₃ ≫ n₃ ≫ n₄ ≫ O₀) ⊗≫
        n₁ ◁ I₃₃.hom ▷ (n₄ ≫ O₀) ⊗≫ I₁₄.hom ▷ O₀ ⊗≫ 𝟙 O₀ := by
  let S := 𝟙 (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ O₀) ⊗≫
    (n₁ ≫ n₂ ≫ n₃) ◁ I₄₁.hom ▷ (n₂ ≫ n₃ ≫ n₄ ≫ O₀) ⊗≫ 𝟙 ((n₁ ≫ n₂ ≫ n₃ ≫ n₂ ≫ n₃ ≫ n₄) ≫ O₀)
  let T := S ⊗≫ (n₁ ≫ n₂) ◁ σ.hom ▷ (n₃ ≫ n₄ ≫ O₀) ⊗≫
    𝟙 ((n₁ ≫ n₂ ≫ n₂ ≫ n₃ ≫ n₃ ≫ n₄) ≫ O₀)
  calc
    _ = 𝟙 _ ⊗≫ (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ n₁) ◁ (n₂ ◁ (n₃ ◁ b₄ ≫ b₃) ≫ b₂) ⊗≫
          (n₁ ≫ n₂ ≫ n₃) ◁ (n₄ ◁ b₁ ≫ a₄) ⊗≫ (n₁ ≫ n₂) ◁ a₃ ⊗≫ n₁ ◁ a₂ ⊗≫ a₁ := by bicategory
    _ = 𝟙 _ ⊗≫ (n₁ ≫ n₂ ≫ n₃) ◁ ((n₄ ≫ n₁) ◁ (n₂ ◁ (n₃ ◁ b₄ ≫ b₃) ≫ b₂) ≫ I₄₁.hom ▷ P₃) ⊗≫
          (n₁ ≫ n₂) ◁ a₃ ⊗≫ n₁ ◁ a₂ ⊗≫ a₁ := by rw [h₄₁]; bicategory
    _ = S ⊗≫ (n₁ ≫ n₂ ≫ n₃) ◁ n₂ ◁ (n₃ ◁ b₄ ≫ b₃) ⊗≫ (n₁ ≫ n₂) ◁ (n₃ ◁ b₂ ≫ a₃) ⊗≫
          n₁ ◁ a₂ ⊗≫ a₁ := by rw [whisker_exchange]; dsimp [S]; bicategory
    _ = S ⊗≫ (n₁ ≫ n₂) ◁ ((n₃ ≫ n₂) ◁ (n₃ ◁ b₄ ≫ b₃) ≫ σ.hom ▷ P₂) ⊗≫
          (n₁ ≫ n₂ ≫ n₂) ◁ c₃ ⊗≫ (n₁ ≫ n₂) ◁ c₂ ⊗≫ n₁ ◁ a₂ ⊗≫ a₁ := by
      rw [hσ]; bicategory
    _ = T ⊗≫ (n₁ ≫ n₂ ≫ n₂) ◁ n₃ ◁ n₃ ◁ b₄ ⊗≫ (n₁ ≫ n₂ ≫ n₂) ◁ (n₃ ◁ b₃ ≫ c₃) ⊗≫
          n₁ ◁ (n₂ ◁ c₂ ≫ a₂) ⊗≫ a₁ := by rw [whisker_exchange]; dsimp [T]; bicategory
    _ = T ⊗≫ (n₁ ≫ n₂ ≫ n₂) ◁ ((n₃ ≫ n₃) ◁ b₄ ≫ I₃₃.hom ▷ P₁) ⊗≫
          n₁ ◁ (n₂ ◁ c₂ ≫ a₂) ⊗≫ a₁ := by rw [h₃₃]; bicategory
    _ = T ⊗≫ (n₁ ≫ n₂ ≫ n₂) ◁ I₃₃.hom ▷ (n₄ ≫ O₀) ⊗≫
          n₁ ◁ ((n₂ ≫ n₂) ◁ b₄ ≫ I₂₂.hom ▷ P₁) ⊗≫ a₁ := by
      rw [whisker_exchange, h₂₂]; bicategory
    _ = T ⊗≫ n₁ ◁ ((n₂ ≫ n₂) ◁ (I₃₃.hom ▷ (n₄ ≫ O₀)) ≫
            I₂₂.hom ▷ (𝟙 A ≫ n₄ ≫ O₀)) ⊗≫ (n₁ ◁ b₄ ≫ a₁) := by
      rw [whisker_exchange (θ := b₄)]; bicategory
    _ = _ := by rw [whisker_exchange, h₁₄]; dsimp [T, S]; bicategory

/-- Two quadruples of cells cancel by one slide and four cancellations. -/
theorem cancel_quadruples {B : Type u} [Bicategory.{w, v} B] {A X : B} {n₁ n₂ n₃ n₄ : A ⟶ A}
    {O₀ O₁ P₁ P₂ P₃ Q₂ : A ⟶ X}
    (b₄ : n₄ ≫ O₀ ≅ P₁) (b₃ : n₃ ≫ P₁ ≅ P₂) (b₂ : n₂ ≫ P₂ ≅ P₃) (b₁ : n₁ ≫ P₃ ≅ O₁)
    (a₄ : n₄ ≫ O₁ ≅ P₃) (a₃ : n₃ ≫ P₃ ≅ Q₂) (a₂ : n₂ ≫ Q₂ ≅ P₁) (a₁ : n₁ ≫ P₁ ≅ O₀)
    (c₃ : n₃ ≫ P₂ ≅ P₁) (c₂ : n₂ ≫ P₁ ≅ Q₂)
    (I₄₁ : n₄ ≫ n₁ ≅ 𝟙 A) (I₁₄ : n₁ ≫ n₄ ≅ 𝟙 A) (I₂₂ : n₂ ≫ n₂ ≅ 𝟙 A) (I₃₃ : n₃ ≫ n₃ ≅ 𝟙 A)
    (σ : n₃ ≫ n₂ ≅ n₂ ≫ n₃)
    (h₄₁ : n₄ ◁ b₁.hom ≫ a₄.hom = (α_ _ _ _).inv ≫ I₄₁.hom ▷ P₃ ≫ (λ_ _).hom)
    (h₁₄ : n₁ ◁ b₄.hom ≫ a₁.hom = (α_ _ _ _).inv ≫ I₁₄.hom ▷ O₀ ≫ (λ_ _).hom)
    (h₂₂ : n₂ ◁ c₂.hom ≫ a₂.hom = (α_ _ _ _).inv ≫ I₂₂.hom ▷ P₁ ≫ (λ_ _).hom)
    (h₃₃ : n₃ ◁ b₃.hom ≫ c₃.hom = (α_ _ _ _).inv ≫ I₃₃.hom ▷ P₁ ≫ (λ_ _).hom)
    (hσ : n₃ ◁ b₂.hom ≫ a₃.hom =
      (α_ _ _ _).inv ≫ σ.hom ▷ P₂ ≫ (α_ _ _ _).hom ≫ n₂ ◁ c₃.hom ≫ c₂.hom) :
    whiskerLeftIso (n₁ ≫ n₂ ≫ n₃ ≫ n₄) (α_ _ _ _ ≪≫ whiskerLeftIso n₁ (α_ _ _ _ ≪≫
          whiskerLeftIso n₂ (α_ _ _ _ ≪≫ whiskerLeftIso n₃ b₄ ≪≫ b₃) ≪≫ b₂) ≪≫ b₁) ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso n₁ (α_ _ _ _ ≪≫
          whiskerLeftIso n₂ (α_ _ _ _ ≪≫ whiskerLeftIso n₃ a₄ ≪≫ a₃) ≪≫ a₂) ≪≫ a₁) =
      (α_ _ _ _).symm ≪≫ whiskerRightIso
        (α_ n₁ (n₂ ≫ n₃ ≫ n₄) (n₁ ≫ n₂ ≫ n₃ ≫ n₄) ≪≫
          whiskerLeftIso n₁ (α_ _ _ _ ≪≫ whiskerLeftIso n₂ (α_ _ _ _)) ≪≫
          whiskerLeftIso n₁ (whiskerLeftIso n₂ (whiskerLeftIso n₃
            ((α_ _ _ _).symm ≪≫ whiskerRightIso I₄₁ _ ≪≫ λ_ _))) ≪≫
          whiskerLeftIso n₁ (whiskerLeftIso n₂
            ((α_ _ _ _).symm ≪≫ whiskerRightIso σ _ ≪≫ α_ _ _ _)) ≪≫
          whiskerLeftIso n₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso I₂₂ _ ≪≫ λ_ _) ≪≫
          whiskerLeftIso n₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso I₃₃ _ ≪≫ λ_ _) ≪≫ I₁₄) O₀ ≪≫
        λ_ O₀ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ ((congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 _) (cancel_eight _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ h₄₁ h₁₄ h₂₂ h₃₃ hσ)).trans ?_) <;> bicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q : ℕ} {L : List PUnit.{o + 1}}

/-- Two cancelling cells in front of forests cancel past a further letter. -/
theorem liftCell_cancel (x : Fin q) {cs ds : NestColouring q L}
    {f g : nest (letterObj a) L ⟶ nest (letterObj a) L} (J : f ≫ g ≅ 𝟙 _)
    (s : g ≫ openForest m i q cs ≅ openForest m i q ds)
    (t : f ≫ openForest m i q ds ≅ openForest m i q cs)
    (h : f ◁ s.hom ≫ t.hom = (α_ _ _ _).inv ≫ J.hom ▷ openForest m i q cs ≫ (λ_ _).hom) :
    tensorHom (𝟙 a) f ◁ (liftCell x s).hom ≫ (liftCell x t).hom =
      (α_ _ _ _).inv ≫ (cancelTensorLeft a J).hom ▷
        openForest m i q (L := PUnit.unit :: L) (x, cs) ≫ (λ_ _).hom := by
  have h₁ := HomFunctor.compTensorLeft_natural_right a f s.hom
  have h₂ := compTensorLeft_assoc a f g (openForest m i q cs)
  have h₃ := HomFunctor.compTensorLeft_natural_left a J.hom (openForest m i q cs)
  have h₄ := compTensorLeft_id_comp a (openForest m i q cs)
  simp only [liftCell, cancelTensorLeft]
  generalize compTensorLeft a g (openForest m i q cs) = A,
    compTensorLeft a f (openForest m i q ds) = A₁,
    compTensorLeft a f (g ≫ openForest m i q cs) = A₂, compTensorLeft a f g = A₃,
    compTensorLeft a (f ≫ g) (openForest m i q cs) = A₄,
    compTensorLeft a (𝟙 (nest (letterObj a) L)) (openForest m i q cs) = A₅ at h₁ h₂ h₃ h₄ ⊢
  generalize tensorId a (nest (letterObj a) L) = E at h₄ ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  change _ ◁ (_ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) s.hom) ▷ _) ≫
      _ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) t.hom) ▷ _ =
    _ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) J.hom ≫ _) ▷ _ ≫ _
  have key : (α_ _ _ _).hom ≫ tensorHom (𝟙 a) f ◁ (A.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) s.hom) ≫
        A₁.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) t.hom =
      (A₃.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) J.hom ≫ E.hom) ▷ tensorHom (𝟙 a) (openForest m i q cs) ≫
        (λ_ _).hom := by
    have e₁ : A₄.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (J.hom ▷ openForest m i q cs) =
        tensorHom₂ (𝟙 (𝟙 a)) J.hom ▷ _ ≫ A₅.hom := h₃.symm
    rw [Bicategory.whiskerLeft_comp, Category.assoc, reassoc_of% h₁, ← tensorId_comp₂, h,
      ← reassoc_of% h₂, ← tensorId_comp₂, Iso.hom_inv_id_assoc, tensorId_comp₂,
      reassoc_of% e₁]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← h₄]
    simp
  calc
    _ = 𝟙 _ ⊗≫ ((α_ _ _ _).hom ≫
          tensorHom (𝟙 a) f ◁ (A.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) s.hom) ≫
            A₁.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) t.hom) ▷ act m q x ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [key]; bicategory

/-- An exchange commutes with a cell behind its two letters. -/
theorem exchangeCell_natural {x c : Fin q} (p : Carries (shift (act m q x)) (act m q x) (act m q c))
    {L' : List PUnit.{o + 1}} {g : nest (letterObj a) L ⟶ nest (letterObj a) L'}
    {cs : NestColouring q L'} {ds : NestColouring q L}
    (η : g ≫ openForest m i q cs ≅ openForest m i q ds) :
    whiskerRightIso (swapHeadNat (𝟙 a) (𝟙 a) g)
        (openForest m i q (L := PUnit.unit :: PUnit.unit :: L') (c, x, cs)) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (liftCell c (cs := (x, cs)) (cs' := (x, ds)) (L := PUnit.unit :: L)
        (L' := PUnit.unit :: L') (liftCell x η)) ≪≫ exchangeCell p ds =
    α_ _ _ _ ≪≫ whiskerLeftIso _ (exchangeCell p cs) ≪≫
      liftCell x (cs := (c, cs)) (cs' := (c, ds)) (L := PUnit.unit :: L)
        (L' := PUnit.unit :: L') (liftCell c η) := by
  let O := openForest m i q cs
  let O' := openForest m i q ds
  have hN := isNatural_swapHeadNat_comp (a := a) η
  have hA := compTensorLeft_assoc a (tensorHom (𝟙 a) g) (tensorHom (𝟙 a) O) (act m q x)
  have hB := HomFunctor.compTensorLeft_natural_left a
    ((compTensorLeft a g O).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) η.hom) (act m q x)
  have hA₂ := compTensorLeft_assoc a (tensorHom (𝟙 a) g) (tensorHom (𝟙 a) O) (act m q c)
  have hB₂ := HomFunctor.compTensorLeft_natural_left a
    ((compTensorLeft a g O).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) η.hom) (act m q c)
  simp only [exchangeCell, liftCell, Forest.shift, O] at hA hB hA₂ hB₂ ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) g) (tensorHom (𝟙 a) (openForest m i q cs)) = G,
    compTensorLeft a (tensorHom (𝟙 a) g ≫ tensorHom (𝟙 a) (openForest m i q cs))
      (act m q x) = G₁,
    compTensorLeft a (tensorHom (𝟙 a) g ≫ tensorHom (𝟙 a) (openForest m i q cs))
      (act m q c) = H₁,
    compTensorLeft a (tensorHom (𝟙 a) g) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x) = G₂,
    compTensorLeft a (tensorHom (𝟙 a) g) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q c) = H₂,
    compTensorLeft a (tensorHom (𝟙 a) (openForest m i q cs)) (act m q x) = G₃,
    compTensorLeft a (tensorHom (𝟙 a) (openForest m i q cs)) (act m q c) = H₃,
    compTensorLeft a (tensorHom (𝟙 a) (openForest m i q ds)) (act m q x) = G₄,
    compTensorLeft a (tensorHom (𝟙 a) (openForest m i q ds)) (act m q c) = H₄
    at hA hB hA₂ hB₂ hN ⊢
  generalize compTensorLeft a g (openForest m i q cs) = C at hB hB₂ hN ⊢
  generalize swapHeadNat (𝟙 a) (𝟙 a) g = Ng,
    swapHeadNat (𝟙 a) (𝟙 a) (openForest m i q cs) = NO,
    swapHeadNat (𝟙 a) (𝟙 a) (openForest m i q ds) = NO' at hN ⊢
  simp only [BicatSquare.IsNatural, BicatSquare.comp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hN
  let ζ := C.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) η.hom
  have hL : ∀ {u : tensorObj a (slots a q) ⟶ slots a q}
      (A : tensorHom (𝟙 a) (tensorHom (𝟙 a) g ≫ tensorHom (𝟙 a) (openForest m i q cs)) ≫
          tensorHom (𝟙 a) u ≅ _)
      (B : tensorHom (𝟙 a) (tensorHom (𝟙 a) g) ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ u) ≅ _)
      (Q : tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs)) ≫ tensorHom (𝟙 a) u ≅
          tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ u))
      (R : tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q ds)) ≫ tensorHom (𝟙 a) u ≅
          tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q ds) ≫ u)),
      G.hom ▷ tensorHom (𝟙 a) u ≫ A.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ u).hom =
          (α_ _ _ _).hom ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) g) ◁ Q.hom ≫ B.hom →
      tensorHom₂ (𝟙 (𝟙 a)) ζ ▷ tensorHom (𝟙 a) u ≫ R.hom =
          A.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (ζ ▷ u) →
      B.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ u).inv ≫ ζ ▷ u) =
        tensorHom (𝟙 a) (tensorHom (𝟙 a) g) ◁ Q.inv ≫ (α_ _ _ _).inv ≫
          (G.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) ζ) ▷ tensorHom (𝟙 a) u ≫ R.hom := by
    intro u A B Q R h₁ h₂
    have h₁' : B.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ u).inv =
        tensorHom (𝟙 a) (tensorHom (𝟙 a) g) ◁ Q.inv ≫ (α_ _ _ _).inv ≫
          G.hom ▷ tensorHom (𝟙 a) u ≫ A.hom := by
      refine (Iso.cancel_iso_hom_right _ _ (tensorIso (Iso.refl (𝟙 a)) (α_ _ _ u))).1 ?_
      change (B.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv) ≫
          tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom =
        (_ ◁ Q.inv ≫ _ ≫ _ ≫ A.hom) ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom
      simp only [Category.assoc]
      rw [h₁, ← tensorId_comp₂, Iso.inv_hom_id, HomFunctor.tensorHom₂_id, Category.comp_id,
        Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
    rw [tensorId_comp₂, reassoc_of% h₁', ← h₂]
    simp
  have kx := hL G₁ G₂ G₃ G₄ hA hB
  have kc := hL H₁ H₂ H₃ H₄ hA₂ hB₂
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  change _ ≫ _ ≫ _ ◁ (_ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ _).inv ≫ ζ ▷ _)) ▷ _) ≫ _ =
    _ ≫ _ ≫ _ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ _).inv ≫ ζ ▷ _)) ▷ _
  rw [kx, kc]
  change (G.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) ζ) ▷ _ ≫ _ = _ at hN
  generalize G.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) ζ = Z at hN ⊢
  let g₂ := tensorHom (𝟙 a) (tensorHom (𝟙 a) g)
  let O₂ := tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs))
  let sW := swapHead a a (nest (letterObj a) L)
  let sW' := swapHead a a (nest (letterObj a) L')
  let sX := swapHead a a (slots a q)
  let x₁ := tensorHom (𝟙 a) (act m q x)
  let c₁ := tensorHom (𝟙 a) (act m q c)
  have hN' : sW ◁ Z ≫ NO'.inv = 𝟙 _ ⊗≫ Ng.inv ▷ O₂ ⊗≫ g₂ ◁ NO.inv ⊗≫ Z ▷ sX := by
    rw [Iso.comp_inv_eq]
    symm
    calc
      _ = 𝟙 _ ⊗≫ Ng.inv ▷ O₂ ⊗≫ g₂ ◁ NO.inv ⊗≫ (Z ▷ sX ≫ NO'.hom) := by
        dsimp [g₂, O₂, sW, sX]; bicategory
      _ = 𝟙 _ ⊗≫ Ng.inv ▷ O₂ ⊗≫ g₂ ◁ (NO.inv ≫ NO.hom) ⊗≫ Ng.hom ▷ O₂ ⊗≫ sW ◁ Z := by
        rw [hN]; dsimp [g₂, O₂, sW, sX]; bicategory
      _ = 𝟙 _ ⊗≫ (Ng.inv ≫ Ng.hom) ▷ O₂ ⊗≫ sW ◁ Z := by
        rw [Iso.inv_hom_id]; dsimp [g₂, O₂, sW, sX]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; dsimp [g₂, O₂, sW, sX]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ (Ng.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x) ≫
          (sW ≫ g₂) ◁ G₃.inv) ▷ act m q c ⊗≫ sW ◁ Z ▷ x₁ ▷ act m q c ⊗≫
          sW ◁ (G₄.hom ≫ G₄.inv) ▷ act m q c ⊗≫ NO'.inv ▷ x₁ ▷ act m q c ⊗≫
          tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q ds)) ◁ p.inv ⊗≫
          H₄.hom ▷ act m q x ⊗≫ 𝟙 _ := by
      dsimp [g₂, O₂, sW, sX, x₁]; bicategory
    _ = 𝟙 _ ⊗≫ g₂ ◁ sW' ◁ G₃.inv ▷ act m q c ⊗≫ Ng.hom ▷ (O₂ ≫ x₁ ≫ act m q c) ⊗≫
          (sW ◁ Z ≫ NO'.inv) ▷ x₁ ▷ act m q c ⊗≫
          tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q ds)) ◁ p.inv ⊗≫
          H₄.hom ▷ act m q x ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.hom_inv_id]; dsimp [g₂, O₂, sW, sW', sX, x₁]; bicategory
    _ = 𝟙 _ ⊗≫ g₂ ◁ sW' ◁ G₃.inv ▷ act m q c ⊗≫ (Ng.hom ≫ Ng.inv) ▷ (O₂ ≫ x₁ ≫ act m q c) ⊗≫
          g₂ ◁ NO.inv ▷ (x₁ ≫ act m q c) ⊗≫ (Z ▷ ((sX ≫ x₁) ≫ act m q c) ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q ds)) ◁ p.inv) ⊗≫
          H₄.hom ▷ act m q x ⊗≫ 𝟙 _ := by
      rw [hN']; dsimp [g₂, O₂, sW, sW', sX, x₁]; bicategory
    _ = 𝟙 _ ⊗≫ g₂ ◁ sW' ◁ G₃.inv ▷ act m q c ⊗≫
          g₂ ◁ NO.inv ▷ (x₁ ≫ act m q c) ⊗≫ g₂ ◁ O₂ ◁ p.inv ⊗≫
          g₂ ◁ (H₃.hom ≫ H₃.inv) ▷ act m q x ⊗≫ Z ▷ c₁ ▷ act m q x ⊗≫
          H₄.hom ▷ act m q x ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.hom_inv_id, Iso.hom_inv_id]
      dsimp [g₂, O₂, sW, sW', sX, x₁, c₁]; bicategory
    _ = _ := by dsimp [g₂, O₂, sW, sW', sX, x₁, c₁]; bicategory

variable {x y : Fin q}

/-- The four exchanges by which two letters of one colour pass two of another. -/
abbrev blockExchangeCell (p : Carries (shift (act m q x)) (act m q x) (act m q y))
    (cs : NestColouring q L) :
    blockSwapHom a a (nest (letterObj a) L) ≫
        openForest m i q (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
          (y, y, x, x, cs) ≅
      openForest m i q (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
          (x, x, y, y, cs) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ (liftCell y (cs := (y, x, x, cs)) (cs' := (x, y, x, cs))
        (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
        (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
        (exchangeCell (i := i) p (L := PUnit.unit :: L) (x, cs))) ≪≫
      liftCell y (cs := (x, y, x, cs)) (cs' := (x, x, y, cs))
        (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
        (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
        (liftCell x (cs := (y, x, cs)) (cs' := (x, y, cs))
          (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: PUnit.unit :: L)
          (exchangeCell (i := i) p cs))) ≪≫
    exchangeCell (i := i) p (L := PUnit.unit :: PUnit.unit :: L) (x, y, cs)) ≪≫
  liftCell x (cs := (y, x, y, cs)) (cs' := (x, y, y, cs))
    (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
    (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
    (exchangeCell (i := i) p (L := PUnit.unit :: L) (y, cs))

/-- **Two exchanges of pairs of letters of two colours cancel.** -/
theorem blockExchangeCell_flip (p : Carries (shift (act m q x)) (act m q x) (act m q y))
    (cs : NestColouring q L) :
    whiskerLeftIso _ (blockExchangeCell (i := i) p.flip cs) ≪≫ blockExchangeCell p cs =
      (α_ _ _ _).symm ≪≫ whiskerRightIso ((blockSwapInvolution PUnit.unit PUnit.unit L).eval
          (letterObj a)) _ ≪≫ λ_ _ := by
  let z := nest (letterObj a) L
  have f₀ := exchangeCell_flip (i := i) p cs
  have f₁ := exchangeCell_flip (i := i) p (L := PUnit.unit :: L) (x, cs)
  have f₄ := exchangeCell_flip (i := i) p (L := PUnit.unit :: L) (y, cs)
  have h₂₂ := exchangeCell_flip (i := i) p (L := PUnit.unit :: PUnit.unit :: L) (x, y, cs)
  have h₄₁ := liftCell_cancel y (cs := (x, y, x, cs)) (ds := (y, x, x, cs))
    (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
    (swapHeadInvolution a a (tensorObj a z))
    (exchangeCell (i := i) p.flip (L := PUnit.unit :: L) (x, cs))
    (exchangeCell (i := i) p (L := PUnit.unit :: L) (x, cs))
  have h₁₄ := liftCell_cancel x (cs := (x, y, y, cs)) (ds := (y, x, y, cs))
    (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
    (swapHeadInvolution a a (tensorObj a z))
    (exchangeCell (i := i) p.flip (L := PUnit.unit :: L) (y, cs))
    (exchangeCell (i := i) p (L := PUnit.unit :: L) (y, cs)) f₄
  have h₃ := liftCell_cancel y (cs := (x, y, cs)) (ds := (y, x, cs))
    (L := PUnit.unit :: PUnit.unit :: L) (swapHeadInvolution a a z)
    (exchangeCell (i := i) p.flip cs) (exchangeCell (i := i) p cs) f₀
  have h₃₃ := liftCell_cancel x (cs := (y, x, y, cs)) (ds := (y, y, x, cs))
    (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
    (cancelTensorLeft a (swapHeadInvolution a a z))
    (liftCell y (cs := (x, y, cs)) (cs' := (y, x, cs)) (L := PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: L) (exchangeCell (i := i) p.flip cs))
    (liftCell y (cs := (y, x, cs)) (cs' := (x, y, cs)) (L := PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: L) (exchangeCell (i := i) p cs)) h₃
  have hσ := congrArg Iso.hom (exchangeCell_natural p.flip
    (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: PUnit.unit :: L)
    (g := swapHead a a z) (cs := (y, x, cs)) (ds := (x, y, cs)) (exchangeCell (i := i) p cs))
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hσ
  have hσ' := congrArg (fun η => (α_ _ _ _).inv ≫ η) hσ.symm
  simp only [Iso.inv_hom_id_assoc] at hσ'
  simp only [blockExchangeCell, blockSwapInvolution, SwapMove.eval, Iso.symm_symm_eq]
  exact cancel_quadruples _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h₄₁ f₁) h₁₄ h₂₂ h₃₃ hσ'

end BordismPresentation.Push.Forest
