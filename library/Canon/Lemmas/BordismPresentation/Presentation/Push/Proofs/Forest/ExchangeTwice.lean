/-
Two opposite exchanges of neighbours in front of an open forest.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Basic
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeInvolution
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Compatible

/-!
# Exchanging twice in front of a forest

Two opposite exchanges in front of an open forest cancel up to a loop of the forest, which is the
loop by which the two passages of the colours differ from the cancellation of the exchanges of
slots.  A passage and its flip have no loop, so two exchanges of different colours cancel.

## Main definitions

* `Push.Forest.pairWordLoop`: a loop of the actions of two colours as one of an open forest.

## Main results

* `Push.Forest.exchangeCell_twice`, `Push.Forest.exchangeCell_flip`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

/-- Two squares of exchanges cancelled behind, then a cell of what follows them, are the
cancellation in front followed by the cell. -/
theorem whiskered_twice {B : Type u} [Bicategory.{w, v} B] {A X Z Z' : B} {s : A ⟶ A} {σ : X ⟶ X}
    {G : A ⟶ X} {P : X ⟶ Z} {Q : X ⟶ Z} {R R' : Z ⟶ Z'} {K : A ⟶ Z} {K' : A ⟶ Z}
    (S : G ≫ σ ≅ s ≫ G) (C : G ≫ Q ≅ K') (C' : G ≫ P ≅ K) (I : s ≫ s ≅ 𝟙 A) (J : σ ≫ σ ≅ 𝟙 X)
    (u : (σ ≫ P) ≫ R ⟶ Q ≫ R') (u' : (σ ≫ Q) ≫ R' ⟶ P ≫ R) (y : P ≫ R ⟶ P ≫ R)
    (hn : ((α_ G σ σ).inv ≫ S.hom ▷ σ ≫ (α_ s G σ).hom ≫ s ◁ S.hom ≫ (α_ s s G).inv) ≫
      I.hom ▷ G ≫ (λ_ G).hom = G ◁ J.hom ≫ (ρ_ G).hom)
    (h : σ ◁ ((α_ σ P R).inv ≫ u) ≫ (α_ σ Q R').inv ≫ u' =
      (α_ σ σ (P ≫ R)).inv ≫ J.hom ▷ (P ≫ R) ≫ (λ_ (P ≫ R)).hom ≫ y) :
    s ◁ ((α_ s K R).inv ≫ (s ◁ C'.inv ≫ (α_ s G P).inv ≫ S.inv ▷ P ≫ (α_ G σ P).hom) ▷ R ≫
          (α_ G (σ ≫ P) R).hom ≫ G ◁ u ≫ (α_ G Q R').inv ≫ C.hom ▷ R') ≫
        (α_ s K' R').inv ≫ (s ◁ C.inv ≫ (α_ s G Q).inv ≫ S.inv ▷ Q ≫ (α_ G σ Q).hom) ▷ R' ≫
          (α_ G (σ ≫ Q) R').hom ≫ G ◁ u' ≫ (α_ G P R).inv ≫ C'.hom ▷ R =
      (α_ s s (K ≫ R)).inv ≫ I.hom ▷ (K ≫ R) ≫ (λ_ (K ≫ R)).hom ≫
        C'.inv ▷ R ≫ (α_ G P R).hom ≫ G ◁ y ≫ (α_ G P R).inv ≫ C'.hom ▷ R := by
  have hn' : (𝟙 (s ≫ s ≫ G) ⊗≫ s ◁ S.inv ⊗≫ S.inv ▷ σ ⊗≫ G ◁ J.hom ≫ (ρ_ G).hom) =
      𝟙 (s ≫ s ≫ G) ⊗≫ I.hom ▷ G ≫ (λ_ G).hom := by
    rw [← hn]
    calc
      _ = 𝟙 (s ≫ s ≫ G) ⊗≫ s ◁ S.inv ⊗≫ (S.inv ≫ S.hom) ▷ σ ⊗≫ s ◁ S.hom ⊗≫
            I.hom ▷ G ≫ (λ_ G).hom := by bicategory
      _ = 𝟙 (s ≫ s ≫ G) ⊗≫ s ◁ S.inv ⊗≫ s ◁ S.hom ⊗≫ I.hom ▷ G ≫ (λ_ G).hom := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 (s ≫ s ≫ G) ⊗≫ s ◁ (S.inv ≫ S.hom) ⊗≫ I.hom ▷ G ≫ (λ_ G).hom := by bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ (s ≫ s) ◁ C'.inv ▷ R ⊗≫ s ◁ S.inv ▷ (P ≫ R) ⊗≫
          (s ≫ G) ◁ ((α_ _ _ _).inv ≫ u) ⊗≫ s ◁ (C.hom ≫ C.inv) ▷ R' ⊗≫
          S.inv ▷ (Q ≫ R') ⊗≫ G ◁ ((α_ _ _ _).inv ≫ u') ⊗≫ C'.hom ▷ R := by bicategory
    _ = 𝟙 _ ⊗≫ (s ≫ s) ◁ C'.inv ▷ R ⊗≫ s ◁ S.inv ▷ (P ≫ R) ⊗≫
          ((s ≫ G) ◁ ((α_ _ _ _).inv ≫ u) ≫ S.inv ▷ (Q ≫ R')) ⊗≫
          G ◁ ((α_ _ _ _).inv ≫ u') ⊗≫ C'.hom ▷ R := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (s ≫ s) ◁ C'.inv ▷ R ⊗≫ s ◁ S.inv ▷ (P ≫ R) ⊗≫ S.inv ▷ (σ ≫ P ≫ R) ⊗≫
          G ◁ (σ ◁ ((α_ _ _ _).inv ≫ u) ≫ (α_ _ _ _).inv ≫ u') ⊗≫ C'.hom ▷ R := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (s ≫ s) ◁ C'.inv ▷ R ⊗≫
          (𝟙 (s ≫ s ≫ G) ⊗≫ s ◁ S.inv ⊗≫ S.inv ▷ σ ⊗≫ G ◁ J.hom ≫ (ρ_ G).hom) ▷ (P ≫ R) ⊗≫
          G ◁ y ⊗≫ C'.hom ▷ R := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ ((s ≫ s) ◁ (C'.inv ▷ R ≫ (α_ G P R).hom) ≫ I.hom ▷ (G ≫ P ≫ R)) ⊗≫
          G ◁ y ⊗≫ C'.hom ▷ R := by
      rw [hn']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q : ℕ} {c d : Fin q}
  {L : List PUnit.{o + 1}}

/-- A loop of the actions of two colours as a loop of an open forest. -/
def pairWordLoop (y : tensorHom (𝟙 a) (act m q d) ≫ act m q c ⟶
      tensorHom (𝟙 a) (act m q d) ≫ act m q c) (cs : NestColouring q L) :
    openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs) ⟶
      openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs) :=
  (compTensorLeft a _ _).inv ▷ _ ≫ (α_ _ _ _).hom ≫
    tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs)) ◁ y ≫ (α_ _ _ _).inv ≫
      (compTensorLeft a _ _).hom ▷ _

/-- An identity gives the identity loop. -/
theorem pairWordLoop_id (cs : NestColouring q L) :
    pairWordLoop (i := i) (𝟙 (tensorHom (𝟙 a) (act m q d) ≫ act m q c)) cs = 𝟙 _ := by
  simp only [pairWordLoop, Bicategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc, inv_hom_whiskerRight]

/-- **Two opposite exchanges** are the cancellation of exchanges followed by a loop. -/
theorem exchangeCell_twice (p : Carries (shift (act m q c)) (act m q c) (act m q d))
    (p' : Carries (shift (act m q d)) (act m q d) (act m q c))
    (y : tensorHom (𝟙 a) (act m q d) ≫ act m q c ⟶ tensorHom (𝟙 a) (act m q d) ≫ act m q c)
    (h : swapHead a a (slots a q) ◁ ((α_ _ _ _).inv ≫ p'.inv) ≫ (α_ _ _ _).inv ≫ p.inv =
      (α_ _ _ _).inv ≫ (swapHeadInvolution a a (slots a q)).hom ▷ _ ≫ (λ_ _).hom ≫ y)
    (cs : NestColouring q L) :
    swapHead a a (nest (letterObj a) L) ◁ (exchangeCell (i := i) p' cs).hom ≫
        (exchangeCell p cs).hom =
      (α_ _ _ _).inv ≫ (swapHeadInvolution a a (nest (letterObj a) L)).hom ▷ _ ≫ (λ_ _).hom ≫
        pairWordLoop y cs := by
  have hn := congrArg Iso.hom (swapHeadInvolution_natural (𝟙 a) (𝟙 a)
    (openForest m i q cs)).trans_id
  simp only [exchangeCell, pairWordLoop, BicatSquare.paste] at hn ⊢
  generalize swapHeadNat (𝟙 a) (𝟙 a) (openForest m i q cs) = S at hn ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) (openForest m i q cs)) (act m q c) = C at hn ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) (openForest m i q cs)) (act m q d) = C' at hn ⊢
  generalize swapHeadInvolution a a (nest (letterObj a) L) = I at hn ⊢
  generalize swapHeadInvolution a a (slots a q) = J at hn h ⊢
  dsimp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso, whiskerLeftIso,
    Iso.symm_hom] at hn ⊢
  exact whiskered_twice S C C' I J p'.inv p.inv y hn h

/-- **An exchange and its flip cancel.** -/
theorem exchangeCell_flip (p : Carries (shift (act m q c)) (act m q c) (act m q d))
    (cs : NestColouring q L) :
    swapHead a a (nest (letterObj a) L) ◁ (exchangeCell (i := i) p.flip cs).hom ≫
        (exchangeCell p cs).hom =
      (α_ _ _ _).inv ≫ (swapHeadInvolution a a (nest (letterObj a) L)).hom ▷ _ ≫ (λ_ _).hom := by
  have z : IsZigzag (swapHeadInvolution a a (slots a q)) (swapHeadInvolution a a (slots a q)) :=
    isZigzag_swapHeadInvolution a a (slots a q)
  simp only [IsZigzag] at z
  rw [exchangeCell_twice p p.flip (𝟙 _) ?_ cs, pairWordLoop_id, Category.comp_id]
  simp only [Carries.flip]
  generalize swapHeadInvolution a a (slots a q) = J at z ⊢
  have z' : swapHead a a (slots a q) ◁ J.hom ≫ (ρ_ _).hom =
      (α_ _ _ _).inv ≫ J.hom ▷ swapHead a a (slots a q) ≫ (λ_ _).hom := by
    rw [z, Iso.inv_hom_id_assoc]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (swapHead a a (slots a q) ≫ swapHead a a (slots a q)) ◁ p.hom ⊗≫
          (swapHead a a (slots a q) ◁ J.hom ≫ (ρ_ _).hom) ▷
            (tensorHom (𝟙 a) (act m q c) ≫ act m q d) ⊗≫ p.inv := by bicategory
    _ = 𝟙 _ ⊗≫ ((swapHead a a (slots a q) ≫ swapHead a a (slots a q)) ◁ p.hom ≫
          J.hom ▷ ((swapHead a a (slots a q) ≫ tensorHom (𝟙 a) (act m q c)) ≫ act m q d)) ⊗≫
          p.inv := by rw [z']; bicategory
    _ = 𝟙 _ ⊗≫ J.hom ▷ (tensorHom (𝟙 a) (act m q d) ≫ act m q c) ⊗≫ (p.hom ≫ p.inv) := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end BordismPresentation.Push.Forest
