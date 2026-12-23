/-
A pair behind two letters, read at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ExchangeBlocks

/-!
# A pair behind two letters

A pair put in behind two letters of another colour is the pair put in at the head, slid past both
letters, and the four exchanges by which the two pairs of letters pass.

## Main definitions

* `Push.Forest.slideTwice`: the slide past two letters.
* `Push.Forest.exchangePairTwice`: the exchanges of two letters with a pair.

## Main results

* `Push.Forest.liftCellMap_twice`: the pair behind two letters, read at the head.
* `Push.Forest.exchangePairTwice_eq`: its exchanges are the exchange of the pairs of letters.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

/-- Four exchanges in the order of a composite, rearranged by one slide. -/
theorem slide_exchanges {B : Type u} [Bicategory.{w, v} B] {A X : B} {n₁ n₂ n₃ n₄ m : A ⟶ A}
    {O₀ P₁ P₂ P₃ Q₂ R : A ⟶ X} (σ : n₃ ≫ n₂ ≅ n₂ ≫ n₃) (C : n₁ ≫ n₃ ≅ m)
    (e₄ : n₄ ≫ O₀ ⟶ P₁) (e₂' : n₂ ≫ P₁ ⟶ P₂) (e₃' : n₃ ≫ P₂ ⟶ P₃) (e₁ : n₁ ≫ P₃ ⟶ R)
    (e₃ : n₃ ≫ P₁ ⟶ Q₂) (e₂ : n₂ ≫ Q₂ ⟶ P₃)
    (h : σ.hom ▷ P₁ ≫ (α_ _ _ _).hom ≫ n₂ ◁ e₃ ≫ e₂ = (α_ _ _ _).hom ≫ n₃ ◁ e₂' ≫ e₃') :
    𝟙 (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ O₀) ⊗≫ n₁ ◁ σ.inv ▷ (n₄ ≫ O₀) ⊗≫ C.hom ▷ (n₂ ≫ n₄ ≫ O₀) ⊗≫
        (m ≫ n₂) ◁ e₄ ⊗≫
        m ◁ e₂' ⊗≫ C.inv ▷ P₂ ⊗≫ n₁ ◁ e₃' ⊗≫ e₁ =
      𝟙 (n₁ ≫ n₂ ≫ n₃ ≫ n₄ ≫ O₀) ⊗≫ (n₁ ≫ n₂ ≫ n₃) ◁ e₄ ⊗≫ (n₁ ≫ n₂) ◁ e₃ ⊗≫ n₁ ◁ e₂ ⊗≫
        e₁ := by
  calc
    _ = 𝟙 _ ⊗≫ n₁ ◁ σ.inv ▷ (n₄ ≫ O₀) ⊗≫
          (C.hom ▷ (n₂ ≫ n₄ ≫ O₀) ≫ m ◁ (n₂ ◁ e₄ ≫ e₂')) ⊗≫
          C.inv ▷ P₂ ⊗≫ n₁ ◁ e₃' ⊗≫ e₁ := by bicategory
    _ = 𝟙 _ ⊗≫ n₁ ◁ (σ.inv ▷ (n₄ ≫ O₀) ≫ (n₃ ≫ n₂) ◁ e₄) ⊗≫ n₁ ◁ n₃ ◁ e₂' ⊗≫
          (C.hom ≫ C.inv) ▷ P₂ ⊗≫ n₁ ◁ e₃' ⊗≫ e₁ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ n₁ ◁ (n₂ ≫ n₃) ◁ e₄ ⊗≫ n₁ ◁ σ.inv ▷ P₁ ⊗≫
          n₁ ◁ ((α_ _ _ _).hom ≫ n₃ ◁ e₂' ≫ e₃') ⊗≫ e₁ := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ n₁ ◁ (n₂ ≫ n₃) ◁ e₄ ⊗≫ n₁ ◁ (σ.inv ≫ σ.hom) ▷ P₁ ⊗≫
          n₁ ◁ n₂ ◁ e₃ ⊗≫ n₁ ◁ e₂ ⊗≫ e₁ := by rw [← h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

/-- A cell slid behind a composite, past a further factor. -/
theorem tensored_slide {W W₁ W₂ X : M} {f : W ⟶ W₁} {g : W₁ ⟶ W₂} {h : W ⟶ W₂} {O₁ : W₁ ⟶ X}
    {O₂ : W₂ ⟶ X} (η : O₁ ≅ g ≫ O₂) (sl : f ≫ g ≅ h) :
    compTensorLeft a f O₁ ≪≫ tensorIso (Iso.refl (𝟙 a))
        (whiskerLeftIso f η ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso sl O₂) ≪≫
        (compTensorLeft a h O₂).symm =
      whiskerLeftIso _ (tensorIso (Iso.refl (𝟙 a)) η ≪≫ (compTensorLeft a g O₂).symm) ≪≫
        (α_ _ _ _).symm ≪≫
          whiskerRightIso (compTensorLeft a f g ≪≫ tensorIso (Iso.refl (𝟙 a)) sl) _ := by
  have h₁ := HomFunctor.compTensorLeft_natural_right a f η.hom
  have h₂ := compTensorLeft_assoc a f g O₂
  have h₃ := HomFunctor.compTensorLeft_natural_left a sl.hom O₂
  ext
  generalize compTensorLeft a f O₁ = A, compTensorLeft a h O₂ = A₁,
    compTensorLeft a g O₂ = A₂, compTensorLeft a f g = A₃,
    compTensorLeft a (f ≫ g) O₂ = A₄, compTensorLeft a f (g ≫ O₂) = A₅ at h₁ h₂ h₃ ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  change _ ≫ tensorHom₂ (𝟙 (𝟙 a)) (f ◁ η.hom ≫ (α_ _ _ _).inv ≫ sl.hom ▷ O₂) ≫ _ =
    _ ◁ (tensorHom₂ (𝟙 (𝟙 a)) η.hom ≫ _) ≫ _ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) sl.hom) ▷ _
  have h₂' : A₅.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv =
      tensorHom (𝟙 a) f ◁ A₂.inv ≫ (α_ _ _ _).inv ≫ A₃.hom ▷ _ ≫ A₄.hom := by
    refine (Iso.cancel_iso_hom_right _ _ (tensorIso (Iso.refl (𝟙 a)) (α_ _ _ _))).1 ?_
    change (A₅.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv) ≫
        tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom =
      (_ ◁ A₂.inv ≫ _ ≫ _ ≫ A₄.hom) ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom
    simp only [Category.assoc]
    rw [h₂, ← tensorId_comp₂, Iso.inv_hom_id, HomFunctor.tensorHom₂_id, Category.comp_id,
      Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  rw [tensorId_comp₂, tensorId_comp₂]
  simp only [Category.assoc]
  rw [← reassoc_of% h₁, reassoc_of% h₂', ← reassoc_of% h₃, Iso.hom_inv_id]
  simp

variable {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q q' : ℕ}

/-- A carried cell after another past a further letter. -/
theorem liftCellMap_transLeft {L L' L'' : List PUnit.{o + 1}} {x : Fin q} {x' : Fin q'}
    {cs : NestColouring q L'} {ds : NestColouring q L''} {cs' : NestColouring q' L}
    {f : nest (letterObj a) L ⟶ nest (letterObj a) L'}
    {h : nest (letterObj a) L ⟶ nest (letterObj a) L''} {G : slots a q' ⟶ slots a q}
    (e : Carries (act m q' x') (act m q x) G)
    (θ : f ≫ openForest m i q cs ≅ h ≫ openForest m i q ds)
    (s : h ≫ openForest m i q ds ≅ openForest m i q' cs' ≫ G) :
    liftCellMap x e (θ ≪≫ s) =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft a _ _ ≪≫
          tensorIso (Iso.refl (𝟙 a)) θ ≪≫ (compTensorLeft a _ _).symm) _ ≪≫ α_ _ _ _ ≪≫
        liftCellMap x e s := by
  have hT : tensorIso (Iso.refl (𝟙 a)) (θ ≪≫ s) =
      tensorIso (Iso.refl (𝟙 a)) θ ≪≫ tensorIso (Iso.refl (𝟙 a)) s := by
    rw [tensorIso_trans_tensorIso, Iso.refl_trans]
  simp only [liftCellMap, hT]
  generalize tensorIso (Iso.refl (𝟙 a)) θ = T₁, tensorIso (Iso.refl (𝟙 a)) s = T₂
  generalize compTensorLeft a f (openForest m i q cs) = A,
    compTensorLeft a h (openForest m i q ds) = A₁
  ext
  simp

variable {L : List PUnit.{o + 1}} (k : unit ⟶ tensorObj a a)

/-- Two factors slide past an inserted pair. -/
abbrev slideTwice (z : M) :
    tensorHom (𝟙 a) (tensorHom (𝟙 a) (coevHead k z)) ≫
        tensorHom (𝟙 a) (swapPair a a a z) ≫ swapPair a a a (tensorObj a z) ≅
      coevHead k (tensorObj a (tensorObj a z)) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _ ≪≫
      tensorIso (Iso.refl (𝟙 a)) (coevHeadSlide k a z)) _ ≪≫
    coevHeadSlide k a (tensorObj a z)

/-- The passage of two letters of one colour by a pair of another. -/
abbrev exchangePairTwice {x y : Fin q} (p : Carries (shift (act m q x)) (act m q x) (act m q y))
    (cs : NestColouring q L) :
    (tensorHom (𝟙 a) (swapPair a a a (nest (letterObj a) L)) ≫
          swapPair a a a (tensorObj a (nest (letterObj a) L))) ≫
        openForest m i q (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
          (y, y, x, x, cs) ≅
      openForest m i q (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
          (x, x, y, y, cs) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ (exchangePair (i := i) p p (L := PUnit.unit :: L) (x, cs)) ≪≫
    liftCell x (cs := (y, y, x, cs)) (cs' := (x, y, y, cs))
      (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (exchangePair (i := i) p p cs)

/-- **A pair behind two letters of another colour** is the pair in front of them, slid past them,
and the four exchanges. -/
theorem liftCellMap_twice {x y : Fin q} (p : Carries (shift (act m q x)) (act m q x) (act m q y))
    (cs : NestColouring q L) :
    liftCellMap (L := PUnit.unit :: L) (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
        (cs := (x, y, y, cs)) (cs' := (x, cs)) x (pairCarriesOf k p p)
        (liftCellMap (L := L) (L' := PUnit.unit :: PUnit.unit :: L) (cs := (y, y, cs)) (cs' := cs)
          x (pairCarriesOf k p p) (pairCell (i := i) k y y cs)) =
      whiskerLeftIso _ (exchangePairTwice p cs).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (slideTwice k (nest (letterObj a) L)) _ ≪≫
        pairCell k y y (L := PUnit.unit :: PUnit.unit :: L) (x, x, cs) := by
  let W := nest (letterObj a) L
  let θ : tensorHom (𝟙 a) (coevHead k W) ≫
        openForest m i q (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (x, y, y, cs) ≅
      coevHead k (tensorObj a W) ≫
        openForest m i q (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (y, y, x, cs) :=
    whiskerLeftIso _ (exchangePair (i := i) p p cs).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (coevHeadSlide k a W) _
  have h₀ : liftCellMap (L := L) (L' := PUnit.unit :: PUnit.unit :: L) (cs := (y, y, cs))
      (cs' := cs) x (pairCarriesOf k p p) (pairCell (i := i) k y y cs) =
        θ ≪≫ pairCell k y y (L := PUnit.unit :: L) (x, cs) := by
    rw [liftCellMap_pairCell]
    simp only [θ, W, Iso.trans_assoc]
  rw [h₀]
  refine (liftCellMap_transLeft (L := PUnit.unit :: L)
    (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
    (L'' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
    (f := tensorHom (𝟙 a) (coevHead k W)) (h := coevHead k (tensorObj a W))
    (cs := (x, y, y, cs)) (ds := (y, y, x, cs))
    (cs' := ((x, cs) : NestColouring q (PUnit.unit :: L)))
    (pairCarriesOf k p p) θ (pairCell k y y (L := PUnit.unit :: L) (x, cs))).trans ?_
  have h₁ := tensored_slide (a := a)
    (η := (exchangePair (i := i) p p cs).symm) (sl := coevHeadSlide k a W)
  simp only [θ, W] at h₁ ⊢
  erw [h₁, liftCellMap_pairCell]
  simp only [exchangePairTwice, slideTwice, liftCell]
  let E₁ := exchangePair (i := i) p p (L := PUnit.unit :: L) (x, cs)
  rw [show tensorIso (Iso.refl (𝟙 a)) (exchangePair (i := i) p p cs).symm =
    (tensorIso (Iso.refl (𝟙 a)) (exchangePair (i := i) p p cs)).symm from rfl]
  generalize tensorIso (Iso.refl (𝟙 a)) (exchangePair (i := i) p p cs) = T₀
  generalize exchangePair (i := i) p p (L := PUnit.unit :: L) (x, cs) = E₂
  generalize compTensorLeft a (swapPair a a a (nest (letterObj a) L))
    (openForest m i q (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (y, y, x, cs)) = C₀ at T₀ ⊢
  generalize tensorIso (Iso.refl (𝟙 a)) (coevHeadSlide k a (nest (letterObj a) L)) = S₀
  generalize compTensorLeft a (tensorHom (𝟙 a) (coevHead k (nest (letterObj a) L)))
    (swapPair a a a (nest (letterObj a) L)) = C₁ at S₀ ⊢
  generalize coevHeadSlide k a (nest (letterObj a) (PUnit.unit :: L)) = sl
  generalize pairCell (i := i) k y y (L := PUnit.unit :: PUnit.unit :: L) (x, x, cs) = P
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  dsimp only [nest, letterObj]
  let cW := tensorHom (𝟙 a) (tensorHom (𝟙 a) (coevHead k (nest (letterObj a) L)))
  calc
    _ = 𝟙 _ ⊗≫ cW ◁ (T₀.inv ≫ C₀.inv) ▷ act m q x ⊗≫
          ((C₁.hom ≫ S₀.hom) ▷
              (tensorHom (𝟙 a) (openForest m i q
                (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (y, y, x, cs)) ≫ act m q x) ≫
            _ ◁ E₂.inv) ⊗≫
          sl.hom ▷ openForest m i q (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
            (y, y, x, x, cs) ⊗≫ P.hom := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A composite of cells in front of forests past a further letter. -/
theorem liftCell_comp {L' L'' : List PUnit.{o + 1}} (x : Fin q) {cs : NestColouring q L''}
    {ds : NestColouring q L'} {es : NestColouring q L}
    {f : nest (letterObj a) L ⟶ nest (letterObj a) L'}
    {g : nest (letterObj a) L' ⟶ nest (letterObj a) L''}
    (s : g ≫ openForest m i q cs ≅ openForest m i q ds)
    (t : f ≫ openForest m i q ds ≅ openForest m i q es) :
    liftCell x (α_ _ _ _ ≪≫ whiskerLeftIso f s ≪≫ t) =
      whiskerRightIso (compTensorLeft a f g).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (liftCell x s) ≪≫ liftCell x t := by
  have h₁ := HomFunctor.compTensorLeft_natural_right a f s.hom
  have h₂ := compTensorLeft_assoc a f g (openForest m i q cs)
  simp only [liftCell]
  generalize compTensorLeft a g (openForest m i q cs) = A,
    compTensorLeft a f (openForest m i q ds) = A₁,
    compTensorLeft a f (g ≫ openForest m i q cs) = A₂, compTensorLeft a f g = A₃,
    compTensorLeft a (f ≫ g) (openForest m i q cs) = A₄ at h₁ h₂ ⊢
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  change _ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ _).hom ≫ f ◁ s.hom ≫ t.hom)) ▷ _ =
    _ ≫ _ ≫ _ ◁ (_ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) s.hom) ▷ _) ≫
      _ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) t.hom) ▷ _
  have key : A₄.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ _).hom ≫ f ◁ s.hom ≫ t.hom) =
      A₃.inv ▷ _ ≫ (α_ _ _ _).hom ≫ tensorHom (𝟙 a) f ◁ (A.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) s.hom) ≫
        A₁.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) t.hom := by
    rw [Bicategory.whiskerLeft_comp, Category.assoc, reassoc_of% h₁, ← reassoc_of% h₂,
      inv_hom_whiskerRight_assoc, tensorId_comp₂, tensorId_comp₂]
  rw [key]
  bicategory

/-- **The passage of two letters by a pair** is the exchange of the pairs of letters. -/
theorem exchangePairTwice_eq {x y : Fin q} (p : Carries (shift (act m q x)) (act m q x) (act m q y))
    (cs : NestColouring q L) :
    whiskerRightIso (passesBlockSwap a a (nest (letterObj a) L)).symm _ ≪≫
        exchangePairTwice (i := i) p cs = blockExchangeCell p cs := by
  let W := nest (letterObj a) L
  have hn := congrArg Iso.hom (exchangeCell_natural (i := i) p
    (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: PUnit.unit :: L)
    (g := swapHead a a W) (cs := (y, x, cs)) (ds := (x, y, cs)) (exchangeCell (i := i) p cs))
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hn
  have hc := liftCell_comp (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
    (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
    (L'' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) x
    (liftCell y (cs := (y, x, cs)) (cs' := (x, y, cs)) (L := PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: L) (exchangeCell (i := i) p cs))
    (exchangeCell (i := i) p (L := PUnit.unit :: L) (y, cs))
  simp only [exchangePairTwice, exchangePair, blockExchangeCell, passesBlockSwap]
  erw [hc]
  generalize compTensorLeft a (swapHead a a (tensorObj a (nest (letterObj a) L)))
    (tensorHom (𝟙 a) (swapHead a a (nest (letterObj a) L))) = C
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, bicategoricalIsoComp,
    Iso.refl_inv, Category.assoc]
  refine Eq.trans ?_ ((congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 _) (slide_exchanges
    (swapHeadNat (𝟙 a) (𝟙 a) (swapHead a a W))
    C
    (liftCell y (cs := (y, x, x, cs)) (cs' := (x, y, x, cs))
      (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
      (exchangeCell (i := i) p (L := PUnit.unit :: L) (x, cs))).hom
    _ _
    (liftCell x (cs := (y, x, y, cs)) (cs' := (x, y, y, cs))
      (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
      (exchangeCell (i := i) p (L := PUnit.unit :: L) (y, cs))).hom _ _ hn)).trans ?_)
  · dsimp only [nest, letterObj, W]
    simp only [BicategoricalCoherence.iso, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Iso.symm_inv, Iso.refl_inv]
    bicategory
  · dsimp only [nest, letterObj, W]
    bicategory

end BordismPresentation.Push.Forest
