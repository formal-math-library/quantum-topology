import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.LetterExchanges
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Coev

/-!
# The interchange of two insertions through slides

Two pairs inserted by different 1-morphisms change places by sliding the upper one behind the
lower one. Doing this twice moves the letters by two such slides, which cancel by a move of words.

## Main results

* `CobordismLow.exists_coevHeadNat_coevHead`: the interchange of two insertions through slides.
-/

namespace CobordismLow

open CategoryTheory Bicategory CategoryTheory.Prod Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The passages of one inserted pair past another, done twice, cancel as their letters do. -/
theorem isCompatible_twoStatesPass_twice {a b : M} (c d : unit ⟶ tensorObj a b) (z : M) :
    IsCompatible (BicatSquare.paste (twoStatesPass c d z) (twoStatesPass d c z))
      (BicatSquare.id (coevHead d z ≫ coevHead c (tensorObj a (tensorObj b z))))
      (λ_ (𝟙 z)) (pairExchangeCancel a b z) := by
  rw [twoStatesPass_eq, twoStatesPass_eq, BicatSquare.paste_changeSides, BicatSquare.comp_paste,
    BicatSquare.comp_paste]
  have h := ((isCompatible_unitExchange_twice z).comp
    ((swapHeadInvolution_natural c d (𝟙 z)).comp (isCompatible_pairExchange_twice a b z))
      ).changeSides (layersSecondStates c d z) (layersSecondStates c d z)
  rw [BicatSquare.id_comp, BicatSquare.id_comp, BicatSquare.changeSides_id_same] at h
  exact h

section Abstract

variable {B : Type u} [Bicategory.{w, v} B]

/-- The interchange obtained from a passage by undoing its word. -/
abbrev undoPassage {o q : B} {X Y : o ⟶ q} {P R : q ⟶ q} (k : P ≫ R ≅ 𝟙 q)
    (U : BicatSquare (𝟙 o) P X Y) : X ≅ Y ≫ R :=
  (ρ_ X).symm ≪≫ whiskerLeftIso X k.symm ≪≫ (α_ X P R).symm ≪≫
    whiskerRightIso (U ≪≫ λ_ Y) R

/-- Interchanges undoing passages which cancel give the cancellation of their words. -/
theorem undoPassage_twice {o q : B} {X Y : o ⟶ q} {P R : q ⟶ q} (k : P ≫ R ≅ 𝟙 q)
    (n : P ≫ P ≅ 𝟙 q) (U₁ : BicatSquare (𝟙 o) P X Y) (U₂ : BicatSquare (𝟙 o) P Y X)
    (h : IsCompatible (BicatSquare.paste U₁ U₂) (BicatSquare.id X) (λ_ (𝟙 o)) n) :
    undoPassage k U₁ =
      (ρ_ X).symm ≪≫
        whiskerLeftIso X (k.symm ≪≫ whiskerLeftIso P (λ_ R).symm ≪≫
          whiskerLeftIso P (whiskerRightIso k.symm R) ≪≫ whiskerLeftIso P (α_ P R R) ≪≫
          (α_ P P (R ≫ R)).symm ≪≫ whiskerRightIso n (R ≫ R) ≪≫ λ_ (R ≫ R)) ≪≫
        (α_ X R R).symm ≪≫ whiskerRightIso (undoPassage k U₂).symm R := by
  simp only [IsCompatible] at h
  have h' : X ◁ n.hom = 𝟙 _ ⊗≫ (U₁.hom ≫ (λ_ Y).hom) ▷ P ⊗≫ (U₂.hom ≫ (λ_ X).hom) ⊗≫ 𝟙 _ := by
    dsimp [whiskerLeftIso, whiskerRightIso] at h
    calc
      _ = (X ◁ n.hom ≫ (ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom ≫ (ρ_ X).inv := by simp
      _ = _ := by rw [h]; bicategory
  have key : (undoPassage k U₁).hom ≫ (undoPassage k U₂).hom ▷ R =
      (ρ_ X).inv ≫ X ◁ (k.inv ≫ P ◁ (λ_ R).inv ≫ P ◁ k.inv ▷ R ≫ P ◁ (α_ P R R).hom ≫
        (α_ P P (R ≫ R)).inv ≫ n.hom ▷ (R ≫ R) ≫ (λ_ (R ≫ R)).hom) ≫ (α_ X R R).inv := by
    symm
    calc
      _ = 𝟙 _ ⊗≫ X ◁ k.inv ⊗≫ (X ≫ P) ◁ k.inv ▷ R ⊗≫ (X ◁ n.hom) ▷ (R ≫ R) ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ X ◁ k.inv ⊗≫ ((X ≫ P) ◁ (k.inv ▷ R) ≫
            (U₁.hom ≫ (λ_ Y).hom) ▷ ((P ≫ R) ≫ R)) ⊗≫
          (U₂.hom ≫ (λ_ X).hom) ▷ (R ≫ R) ⊗≫ 𝟙 _ := by
        rw [h']; bicategory
      _ = _ := by
        rw [whisker_exchange]
        dsimp [whiskerLeftIso, whiskerRightIso]
        bicategory
  ext
  calc
    _ = ((undoPassage k U₁).hom ≫ (undoPassage k U₂).hom ▷ R) ≫
        (undoPassage k U₂).inv ▷ R := by simp
    _ = _ := by rw [key]; simp

/-- Undoing a passage given by an interchange and slides is sliding back. -/
theorem undoPassage_slides {o p q : B} {X : o ⟶ q} {C₀ : o ⟶ p} {T D : p ⟶ q}
    {P W R : q ⟶ q} (K : X ≅ C₀ ≫ T) (σ : W ≅ P) (S : T ≫ W ≅ D) (J : W ≫ R ≅ 𝟙 q)
    :
    undoPassage (whiskerRightIso σ.symm R ≪≫ J)
        (whiskerRightIso K P ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C₀ (whiskerLeftIso T σ.symm ≪≫ S) ≪≫
          (λ_ _).symm) =
      K ≪≫ whiskerLeftIso C₀
          (whiskerRightIso S.symm R ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso T J ≪≫ ρ_ T).symm ≪≫
        (α_ _ _ _).symm := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ (J.inv ≫ σ.hom ▷ R) ≫ K.hom ▷ (P ≫ R)) ⊗≫ C₀ ◁ T ◁ σ.inv ▷ R ⊗≫
          C₀ ◁ S.hom ▷ R ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ K.hom ⊗≫ C₀ ◁ T ◁ J.inv ⊗≫ C₀ ◁ T ◁ (σ.hom ≫ σ.inv) ▷ R ⊗≫
          C₀ ◁ S.hom ▷ R ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A passage in squares, step by step. -/
theorem passage_steps {o p q r : B} {X : o ⟶ q} {C₀ : o ⟶ p} {T : p ⟶ q} {U : p ⟶ r} {V : p ⟶ p}
    {D : p ⟶ q} {W : q ⟶ r} {L : r ⟶ q} {P : q ⟶ q} (K : X ≅ C₀ ≫ T) (σ : W ≫ L ≅ P)
    (s : T ≫ W ≅ V ≫ U) (t : U ≫ L ≅ D) (g : T ≫ W ≅ U) (i : V ≅ 𝟙 p)
    (hs : s.hom ≫ i.hom ▷ U ≫ (λ_ U).hom = g.hom) :
    BicatSquare.changeSides (u := 𝟙 o) K.symm (Iso.refl _)
        (BicatSquare.comp (BicatSquare.id C₀)
          (whiskerLeftIso T σ.symm ≪≫ BicatSquare.changeEdge (u₁ := 𝟙 p)
            (BicatSquare.paste (u := V) (v := W) (f := T) (g := U) s (t ≪≫ (λ_ D).symm))
            (whiskerRightIso i _ ≪≫ λ_ _) : BicatSquare (𝟙 p) P T D)) =
      whiskerRightIso K P ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso C₀ (whiskerLeftIso T σ.symm ≪≫
          (α_ T W L).symm ≪≫ whiskerRightIso g L ≪≫ t) ≪≫ (λ_ _).symm := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ K.hom ▷ P ⊗≫ C₀ ◁ T ◁ σ.inv ⊗≫ C₀ ◁ s.hom ▷ L ⊗≫
          C₀ ◁ (V ◁ t.hom ≫ i.hom ▷ D) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ K.hom ▷ P ⊗≫ C₀ ◁ T ◁ σ.inv ⊗≫
          C₀ ◁ (s.hom ≫ i.hom ▷ U ≫ (λ_ U).hom) ▷ L ⊗≫ C₀ ◁ t.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [hs]; bicategory

/-- An interchange from the same interchange with both slides undone. -/
theorem interchange_of_undone {o p p' q : B} {A : o ⟶ p} {C : p ⟶ q} {T : p ⟶ q} {A' : o ⟶ p'}
    {C' : p' ⟶ q} {T' : p' ⟶ q} {R : q ⟶ q} (K : A ≫ C ≅ A' ≫ T') (K' : A' ≫ C' ≅ A ≫ T)
    (S : C' ≫ R ≅ T') (S' : C ≫ R ≅ T) (m : R ≫ R ≅ 𝟙 q)
    (h : K ≪≫ whiskerLeftIso A' S.symm ≪≫ (α_ A' C' R).symm =
      (ρ_ (A ≫ C)).symm ≪≫ whiskerLeftIso (A ≫ C) m.symm ≪≫ (α_ (A ≫ C) R R).symm ≪≫
        whiskerRightIso (K' ≪≫ whiskerLeftIso A S'.symm ≪≫ (α_ A C R).symm).symm R) :
    K = (ρ_ _).symm ≪≫ whiskerLeftIso _ m.symm ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso S' _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso K'.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ S := by
  have e : K = (K ≪≫ whiskerLeftIso A' S.symm ≪≫ (α_ A' C' R).symm) ≪≫ α_ A' C' R ≪≫
      whiskerLeftIso A' S := by ext; simp
  rw [e, h]
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

end Abstract

section Slides

variable {O : Type o} {obj : O → M} {a b : O}

/-- A passage of one inserted pair past another in slides. -/
theorem twoStatesPass_eq_slides (c d : unit ⟶ tensorObj (obj a) (obj b)) (L : List O) :
    twoStatesPass c d (nest obj L) =
      whiskerRightIso (coevHeadNat c (coevHead d (nest obj L))) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (passesBlockSwap (obj a) (obj b) (nest obj L)).symm ≪≫
          coevSlideTwice d (obj a) (obj b) (nest obj L)) ≪≫ (λ_ _).symm := by
  have hs := tensor_id_leftUnitor (obj a) (slideSquare d (obj b) (nest obj L))
  rw [show (slideSquare d (obj b) (nest obj L)).hom ≫ (λ_ _).hom =
    (coevHeadSlide d (obj b) (nest obj L)).hom by simp [slideSquare]] at hs
  simp only [twoStatesPass, pairPass, coevSlideTwice]
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) _ = s at hs ⊢
  exact passage_steps (coevHeadNat c (coevHead d (nest obj L)))
    (passesBlockSwap (obj a) (obj b) (nest obj L)) s
    (coevHeadSlide d (obj a) (tensorObj (obj b) (nest obj L)))
    (compTensorLeft (obj a) (tensorHom (𝟙 (obj b)) (coevHead d (nest obj L)))
      (swapPair (obj b) (obj a) (obj b) (nest obj L)) ≪≫
        tensorIso (Iso.refl _) (coevHeadSlide d (obj b) (nest obj L)))
    (tensorId (obj a) (tensorObj (obj b) (nest obj L))) hs

/-- Two insertions at the head change places by sliding each pair back twice. -/
theorem exists_coevHeadNat_coevHead (c d : unit ⟶ tensorObj (obj a) (obj b)) (L : List O) :
    ∃ m : SwapMove (.comp (slideTwiceBackWord a b a b L) (slideTwiceBackWord a b a b L)) (.id _),
      coevHeadNat c (coevHead d (nest obj L)) =
        (ρ_ _).symm ≪≫ whiskerLeftIso _ (m.eval obj).symm ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
            whiskerRightIso (coevHeadSlideTwice obj c a b L) _) ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso (coevHeadNat d (coevHead c (nest obj L))).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (coevHeadSlideTwice obj d a b L) := by
  obtain ⟨kσ, hσ⟩ := exists_eval_passesBlockSwap obj a b L
  obtain ⟨ks, hs⟩ := exists_eval_pairsSlide obj a b L
  obtain ⟨kκ, hκ⟩ := exists_eval_cancelPasses obj a b L
  let R := slideTwiceBackWord a b a b L
  let k : SwapMove (.comp (blockSwap a b L) R) (.id _) :=
    .trans (.whiskerRight (.symm kσ) R) (slideTwiceBackMove a b a b L)
  let n : SwapMove (.comp (blockSwap a b L) (blockSwap a b L)) (.id _) :=
    .trans (.whiskerRight (.symm kσ) _) (.trans (.whiskerLeft _ (.trans (.symm kσ) ks)) kκ)
  let m : SwapMove (.comp R R) (.id _) :=
    .symm (.trans (.symm k) (.trans (.whiskerLeft _ (.symm (.leftUnit R)))
      (.trans (.whiskerLeft _ (.whiskerRight (.symm k) R)) (.trans (.whiskerLeft _ (.assoc _ R R))
        (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight n _) (.leftUnit _)))))))
  refine ⟨m, ?_⟩
  let z := nest obj L
  have hc : IsCompatible (BicatSquare.paste (twoStatesPass c d z) (twoStatesPass d c z))
      (BicatSquare.id (coevHead d z ≫ coevHead c (tensorObj (obj a) (tensorObj (obj b) z))))
      (λ_ (𝟙 z)) (n.eval obj) := by
    have e : n.eval obj = pairExchangeCancel (obj a) (obj b) z := by
      simp only [n, SwapMove.eval, hσ, hs, hκ]; rfl
    rw [e]
    exact isCompatible_twoStatesPass_twice c d z
  have h₁ := undoPassage_twice (k.eval obj) (n.eval obj) _ _ hc
  have e : ∀ c d : unit ⟶ tensorObj (obj a) (obj b),
      undoPassage (X := coevHead d (nest obj L) ≫ coevHead c (nest obj (a :: b :: L)))
          (Y := coevHead c (nest obj L) ≫ coevHead d (nest obj (a :: b :: L)))
          (k.eval obj) (twoStatesPass c d z) =
        (coevHeadNat c (coevHead d (nest obj L)) :
            coevHead d (nest obj L) ≫ coevHead c (nest obj (a :: b :: L)) ≅
              coevHead c (nest obj L) ≫ _) ≪≫
          whiskerLeftIso (coevHead c (nest obj L)) (coevHeadSlideTwice obj d a b L).symm ≪≫
            (α_ (coevHead c (nest obj L)) (coevHead d (nest obj (a :: b :: L))) (R.eval obj)).symm
                := fun c d ↦ by
    rw [twoStatesPass_eq_slides, coevHeadSlideTwice_eq,
      show k.eval obj = whiskerRightIso (passesBlockSwap (obj a) (obj b) z).symm _ ≪≫
        (slideTwiceBackMove a b a b L).eval obj by simp only [k, SwapMove.eval, hσ]; rfl]
    exact undoPassage_slides _ _ _ _
  rw [e, e] at h₁
  refine interchange_of_undone _ _ _ _ (m.eval obj) (h₁.trans ?_)
  congr 3

end Slides

end CobordismLow
