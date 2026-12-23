/-
A letter passes the cap.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.CapLetter
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ExchangeSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PassagePantsSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerPassages
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.EvSquare

/-!
# The passage of the cap

The braiding of a letter at the cap is read as a cap behind the letter, and as their exchange
followed by a cap in front.  These differ by the slide of the letter past the cap at the head.  On
open forests the slide only adds a unit of the effects, since the new colour passes every colour
by the slide of the pants.  So the passage of the cap is tracked.

## Main definitions

* `Push.capPassageHead`: the slide past the cap between the two paths.

## Main results

* `Push.isInvertible_capPassageHead`, `Push.hasPassage_cap`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

section Abstract

variable {B : Type u₁} [Bicategory.{w, v} B]

/-- A slide of a cap past an exchange, followed on two scans. -/
theorem openConjugate_passCap {W V X X' : B} {f h : W ⟶ V} {s : W ⟶ W} {g g₀ : W ⟶ V}
    {O : V ⟶ X} {O' O₄ : W ⟶ X'} {C : X' ⟶ X} (F : f ≅ h) (G : g ≅ g₀)
    (θ : h ≅ s ≫ g₀) (T : h ≫ O ≅ O' ≫ C) (y : s ≫ O₄ ≅ O') (z : g₀ ≫ O ≅ O₄ ≫ C)
    (e : T = whiskerRightIso θ O ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso s z ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso y C) :
    (BicatSquare.comp (whiskerRightIso F O ≪≫ T : BicatSquare O' O f C)
        (BicatSquare.idSides O)).inv ≫
      (whiskerRightIso F (𝟙 V) ≪≫ ρ_ h ≪≫ θ ≪≫
          whiskerLeftIso s (G.symm ≪≫ (ρ_ g).symm)).hom ▷ O ≫
      (BicatSquare.comp (y ≪≫ (ρ_ O').symm : BicatSquare O' O₄ s (𝟙 X'))
        (BicatSquare.comp (whiskerRightIso G O ≪≫ z : BicatSquare O₄ O g C)
          (BicatSquare.idSides O))).hom =
      (Iso.refl O').hom ▷ (C ≫ 𝟙 X) ≫ O' ◁ (λ_ (C ≫ 𝟙 X)).symm.hom := by
  rw [Iso.inv_comp_eq]
  subst e
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ F.hom ▷ O ⊗≫ θ.hom ▷ O ⊗≫ s ◁ (G.inv ≫ G.hom) ▷ O ⊗≫ s ◁ z.hom ⊗≫
          y.hom ▷ C ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A layer followed by a slide, read from a removed identity, is the slide undone. -/
theorem isNatural_identity_slide {Q Q' Q₁ R₁ R : B} {l : Q ⟶ Q} (τ : l ≅ 𝟙 Q) {G : Q ⟶ Q₁}
    {v : Q₁ ⟶ R} {S : Q ⟶ Q'} {F : Q' ⟶ R₁} {S₁ : Q₁ ⟶ R₁} {lam : R₁ ⟶ R}
    (σ : S ≫ F ≅ G ≫ S₁) (μ : BicatSquare v lam S₁ (𝟙 R)) {H : Q ⟶ R} (γ : G ≫ v ≅ H)
    {E : BicatSquare l v G H} (hE : E.hom = γ.hom ≫ (λ_ H).inv ≫ τ.inv ▷ H) :
    BicatSquare.IsNatural (BicatSquare.comp E μ)
      (BicatSquare.comp (ρ_ S ≪≫ (λ_ S).symm ≪≫ whiskerRightIso τ.symm S :
          BicatSquare l (𝟙 Q') S S)
        ((λ_ (F ≫ lam)).symm : BicatSquare (𝟙 Q') lam F (F ≫ lam)))
      σ.inv
      (BicatSquare.changeEnds γ (Iso.refl _)
        (BicatSquare.paste (σ : BicatSquare G F S S₁) μ)).inv := by
  simp only [BicatSquare.IsNatural]
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [hE]
  symm
  calc
    _ = 𝟙 _ ⊗≫ G ◁ μ.hom ⊗≫ γ.hom ▷ 𝟙 R ⊗≫ (τ.inv ▷ (H ≫ 𝟙 R) ≫
          l ◁ (γ.inv ▷ 𝟙 R ⊗≫ G ◁ μ.inv ⊗≫ σ.inv ▷ lam ⊗≫ 𝟙 (S ≫ F ≫ lam))) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ G ◁ μ.hom ⊗≫ (γ.hom ≫ γ.inv) ▷ 𝟙 R ⊗≫ G ◁ μ.inv ⊗≫ σ.inv ▷ lam ⊗≫
          τ.inv ▷ (S ≫ F ≫ lam) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ (μ.hom ≫ μ.inv) ⊗≫ σ.inv ▷ lam ⊗≫ τ.inv ▷ (S ≫ F ≫ lam) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Abstract

namespace Forest

open Canon.SymmetricMonoidalBicategoryData

variable {M : Type u₁} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {a : M}

/-- A cap at the head behind a further factor, with the tensored identity removed. -/
theorem tensor_id_capHead (e : a ⟶ unit) (z : M) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        ((λ_ (capHead e z)).symm : BicatSquare (𝟙 (tensorObj a z)) (leftUnitor z).hom
          (tensorHom e (𝟙 z)) (capHead e z))).hom =
      (compTensorLeft a (tensorHom e (𝟙 z)) (leftUnitor z).hom).hom ≫
        (λ_ (tensorHom (𝟙 a) (capHead e z))).inv ≫
          (tensorId a (tensorObj a z)).inv ▷ tensorHom (𝟙 a) (capHead e z) := by
  rw [tensor_id_hom]
  refine congrArg (fun t => (compTensorLeft a _ _).hom ≫ t) ?_
  have h := compTensorLeft_id_comp a (capHead e z)
  rw [Iso.symm_hom, Iso.eq_inv_comp, ← h]
  have k : tensorHom₂ (𝟙 (𝟙 a)) (λ_ (capHead e z)).hom ≫
      tensorHom₂ (𝟙 (𝟙 a)) (λ_ (capHead e z)).inv = 𝟙 _ := by
    rw [← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp, Iso.hom_inv_id,
      Canon.HomFunctor.tensorHom₂_id]
  simp only [Category.assoc, reassoc_of% k, Iso.hom_inv_id, Category.comp_id]

/-- The slide past the cap at the head, read behind the bracketings, is the naturality of the
braiding at the cap. -/
theorem isNatural_capHeadSlide (e : a ⟶ unit) (z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (BicatSquare.paste (associatorNatSecond a e z)
          (BicatSquare.tensor (BicatSquare.id (𝟙 a))
            ((λ_ (capHead e z)).symm : BicatSquare (𝟙 (tensorObj a z)) (leftUnitor z).hom
              (tensorHom e (𝟙 z)) (capHead e z))))
        (BicatSquare.paste (swapHeadSquare a unit z) (swapUnitSquare a z)))
      (BicatSquare.comp
        (BicatSquare.paste (swapHeadSquare a a z) (swapIdentitySquare a a z))
        (BicatSquare.paste (associatorNatFirst e a z)
          ((λ_ (capHead e (tensorObj a z))).symm : BicatSquare (𝟙 (tensorObj a (tensorObj a z)))
            (leftUnitor (tensorObj a z)).hom (tensorHom e (𝟙 (tensorObj a z)))
            (capHead e (tensorObj a z)))))
      (BicatSquare.tensor (braidingNat (𝟙 a) e) (BicatSquare.id (𝟙 z))).hom
      (capSlide e z).inv := by
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste]
  refine (isNatural_swapElbowSquare e a z).paste ?_
  have h := isNatural_identity_slide (tensorId a (tensorObj a z)) (swapElbowSquare e a z)
    (swapUnitSquare a z) (compTensorLeft a (tensorHom e (𝟙 z)) (leftUnitor z).hom)
    (tensor_id_capHead e z)
  exact h

end Forest

open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂ tensorIso
  tensorObj tensorIso_refl swapHead leftUnitor associatorNatFirst associatorNatSecond
  compTensorRight readingAfterIso readingBesideIso swapHeadSquare
  swapIdentitySquare)
open Canon.SymmetricMonoidalComputad (Word LayerReading PathReading braidReading)

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A letter slides past the cap at the head. -/
def capPassageHead (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.cons letter (.of (.cap L))) (.nil _)) ≅
      pathValue D (.cons (.swap letter letter L) (.cons (.of (.cap (letter :: L))) (.nil _))) :=
  whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (capLayerIso D L)) _ ≪≫ ρ_ _ ≪≫
    ((ρ_ _).symm ≪≫ Iso.symm (Forest.capSlide D.counit (nest (letterValue D) L))) ≪≫
      whiskerLeftIso _ ((capLayerIso D (letter :: L)).symm ≪≫ (ρ_ _).symm)

/-- The cap at the head as a square from the reading of its letter. -/
abbrev capHeadSquare (L : List PUnit.{u + 1}) :
    BicatSquare (Word.reading (letterValue D) circle L) (leftUnitor (nest (letterValue D) L)).hom
      (tensorHom D.counit (𝟙 (nest (letterValue D) L)))
      (Forest.capHead D.counit (nest (letterValue D) L)) :=
  (λ_ _).symm

/-- The square of a cap is the cap at the head, read as its layer. -/
theorem capSquare_eq (L : List PUnit.{u + 1}) :
    (capReading D).square L = BicatSquare.changeSides (Iso.refl _)
      ((capLayerIso D L).symm ≪≫ (ρ_ _).symm) (capHeadSquare D L) := by
  ext
  simp only [capReading, headSquare, capHeadSquare, capLayerIso]
  dsimp [Word.readingInverse, Word.reading, Word.readingInv, Word.flatten, Word.eval,
    whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A cap behind a letter, read by the cap at the head tensored on the left. -/
theorem isCompatible_id_tensor_cap (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible (((PathReading.id circle).tensor (capReading D)).square L)
      (BicatSquare.changeSides (Iso.refl _)
        ((tensorIso (Iso.refl (𝟙 D.obj)) (capLayerIso D L)).symm ≪≫ (ρ_ _).symm)
        (BicatSquare.paste (associatorNatSecond D.obj D.counit (nest (letterValue D) L))
          (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (capHeadSquare D L))))
      (readingAfterIso D.obj D.obj (nest (letterValue D) L)
        (Word.reading (letterValue D) circle L))
      (readingAfterIso D.obj _ (nest (letterValue D) L)
        (leftUnitor (nest (letterValue D) L)).hom) := by
  have hS := BicatSquare.isCompatible_refl ((capReading D).square L)
  nth_rw 2 [capSquare_eq D L] at hS
  have h1 := ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 D.obj))).tensor hS).changeSides
    (Iso.refl _)
    (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
      ((capReading D).path L)).symm
  erw [BicatSquare.tensor_id_changeSides, tensorIso_refl] at h1
  erw [BicatSquare.changeSides_changeSides, Iso.refl_trans] at h1
  have hq : tensorIso (Iso.refl (𝟙 D.obj)) ((capLayerIso D L).symm ≪≫ (ρ_ _).symm) ≪≫
        (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
          ((capReading D).path L)).symm =
      (tensorIso (Iso.refl (𝟙 D.obj)) (capLayerIso D L)).symm ≪≫ (ρ_ _).symm := by
    rw [show tensorIso (Iso.refl (𝟙 D.obj)) ((capLayerIso D L).symm ≪≫ (ρ_ _).symm) =
      (tensorIso (Iso.refl (𝟙 D.obj)) (capLayerIso D L)).symm ≪≫
        tensorIso (Iso.refl (𝟙 D.obj)) (ρ_ (layerValue D (RibbonLayer.cap L))).symm from by
        ext
        simp [← PrelaxFunctor.map₂_comp]]
    exact (Iso.trans_assoc _ _ _).trans <| congrArg (fun t => _ ≪≫ t)
      (Canon.SymmetricMonoidalBicategoryData.tensorIso_rightUnitor_trans_compTensorLeft _ _)
  erw [hq] at h1
  have h := (PathReading.isCompatible_id_tensor (capReading D) (letter : PUnit.{u + 1}) L).trans
    (h1.pasteLeft (associatorNatSecond D.obj D.counit (nest (letterValue D) L)))
  rw [← BicatSquare.changeSides_refl
      (associatorNatSecond D.obj D.counit (nest (letterValue D) L))] at h
  erw [BicatSquare.paste_changeSides] at h
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h
  · ext
    simp [readingAfterIso, whiskerLeftIso, tensorIso_refl]
  · ext
    simp [readingAfterIso, whiskerLeftIso, tensorIso_refl]
    exact Category.comp_id _

/-- A cap in front of a letter, read by the cap at the head. -/
theorem isCompatible_cap_tensor_id (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible (((capReading D).tensor (PathReading.id circle)).square L)
      (BicatSquare.changeSides (Iso.refl _)
        ((capLayerIso D (letter :: L)).symm ≪≫ (ρ_ _).symm)
        (BicatSquare.paste (associatorNatFirst D.counit D.obj (nest (letterValue D) L))
          (capHeadSquare D (letter :: L))))
      (readingBesideIso D.obj D.obj (nest (letterValue D) L)
        (Word.reading (letterValue D) circle (letter :: L)))
      (readingBesideIso _ D.obj (nest (letterValue D) L)
        (leftUnitor (nest (letterValue D) (letter :: L))).hom) := by
  have h := PathReading.isCompatible_tensor_id (capReading D) (letter : PUnit.{u + 1}) L
  have ht := LayerReading.isNatural_tensorPathSquare_nil ((capReading D).square (letter :: L))
  change BicatSquare.IsNatural _ _ (𝟙 _) (𝟙 _) at ht
  nth_rw 2 [capSquare_eq D (letter :: L)] at h
  rw [← ht.eq_of_id] at h
  have e : ∀ (E : BicatSquare (Word.reading (letterValue D) circle (letter :: L))
      (leftUnitor (nest (letterValue D) (letter :: L))).hom
      (tensorHom D.counit (𝟙 (nest (letterValue D) (letter :: L))))
      (Forest.capHead D.counit (nest (letterValue D) (letter :: L)))),
      BicatSquare.paste (associatorNatFirst D.counit D.obj (nest (letterValue D) L))
          (BicatSquare.changeSides (Iso.refl _)
            ((capLayerIso D (letter :: L)).symm ≪≫ (ρ_ _).symm) E) =
        BicatSquare.changeSides (Iso.refl _)
          ((capLayerIso D (letter :: L)).symm ≪≫ (ρ_ _).symm)
          (BicatSquare.paste (associatorNatFirst D.counit D.obj (nest (letterValue D) L)) E) :=
    fun E => by
      rw [← BicatSquare.paste_changeSides (q := Iso.refl _), BicatSquare.changeSides_refl]
  erw [e] at h
  exact h

/-- The slide past the cap matches the naturality of the braiding at the cap. -/
theorem isNatural_capPassageHead (L : List PUnit.{u + 1}) :
    BicatSquare.IsNatural
      ((((PathReading.id circle).tensor (capReading D)).comp (braidReading circle .unit)).square L)
      (((braidReading circle circle).comp
        ((capReading D).tensor (PathReading.id circle))).square L)
      (tensorHom₂
        (Canon.SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) D.counit).hom
        (𝟙 (𝟙 (nest (letterValue D) L))))
      (capPassageHead D L).hom := by
  have hA := ((isCompatible_id_tensor_cap D L).comp
    (PathReading.isCompatible_braidReading_unit (G := RibbonLayer)
      (layerHom := fun f => layerValue D f) (letter : PUnit.{u + 1}) L)).changeSides
    (compTensorRight _ _ _)
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (.cons (.cons letter (.of (.cap L))) (.nil _)) (.nil _)).symm
  have hB := ((isCompatible_swap_identity D L).comp
    (isCompatible_cap_tensor_id D L)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (.cons (.swap letter letter L) (.nil _))
      (.cons (.of (.cap (letter :: L))) (.nil _))).symm
  refine BicatSquare.IsNatural.congr hA.symm hB.symm ?_
  have k := BicatSquare.IsNatural.comp_changeSides_left
    (Forest.isNatural_capHeadSlide D.counit (nest (letterValue D) L))
    (e₁ := (tensorIso (Iso.refl (𝟙 D.obj)) (capLayerIso D L)).symm ≪≫ (ρ_ _).symm)
    (e₂ := Iso.refl _) (e₁' := (ρ_ _).symm)
    (e₂' := (capLayerIso D (letter :: L)).symm ≪≫ (ρ_ _).symm)
    (C := compTensorRight _ _ (nest (letterValue D) L))
    (C' := compTensorRight _ _ (nest (letterValue D) L))
    (E := (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (.cons (.cons letter (.of (.cap L))) (.nil _)) (.nil _)).symm)
    (E' := (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (.cons (.swap letter letter L) (.nil _))
      (.cons (.of (.cap (letter :: L))) (.nil _))).symm)
    (p' := tensorHom₂
      (Canon.SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) D.counit).hom
      (𝟙 (𝟙 (nest (letterValue D) L))))
    (q' := (capPassageHead D L).hom) ?_ ?_
  · erw [BicatSquare.changeSides_refl] at k
    exact k
  · change (_ ≫ tensorHom₂ _ _) = (_ ≫ _ ≫ _) ≫ _
    simp [compTensorRight, tensorHom₂, ← PrelaxFunctor.map₂_comp, unitors_equal]
  · simp only [capPassageHead]
    generalize Forest.capSlide D.counit (nest (letterValue D) L) = S,
      tensorIso (Iso.refl (𝟙 D.obj)) (capLayerIso D L) = T
    dsimp [Layers.evalAppend, Layers.eval, Canon.SymmetricMonoidalBicategoryData.Layer.eval,
      whiskerLeftIso, whiskerRightIso]
    calc
      _ = 𝟙 _ ⊗≫ (T.inv ≫ T.hom) ⊗≫ S.inv ⊗≫
            swapHead D.obj D.obj (nest (letterValue D) L) ◁
              (capLayerIso D (letter :: L)).inv ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- On open forests the slide past the cap is an agreement of effects. -/
theorem isInvertible_capPassageHead (L : List PUnit.{u + 1}) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) (capPassageHead D L) := by
  refine isInvertible_of_openConjugate _ fun q c => ?_
  obtain ⟨x, cs⟩ := c
  have h₁ : scanActCell D (Layer.cons letter (.of (RibbonLayer.cap L)))
      ((x, cs) : NestColouring q (letter :: L)) =
      whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (capLayerIso D L)) _ ≪≫
        Forest.liftCellMap (L := letter :: L) (L' := L) (cs := cs)
          (cs' := ((0 : Fin (q + 1)), cs.map Fin.succ)) x (x' := x.succ)
          (Forest.capCarries D.counit (Forest.act D.mul q x))
          (Forest.capCell D.counit D.rightUnit cs) :=
    liftCellMap_whiskerRight D (L := letter :: L) (L' := L) (capLayerIso D L) _ _
  have h₂ : scanActCell D (Layer.swap letter letter L)
      (((0 : Fin (q + 1)), x.succ, cs.map Fin.succ) :
        NestColouring (q + 1) (letter :: letter :: L)) =
      Forest.exchangeCell (Forest.pantsCarries D.mul (Forest.act D.mul q x))
        (cs.map Fin.succ) ≪≫ (ρ_ _).symm := by
    rw [← Forest.pass_succ_zero (α := D.assoc) (β := D.braid) (m := D.mul) x]
    rfl
  dsimp only [openConjugate, pathOpenCell, pathScan, scanAct, scanRibbon]
  erw [h₁, h₂]
  refine (congrArg (IsOpenStep D) (openConjugate_passCap _ _ _ _ _ _
    (capPast_eq (m := D.mul) (i := D.unit) D.counit D.rightUnit x cs))).mpr ?_
  have hφ : EffectsAgree D ((Effects.nil (q := q)).snoc .colour)
      (((Effects.nil (q := q)).snoc .colour).snoc .keep)
      (λ_ (Forest.capHead D.counit (Forest.slots D.obj q) ≫ 𝟙 _)).symm :=
    EffectsAgree.symm (effectsAgree_snocKeep (Effects.nil.snoc .colour))
  exact IsOpenStep.mk (w := Iso.refl _) hφ (.refl _)

/-- **The passage of the cap is tracked.** -/
theorem hasPassage_cap :
    HasPassage D
      (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
      (capReading D) :=
  fun L => ⟨capPassageHead D L, isInvertible_capPassageHead D L, isNatural_capPassageHead D L⟩

end BordismPresentation.Push
