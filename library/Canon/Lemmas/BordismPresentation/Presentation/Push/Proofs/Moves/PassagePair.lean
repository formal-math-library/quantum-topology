/-
A letter passes a pair by a tracked cell.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairBehind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerHeadCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerPassages
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ExchangeSteps
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.CoevSquare

/-!
# A letter passes a pair by a tracked cell

A pair behind a letter, followed by the two exchanges of the letter with the colours of the pair,
is the pair at the head, by the slide.  On open forests the slide scans to the units between their
effects, so the passage of pairs is tracked.

## Main results

* `Push.isInvertible_passPairCell`: the slide of a pair past a letter is tracked.
* `Push.hasPassage_pair`: the passage of pairs.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂ tensorObj
  tensorIso compTensorLeft compTensorRight coevHead coevHeadSlide associatorNatSecond
  associatorNatFirst readingAfterIso chartReadingIso readingBesideIso associatorReadingIso
  tensorId)
open Canon.SymmetricMonoidalComputad (PathReading LayerReading braidReading)

noncomputable section

namespace BordismPresentation.Push

/-- The scans of a pair slid past a letter differ by units. -/
theorem openConjugate_passPair {B : Type u₁} [Bicategory.{w, v} B] {W W₁ W₂ W₃ X : B}
    {f h : W ⟶ W₁} {s₁ : W₁ ⟶ W₂} {s₂ : W₂ ⟶ W₃} {g g₀ : W ⟶ W₃} {O : W ⟶ X} {O₁ : W₁ ⟶ X}
    {O₂ : W₂ ⟶ X} {O₃ : W₃ ⟶ X} {K : X ⟶ X} (F : f ≅ h) (G : g ≅ g₀)
    (x₂ : s₁ ≫ O₂ ≅ O₁) (x₃ : s₂ ≫ O₃ ≅ O₂) (T : h ≫ O₁ ≅ O ≫ K) (P : g₀ ≫ O₃ ≅ O ≫ K)
    (sl : h ≫ s₁ ≫ s₂ ≅ g₀)
    (e : T = whiskerLeftIso h (α_ s₁ s₂ O₃ ≪≫ whiskerLeftIso s₁ x₃ ≪≫ x₂).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso sl O₃ ≪≫ P) :
    (BicatSquare.comp (Iso.trans (whiskerRightIso F O₁) T : BicatSquare O O₁ f K)
        (BicatSquare.comp (x₂ ≪≫ (ρ_ O₁).symm : BicatSquare O₁ O₂ s₁ (𝟙 X))
          (BicatSquare.comp (x₃ ≪≫ (ρ_ O₂).symm : BicatSquare O₂ O₃ s₂ (𝟙 X))
            (BicatSquare.idSides O₃)))).inv ≫
        (whiskerLeftIso f (whiskerLeftIso s₁ (ρ_ s₂)) ≪≫ whiskerRightIso F _ ≪≫ sl ≪≫
          G.symm ≪≫ (ρ_ g).symm).hom ▷ O₃ ≫
        (BicatSquare.comp (Iso.trans (whiskerRightIso G O₃) P : BicatSquare O O₃ g K)
          (BicatSquare.idSides O₃)).hom =
      (Iso.refl O).hom ▷ (K ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X) ≫
        O ◁ (whiskerLeftIso K (λ_ (𝟙 X ≫ 𝟙 X) ≪≫ λ_ (𝟙 X))).hom := by
  subst e
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ P.inv ⊗≫ sl.inv ▷ O₃ ⊗≫ h ◁ (s₁ ◁ x₃.hom ≫ x₂.hom) ⊗≫ F.inv ▷ O₁ ⊗≫
          f ◁ x₂.inv ⊗≫ f ◁ s₁ ◁ x₃.inv ⊗≫ F.hom ▷ (s₁ ≫ s₂ ≫ O₃) ⊗≫ sl.hom ▷ O₃ ⊗≫
          (G.inv ≫ G.hom) ▷ O₃ ⊗≫ P.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P.inv ⊗≫ sl.inv ▷ O₃ ⊗≫ h ◁ (s₁ ◁ x₃.hom ≫ x₂.hom) ⊗≫
          (F.inv ▷ O₁ ≫ f ◁ (x₂.inv ≫ s₁ ◁ x₃.inv)) ⊗≫ F.hom ▷ (s₁ ≫ s₂ ≫ O₃) ⊗≫
          sl.hom ▷ O₃ ⊗≫ P.hom ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ P.inv ⊗≫ sl.inv ▷ O₃ ⊗≫ h ◁ (s₁ ◁ x₃.hom ≫ (x₂.hom ≫ x₂.inv) ≫ s₁ ◁ x₃.inv) ⊗≫
          (F.inv ≫ F.hom) ▷ (s₁ ≫ s₂ ≫ O₃) ⊗≫ sl.hom ▷ O₃ ⊗≫ P.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ P.inv ⊗≫ (sl.inv ≫ sl.hom) ▷ O₃ ⊗≫ P.hom ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.inv_hom_id, Category.id_comp, whiskerLeft_hom_inv]; bicategory
    _ = 𝟙 _ ⊗≫ (P.inv ≫ P.hom) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The tails after a pair and two kept effects are those after the pair. -/
theorem pairKeepDrop_eq {B : Type u₁} [Bicategory.{w, v} B] {X Z Q : B} (K : X ⟶ X)
    (R : X ⟶ Z) (d : Z ⟶ Q) :
    (whiskerRightIso (whiskerLeftIso K (λ_ (𝟙 X ≫ 𝟙 X) ≪≫ λ_ (𝟙 X))).symm (R ≫ d) ≪≫
        α_ K (𝟙 X ≫ 𝟙 X ≫ 𝟙 X) (R ≫ d) ≪≫
          whiskerLeftIso K (α_ (𝟙 X) (𝟙 X ≫ 𝟙 X) (R ≫ d) ≪≫
            whiskerLeftIso (𝟙 X) (α_ (𝟙 X) (𝟙 X) (R ≫ d) ≪≫
              whiskerLeftIso (𝟙 X) (λ_ (R ≫ d)) ≪≫ λ_ (R ≫ d)) ≪≫ λ_ (R ≫ d)) ≪≫
          (α_ K R d).symm).hom =
      (α_ K (𝟙 X) (R ≫ d) ≪≫ whiskerLeftIso K (λ_ (R ≫ d)) ≪≫ (α_ K R d).symm).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Pasting with a square with the last side changed. -/
theorem paste_changeSides_right {B : Type u₁} [Bicategory.{w, v} B] {a a' b b' c c' : B}
    {u : a ⟶ b} {v : a' ⟶ b'} {u' : b ⟶ c} {v' : b' ⟶ c'} {f : a ⟶ a'} {g : b ⟶ b'}
    {h h' : c ⟶ c'} (r : h ≅ h') (s : BicatSquare u v f g) (t : BicatSquare u' v' g h) :
    BicatSquare.paste s (BicatSquare.changeSides (Iso.refl _) r t) =
      BicatSquare.changeSides (Iso.refl _) r (BicatSquare.paste s t) := by
  rw [← BicatSquare.paste_changeSides (q := Iso.refl _), BicatSquare.changeSides_refl]

/-- The comparisons of a slid pair and its square agree. -/
theorem passPairSides_eq {B : Type u₁} [Bicategory.{w, v} B] {W W₁ W₂ W₃ : B} {f h : W ⟶ W₁}
    {s₁ : W₁ ⟶ W₂} {s₂ : W₂ ⟶ W₃} {g g₀ : W ⟶ W₃} (F : f ≅ h) (G : g ≅ g₀)
    (sl : h ≫ s₁ ≫ s₂ ≅ g₀) :
    (whiskerRightIso (F.symm ≪≫ (ρ_ f).symm) (s₁ ≫ s₂) ≪≫
        whiskerLeftIso (f ≫ 𝟙 W₁) (whiskerLeftIso s₁ (ρ_ s₂).symm) ≪≫
          (whiskerLeftIso f (λ_ (s₁ ≫ s₂ ≫ 𝟙 W₃)).symm ≪≫ (α_ f (𝟙 W₁) _).symm).symm).hom ≫
        (whiskerLeftIso f (whiskerLeftIso s₁ (ρ_ s₂)) ≪≫ whiskerRightIso F _ ≪≫ sl ≪≫
          G.symm ≪≫ (ρ_ g).symm).hom =
      (sl.hom ≫ (λ_ g₀).inv) ≫ (whiskerRightIso (Iso.refl (𝟙 W)) g₀ ≪≫
        whiskerLeftIso (𝟙 W) (G.symm ≪≫ (ρ_ g).symm) ≪≫ ((λ_ (g ≫ 𝟙 W₃)).symm).symm).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (F.inv ≫ F.hom) ▷ (s₁ ≫ s₂) ⊗≫ sl.hom ⊗≫ G.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A pair followed by two kept effects is a pair. -/
theorem effectsAgree_pairKeep {q : ℕ} (a b : Fin q) :
    EffectsAgree D (((Effects.nil.snoc .keep).snoc .keep).snoc (.pair a b))
      (Effects.nil.snoc (.pair a b))
      (whiskerLeftIso _ (λ_ (𝟙 _ ≫ 𝟙 (Forest.slots D.obj q)) ≪≫ λ_ (𝟙 _))) where
  carries c := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (Forest.Respects.whiskerLeft _ ((Forest.respects_leftUnitor _).trans
      (Forest.respects_leftUnitor (Forest.Carries.id (Forest.act D.mul q c))))).changeSides_eq
  drop ps := by
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    exact pairKeepDrop_eq _ (pairsRun D ps) (Forest.dropAll D.counit q)

variable (D)

/-- A pair slid past a letter, on layers. -/
abbrev passPairCell (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.cons letter (.of (.pair L)))
        (.cons (.swap letter letter (letter :: L))
          (.cons (.cons letter (.swap letter letter L)) (.nil _)))) ≅
      pathValue D (.cons (.of (.pair (letter :: L))) (.nil _)) :=
  whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
    whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D L)) _ ≪≫
      coevHeadSlide (D.unit ≫ D.comul) D.obj (nest (letterValue D) L) ≪≫
        (pairLayerIso D (letter :: L)).symm ≪≫ (ρ_ _).symm

variable {D}

/-- A pair slid past a letter is tracked. -/
theorem isInvertible_passPairCell (L : List PUnit.{u + 1}) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step D)) (passPairCell D L) := by
  refine isInvertible_of_openConjugate _ fun q c => ?_
  obtain ⟨a, b, x, cs⟩ := c
  let S₁ := Forest.exchangeCell (i := D.unit) (Forest.pass D.mul D.assoc D.braid q x b) cs
  have h₁ : scanActCell D (Layer.cons letter (.swap letter letter L))
      ((a, b, x, cs) : NestColouring q (letter :: letter :: letter :: L)) =
      Forest.liftCell a S₁ ≪≫ (ρ_ _).symm :=
    liftCellMap_keep (L := letter :: letter :: L) (L' := letter :: letter :: L)
      (c := ((b, x, cs) : NestColouring q (letter :: letter :: L)))
      (col := ((x, b, cs) : NestColouring q (letter :: letter :: L))) a S₁
  have h₂ : scanActCell D (Layer.cons letter (.of (RibbonLayer.pair L)))
      ((x, a, b, cs) : NestColouring q (letter :: letter :: letter :: L)) =
      whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D L)) _ ≪≫
        Forest.liftCellMap (L := L) (L' := letter :: letter :: L) (cs := (a, b, cs)) (cs' := cs) x
          (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b x)
          (Forest.pairCell (i := D.unit) (D.unit ≫ D.comul) a b cs) :=
    liftCellMap_whiskerRight D (L := L) (L' := letter :: letter :: L) (pairLayerIso D L) _ _
  dsimp only [openConjugate, pathOpenCell, pathScan, scanAct]
  erw [h₁, h₂]
  exact (congrArg (IsOpenStep D) (openConjugate_passPair _ _ _ _ _ _ _
    (Forest.liftCellMap_pairCell (i := D.unit) (D.unit ≫ D.comul)
      (Forest.pass D.mul D.assoc D.braid q x a) (Forest.pass D.mul D.assoc D.braid q x b)
        cs))).mpr
    (IsOpenStep.mk (w := Iso.refl _) (effectsAgree_pairKeep a b) (.refl _))

/-- A pair behind a letter reads as its insertion tensored on the left. -/
theorem isCompatible_id_tensor_pair (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible
      (((PathReading.id (G := RibbonLayer) (layerHom := fun f => layerValue D f) circle).tensor
        (pairReading D)).square L)
      (BicatSquare.changeSides (Iso.refl _)
        ((tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D L)).symm ≪≫ (ρ_ _).symm)
        (BicatSquare.paste (associatorNatSecond D.obj (D.unit ≫ D.comul) (nest (letterValue D) L))
          (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
            (BicatSquare.equivalenceSquare
              (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L))
              (tensorHom (D.unit ≫ D.comul) (𝟙 (nest (letterValue D) L)))
              (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
                (nest (letterValue D) L)).hom))))
      (readingAfterIso D.obj Canon.SymmetricMonoidalBicategoryData.unit (nest (letterValue D) L)
        (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).hom)
      (chartReadingIso D.obj D.obj D.obj (nest (letterValue D) L)) := by
  have h₁ := ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 D.obj))).tensor
    (isCompatible_pairSquare D L)).changeSides (Iso.refl _)
    (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
      (Layers.single (.of (.pair L)))).symm
  rw [BicatSquare.tensor_id_changeSides,
    Canon.SymmetricMonoidalBicategoryData.tensorIso_refl] at h₁
  erw [BicatSquare.changeSides_changeSides] at h₁
  have hq : tensorIso (Iso.refl (𝟙 D.obj)) ((pairLayerIso D L).symm ≪≫ (ρ_ _).symm) ≪≫
        (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
          (Layers.single (.of (.pair L)))).symm =
      (tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D L)).symm ≪≫ (ρ_ _).symm := by
    refine Eq.trans ?_ (congrArg (_ ≪≫ ·)
      (Canon.SymmetricMonoidalBicategoryData.tensorIso_rightUnitor_trans_compTensorLeft D.obj _))
    change tensorIso (Iso.refl (𝟙 D.obj)) _ ≪≫ _ =
      tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D L).symm ≪≫
        (tensorIso (Iso.refl (𝟙 D.obj)) (ρ_ _).symm ≪≫ _)
    erw [← Iso.trans_assoc, Forest.tensorIso_trans_tensorIso, Iso.refl_trans]
    rfl
  erw [hq, Iso.refl_trans] at h₁
  have h := (PathReading.isCompatible_id_tensor (pairReading D) letter L).trans
    (h₁.pasteLeft (associatorNatSecond D.obj (D.unit ≫ D.comul) (nest (letterValue D) L)))
  erw [paste_changeSides_right] at h
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h <;>
    ext <;> simp [readingAfterIso, chartReadingIso, whiskerLeftIso,
      Canon.SymmetricMonoidalComputad.Word.reading, Canon.SymmetricMonoidalComputad.Word.eval,
      Canon.SymmetricMonoidalBicategoryData.tensorIso_refl] <;>
    first | exact Category.comp_id _ | rfl

/-- A pair in front of a letter reads as the insertion in front of it. -/
theorem isCompatible_pair_tensor_id (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible
      (((pairReading D).tensor
        (PathReading.id (G := RibbonLayer) (layerHom := fun f => layerValue D f) circle)).square L)
      (BicatSquare.changeSides (Iso.refl _) ((pairLayerIso D (letter :: L)).symm ≪≫ (ρ_ _).symm)
        (BicatSquare.paste
          (associatorNatFirst (D.unit ≫ D.comul) D.obj (nest (letterValue D) L))
          (BicatSquare.equivalenceSquare
            (Canon.SymmetricMonoidalBicategoryData.leftUnitor
              (nest (letterValue D) (letter :: L)))
            (tensorHom (D.unit ≫ D.comul) (𝟙 (nest (letterValue D) (letter :: L))))
            (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
              (nest (letterValue D) (letter :: L))).hom)))
      (readingBesideIso Canon.SymmetricMonoidalBicategoryData.unit D.obj
        (nest (letterValue D) L)
        (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) (letter :: L))).hom)
      (whiskerLeftIso _ (whiskerRightIso (tensorId (tensorObj D.obj D.obj) _) _ ≪≫ λ_ _ ≪≫
        associatorReadingIso D.obj D.obj (nest (letterValue D) (letter :: L)))) := by
  have h := (PathReading.isCompatible_tensor_id (pairReading D) letter L).trans
    ((isCompatible_pairSquare D (letter :: L)).pasteLeft
      (associatorNatFirst (D.unit ≫ D.comul) D.obj (nest (letterValue D) L)))
  have ht := LayerReading.isNatural_tensorPathSquare_nil ((pairReading D).square (letter :: L))
  change BicatSquare.IsNatural _ _ (𝟙 _) (𝟙 _) at ht
  rw [← ht.eq_of_id] at h
  erw [paste_changeSides_right] at h
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h <;>
    ext <;> simp [readingBesideIso, whiskerLeftIso, associatorReadingIso,
      Canon.SymmetricMonoidalComputad.Word.reading,
      Canon.SymmetricMonoidalComputad.Word.eval] <;>
    first | exact congrArg (_ ≫ ·) (Category.comp_id _) | rfl

/-- **The passage of pairs is tracked.** -/
theorem hasPassage_pair :
    HasPassage D
      (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
      (pairReading D) := fun l => by
  refine ⟨passPairCell D l, isInvertible_passPairCell l, ?_⟩
  have hS := ((isCompatible_id_tensor_pair l).comp
    (PathReading.isCompatible_braidReading_pair (G := RibbonLayer)
      (layerHom := fun f => layerValue D f) letter letter letter l)).changeSides
    (compTensorRight _ _ _)
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (Layers.single (.cons letter (.of (.pair l))))
      (.cons (.swap letter letter (letter :: l))
        (.single (.cons letter (.swap letter letter l))))).symm
  have hT := ((PathReading.isCompatible_braidReading_unit (G := RibbonLayer)
      (layerHom := fun f => layerValue D f) letter l).comp
    (isCompatible_pair_tensor_id l)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (.nil _)
      (Layers.single (.of (.pair (letter :: l))))).symm
  refine BicatSquare.IsNatural.congr hS.symm hT.symm ?_
  have k := BicatSquare.IsNatural.comp_changeSides_left
    (Canon.SymmetricMonoidalBicategoryData.isNatural_coevHeadSlide (D.unit ≫ D.comul) D.obj
      (nest (letterValue D) l))
    (e₁ := (tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D l)).symm ≪≫ (ρ_ _).symm)
    (e₂ := whiskerLeftIso _ (ρ_ _).symm)
    (e₁' := Iso.refl _) (e₂' := (pairLayerIso D (letter :: l)).symm ≪≫ (ρ_ _).symm)
    (C := compTensorRight _ _ (nest (letterValue D) l))
    (C' := compTensorRight _ _ (nest (letterValue D) l))
    (E := (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (Layers.single (.cons letter (.of (.pair l))))
      (.cons (.swap letter letter (letter :: l))
        (.single (.cons letter (.swap letter letter l))))).symm)
    (E' := (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (.nil _)
      (Layers.single (.of (.pair (letter :: l))))).symm)
    (p' := tensorHom₂ (Canon.SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj)
      (D.unit ≫ D.comul)).hom (𝟙 (𝟙 (nest (letterValue D) l))))
    (q' := (passPairCell D l).hom) ?_ ?_
  · rw [BicatSquare.changeSides_refl] at k
    exact k
  · change (_ ≫ tensorHom₂ _ _) = (_ ≫ _ ≫ _) ≫ _
    simp [compTensorRight, tensorHom₂, ← PrelaxFunctor.map₂_comp,
      Bicategory.unitors_equal]
  · exact passPairSides_eq (tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D l))
      (pairLayerIso D (letter :: l))
      (coevHeadSlide (D.unit ≫ D.comul) D.obj (nest (letterValue D) l))

end BordismPresentation.Push
