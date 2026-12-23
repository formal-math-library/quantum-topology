/-
A letter passes pants by its slide past them.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.LayerHeads
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairHeads
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerPassages
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.EvSquare

/-!
# The passage of pants

Read in front of a list, the naturality of the braiding of a letter at the pants is the slide of
the letter past the pants at the head.

## Main definitions

* `Push.pantsPassage`: the slide between the two paths.

## Main results

* `Canon.SymmetricMonoidalBicategoryData.isNatural_elbowSlide`: the naturality of the braiding
  read behind the bracketings.
* `Push.matches_pantsPassage`: the naturality of the braiding matches the slide.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace Canon

open CategoryTheory.Prod SymmetricMonoidalBicategoryData

/-- An inserted inverse slides past a factor in front of a further layer. -/
theorem BicatSquare.isNatural_layer_slide {B : Type u} [Bicategory.{w, v} B]
    {Q Q' Q₁ Q₂ R' R'' R₁ R : B} {l : Q ⟶ Q'} {l' : Q' ⟶ Q}
    (η : 𝟙 Q ≅ l ≫ l') (U : R' ≌ R'') {S : Q ⟶ R'} {P : Q' ⟶ R''} (β : P ≅ l' ≫ S ≫ U.hom)
    {F : R' ⟶ R₁} {G : Q ⟶ Q₁} {S₁ : Q₁ ⟶ R₁} (σ : S ≫ F ≅ G ≫ S₁) {lam : R₁ ⟶ R}
    {v : Q₁ ⟶ Q₂} {S₂ : Q₂ ⟶ R} (μ : BicatSquare v lam S₁ S₂) {H : Q' ⟶ Q₂}
    (γ : l' ≫ G ≫ v ≅ H) {E : BicatSquare l v G H}
    (hE : E.hom = 𝟙 _ ⊗≫ η.hom ▷ (G ≫ v) ⊗≫ l ◁ γ.hom) :
    BicatSquare.IsNatural (BicatSquare.comp E μ)
      (BicatSquare.comp
        (Iso.refl _ ≪⊗≫ whiskerRightIso η (S ≫ U.hom) ≪⊗≫ whiskerLeftIso l β.symm ≪⊗≫
          Iso.refl (l ≫ P) : BicatSquare l U.hom S P)
        (BicatSquare.equivalenceSquare U F lam))
      σ.inv
      (γ.inv ▷ S₂ ⊗≫ l' ◁ G ◁ μ.inv ⊗≫ l' ◁ σ.inv ▷ lam ⊗≫
        l' ◁ S ◁ U.unit.hom ▷ (F ≫ lam) ⊗≫ β.inv ▷ (U.inv ≫ F ≫ lam) ⊗≫
        𝟙 (P ≫ U.inv ≫ F ≫ lam)) := by
  simp only [BicatSquare.IsNatural]
  dsimp [BicatSquare.equivalenceSquare, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
    BicategoricalCoherence.iso]
  rw [hE]
  symm
  calc
    _ = 𝟙 _ ⊗≫ G ◁ μ.hom ⊗≫ η.hom ▷ ((G ≫ v) ≫ S₂) ⊗≫
          l ◁ (γ.hom ≫ γ.inv) ▷ S₂ ⊗≫ l ◁ l' ◁ G ◁ μ.inv ⊗≫ l ◁ l' ◁ σ.inv ▷ lam ⊗≫
          l ◁ l' ◁ S ◁ U.unit.hom ▷ (F ≫ lam) ⊗≫ l ◁ β.inv ▷ (U.inv ≫ F ≫ lam) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ G ◁ μ.hom ⊗≫ (η.hom ▷ (G ≫ v ≫ S₂) ≫ (l ≫ l') ◁ (G ◁ μ.inv ⊗≫ σ.inv ▷ lam ⊗≫
          S ◁ U.unit.hom ▷ (F ≫ lam))) ⊗≫ l ◁ β.inv ▷ (U.inv ≫ F ≫ lam) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ (μ.hom ≫ μ.inv) ⊗≫ σ.inv ▷ lam ⊗≫
          S ◁ U.unit.hom ▷ (F ≫ lam) ⊗≫ η.hom ▷ (S ≫ U.hom ≫ U.inv ≫ F ≫ lam) ⊗≫
          l ◁ β.inv ▷ (U.inv ≫ F ≫ lam) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A layer slides past an exchange: the slide of its head, read along the lifts. -/
theorem BicatSquare.layer_slide_reading {B : Type u} [Bicategory.{w, v} B]
    {Q' Q Q₁ R' R'' R₁ W : B} {ai : Q' ⟶ Q} {F₁ H₁ : Q ⟶ Q₁} {T : Q₁ ⟶ Q₁} {σ : Q₁ ⟶ R₁}
    {S : Q ⟶ R'} (U : R' ≌ R'') {F : R' ⟶ R₁} {G₀ g₁ L₁ : Q' ⟶ Q₁} {σ' : Q' ⟶ W}
    {s : W ⟶ R''} {Y : R'' ⟶ R₁} (e₁ : g₁ ≅ L₁ ≫ 𝟙 Q₁) (i : L₁ ≅ G₀) (c : ai ≫ F₁ ≅ G₀)
    (d : F₁ ≫ T ≅ H₁) (c' : ai ≫ H₁ ≅ g₁) (τ : T ≅ 𝟙 Q₁) (σe : S ≫ F ≅ F₁ ≫ σ)
    (β : σ' ≫ s ≅ ai ≫ S ≫ U.hom) (j : Y ≅ U.inv ≫ F) {r : H₁ ⟶ F₁} {z : g₁ ⟶ G₀}
    {k : U.inv ≫ F ≫ 𝟙 R₁ ⟶ Y ≫ 𝟙 R₁} (h₁ : e₁.hom ≫ (ρ_ L₁).hom ≫ i.hom = z)
    (h₂ : ai ◁ r ≫ c.hom = c'.hom ≫ z) (h₃ : F₁ ◁ τ.inv ≫ d.hom ≫ r = (ρ_ F₁).hom)
    (hk : k = U.inv ◁ (ρ_ F).hom ≫ j.inv ≫ (ρ_ Y).inv) :
    𝟙 (g₁ ≫ σ) ⊗≫ e₁.hom ▷ σ ⊗≫ i.hom ▷ σ ⊗≫ c.inv ▷ σ ⊗≫ ai ◁ σe.inv ⊗≫
        ai ◁ S ◁ U.unit.hom ▷ F ⊗≫ β.inv ▷ (U.inv ≫ F) ⊗≫ (σ' ≫ s) ◁ j.inv ⊗≫
        𝟙 (σ' ≫ s ≫ Y ≫ 𝟙 R₁) =
      𝟙 (g₁ ≫ σ) ⊗≫ c'.inv ▷ σ ⊗≫ ai ◁ d.inv ▷ σ ⊗≫ ai ◁ F₁ ◁ τ.hom ▷ σ ⊗≫
        ai ◁ σe.inv ▷ 𝟙 R₁ ⊗≫ ai ◁ S ◁ U.unit.hom ▷ (F ≫ 𝟙 R₁) ⊗≫
        β.inv ▷ (U.inv ≫ F ≫ 𝟙 R₁) ⊗≫ (σ' ≫ s) ◁ k ⊗≫ 𝟙 (σ' ≫ s ≫ Y ≫ 𝟙 R₁) := by
  have hz : e₁.hom ≫ (ρ_ L₁).hom ≫ i.hom ≫ c.inv = c'.inv ≫ ai ◁ r := by
    rw [← cancel_mono c.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h₁, h₂, Iso.inv_hom_id_assoc]
  have hr : r = d.inv ≫ F₁ ◁ τ.hom ≫ (ρ_ F₁).hom := by
    rw [← h₃, Iso.eq_inv_comp]
    simp
  rw [hk]
  calc
    _ = 𝟙 (g₁ ≫ σ) ⊗≫ (e₁.hom ≫ (ρ_ L₁).hom ≫ i.hom ≫ c.inv) ▷ σ ⊗≫ ai ◁ σe.inv ⊗≫
        ai ◁ S ◁ U.unit.hom ▷ F ⊗≫ β.inv ▷ (U.inv ≫ F) ⊗≫ (σ' ≫ s) ◁ j.inv ⊗≫
        𝟙 (σ' ≫ s ≫ Y ≫ 𝟙 R₁) := by bicategory
    _ = _ := by rw [hz, hr]; bicategory

namespace SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b c : M}

/-- The identity behind an exchange, with its tensored identity removed. -/
abbrev swapIdentitySquare (x c z : M) :
    BicatSquare (tensorHom (𝟙 x) (𝟙 (tensorObj c z))) (𝟙 (tensorObj c (tensorObj x z)))
      (swapHead x c z) (swapHead x c z) :=
  ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (tensorId x (tensorObj c z)).symm _

/-- The naturality of the braiding, read behind the bracketings and the identity. -/
theorem isNatural_elbowSlide (m : tensorObj a b ⟶ c) (x z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (BicatSquare.paste (associatorNatSecond x m z)
          (BicatSquare.tensor (BicatSquare.id (𝟙 x))
            (BicatSquare.equivalenceSquare (associator a b z) (tensorHom m (𝟙 z))
              (𝟙 (tensorObj c z)))))
        (BicatSquare.paste (swapHeadSquare x c z) (swapIdentitySquare x c z)))
      (BicatSquare.comp
        (BicatSquare.paste (swapHeadSquare x (tensorObj a b) z) (pairInsertSquare x a b z).symm)
        (BicatSquare.paste (associatorNatFirst m x z)
          (BicatSquare.equivalenceSquare (associator a b (tensorObj x z))
            (tensorHom m (𝟙 (tensorObj x z))) (𝟙 (tensorObj c (tensorObj x z))))))
      (BicatSquare.tensor (braidingNat (𝟙 x) m) (BicatSquare.id (𝟙 z))).hom
      ((comp₃TensorLeft x (associator a b z).inv (tensorHom m (𝟙 z))
            (𝟙 (tensorObj c z))).inv ▷ swapHead x c z ⊗≫
        tensorHom (𝟙 x) (associator a b z).inv ◁ tensorHom (𝟙 x) (tensorHom m (𝟙 z)) ◁
          (swapIdentitySquare x c z).inv ⊗≫
        tensorHom (𝟙 x) (associator a b z).inv ◁ (swapElbowSquare m x z).inv ▷
          𝟙 (tensorObj c (tensorObj x z)) ⊗≫
        tensorHom (𝟙 x) (associator a b z).inv ◁ swapHead x (tensorObj a b) z ◁
          (associator a b (tensorObj x z)).unit.hom ▷
            (tensorHom m (𝟙 (tensorObj x z)) ≫ 𝟙 (tensorObj c (tensorObj x z))) ⊗≫
        (blockExchange x a b z).inv ▷ ((associator a b (tensorObj x z)).inv ≫
          tensorHom m (𝟙 (tensorObj x z)) ≫ 𝟙 (tensorObj c (tensorObj x z))) ⊗≫
        𝟙 ((swapHead x a (tensorObj b z) ≫ tensorHom (𝟙 a) (swapHead x b z)) ≫
          (associator a b (tensorObj x z)).inv ≫
          tensorHom m (𝟙 (tensorObj x z)) ≫ 𝟙 (tensorObj c (tensorObj x z)))) := by
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste]
  refine (isNatural_swapElbowSquare m x z).paste ?_
  have h := BicatSquare.isNatural_layer_slide
    (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit
    (associator a b (tensorObj x z)) (blockExchange x a b z) (swapElbowSquare m x z)
    (swapIdentitySquare x c z)
    (comp₃TensorLeft x (associator a b z).inv (tensorHom m (𝟙 z)) (𝟙 (tensorObj c z)))
    (tensor_id_equivalenceSquare x (associator a b z) (tensorHom m (𝟙 z)) (𝟙 (tensorObj c z)))
  convert h using 1
  · ext
    unfold pairInsertSquare
    generalize blockExchange x a b z = β,
      (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit = η
    dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
    bicategory
  · simp [bicategoricalComp]

end SymmetricMonoidalBicategoryData

end Canon

namespace BordismPresentation.Push

open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorObj tensorHom tensorHom₂
  tensorIso tensorId associator associatorNatFirst associatorNatSecond associatorReadingIso
  chartReadingIso readingAfterIso readingBesideIso swapHead swapHeadSquare swapIdentitySquare)
open Canon.SymmetricMonoidalComputad (Word PathReading LayerReading)

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The head of the pants with the bracketing undone, before the layer. -/
abbrev pantsHeadReading (L : List PUnit.{u + 1}) :
    (associator D.obj D.obj (nest (letterValue D) L)).inv ≫
        tensorHom D.mul (𝟙 (nest (letterValue D) L)) ≫ circle.reading (letterValue D) L ≅
      headValue D (.tensor circle circle) circle D.mul L ≫ 𝟙 _ :=
  whiskerRightIso (pairReadingInvIso D L).symm _ ≪≫ (ρ_ _).symm

/-- Pants behind a letter read as the pants at the head tensored on the left. -/
theorem isCompatible_id_tensor_pants (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible
      (((PathReading.id (obj := letterValue D) (G := RibbonLayer)
        (layerHom := fun f => layerValue D f) circle).tensor (pantsReading D)).square L)
      (BicatSquare.changeSides (Iso.refl _)
        (tensorIso (Iso.refl _) (pantsHeadReading D L) ≪≫
          (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
            ((pantsReading D).path L)).symm)
        (BicatSquare.paste (associatorNatSecond D.obj D.mul (nest (letterValue D) L))
          (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
            (BicatSquare.equivalenceSquare (associator D.obj D.obj (nest (letterValue D) L))
              (tensorHom D.mul (𝟙 (nest (letterValue D) L)))
              (circle.reading (letterValue D) L)))))
      (chartReadingIso D.obj D.obj D.obj (nest (letterValue D) L))
      (readingAfterIso D.obj D.obj (nest (letterValue D) L)
        (circle.reading (letterValue D) L)) := by
  have h₁ := ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 D.obj))).tensor
    (isCompatible_headSquare_pair D circle D.mul L)).changeSides (Iso.refl _)
    (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
      ((pantsReading D).path L)).symm
  rw [BicatSquare.tensor_id_changeSides, Canon.SymmetricMonoidalBicategoryData.tensorIso_refl]
    at h₁
  erw [BicatSquare.changeSides_changeSides] at h₁
  rw [Iso.refl_trans] at h₁
  have h := (PathReading.isCompatible_id_tensor (pantsReading D) letter L).trans
    (h₁.pasteLeft (associatorNatSecond D.obj D.mul (nest (letterValue D) L)))
  have e' : ∀ {g' : tensorObj D.obj (nest (letterValue D) (letter :: letter :: L)) ⟶
      tensorObj D.obj (nest (letterValue D) (letter :: L))}
      (q : tensorHom (𝟙 D.obj) ((associator D.obj D.obj (nest (letterValue D) L)).inv ≫
        tensorHom D.mul (𝟙 (nest (letterValue D) L)) ≫ circle.reading (letterValue D) L) ≅ g'),
      BicatSquare.paste (associatorNatSecond D.obj D.mul (nest (letterValue D) L))
          (BicatSquare.changeSides (Iso.refl _) q
            (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
              (BicatSquare.equivalenceSquare (associator D.obj D.obj (nest (letterValue D) L))
                (tensorHom D.mul (𝟙 (nest (letterValue D) L)))
                (circle.reading (letterValue D) L)))) =
        BicatSquare.changeSides (Iso.refl _) q
          (BicatSquare.paste (associatorNatSecond D.obj D.mul (nest (letterValue D) L))
            (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
              (BicatSquare.equivalenceSquare (associator D.obj D.obj (nest (letterValue D) L))
                (tensorHom D.mul (𝟙 (nest (letterValue D) L)))
                (circle.reading (letterValue D) L)))) := fun q => by
    rw [← BicatSquare.paste_changeSides (q := Iso.refl _), BicatSquare.changeSides_refl]
  erw [e'] at h
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h <;>
    ext <;> simp [readingAfterIso, chartReadingIso, whiskerLeftIso,
      Canon.SymmetricMonoidalBicategoryData.tensorIso_refl] <;> rfl

/-- Pants in front of a letter read as the pants at the head in front of it. -/
theorem isCompatible_pants_tensor_id (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible
      (((pantsReading D).tensor (PathReading.id (obj := letterValue D) (G := RibbonLayer)
        (layerHom := fun f => layerValue D f) circle)).square L)
      (BicatSquare.changeSides (Iso.refl _) (pantsHeadReading D (letter :: L))
        (BicatSquare.paste (associatorNatFirst D.mul D.obj (nest (letterValue D) L))
          (BicatSquare.equivalenceSquare
            (associator D.obj D.obj (nest (letterValue D) (letter :: L)))
            (tensorHom D.mul (𝟙 (nest (letterValue D) (letter :: L))))
            (circle.reading (letterValue D) (letter :: L)))))
      (whiskerLeftIso _ (whiskerRightIso (tensorId (tensorObj D.obj D.obj) _) _ ≪≫ λ_ _ ≪≫
        associatorReadingIso D.obj D.obj (nest (letterValue D) (letter :: L))))
      (readingBesideIso D.obj D.obj (nest (letterValue D) L)
        (circle.reading (letterValue D) (letter :: L))) := by
  have h := (PathReading.isCompatible_tensor_id (pantsReading D) letter L).trans
    ((isCompatible_headSquare_pair D circle D.mul (letter :: L)).pasteLeft
      (associatorNatFirst D.mul D.obj (nest (letterValue D) L)))
  have ht := LayerReading.isNatural_tensorPathSquare_nil ((pantsReading D).square (letter :: L))
  change BicatSquare.IsNatural _ _ (𝟙 _) (𝟙 _) at ht
  rw [← ht.eq_of_id] at h
  have e' : BicatSquare.paste (associatorNatFirst D.mul D.obj (nest (letterValue D) L))
        (BicatSquare.changeSides (Iso.refl _) (pantsHeadReading D (letter :: L))
          (BicatSquare.equivalenceSquare
            (associator D.obj D.obj (nest (letterValue D) (letter :: L)))
            (tensorHom D.mul (𝟙 (nest (letterValue D) (letter :: L))))
            (circle.reading (letterValue D) (letter :: L)))) =
      BicatSquare.changeSides (Iso.refl _) (pantsHeadReading D (letter :: L))
        (BicatSquare.paste (associatorNatFirst D.mul D.obj (nest (letterValue D) L))
          (BicatSquare.equivalenceSquare
            (associator D.obj D.obj (nest (letterValue D) (letter :: L)))
            (tensorHom D.mul (𝟙 (nest (letterValue D) (letter :: L))))
            (circle.reading (letterValue D) (letter :: L)))) := by
    rw [← BicatSquare.paste_changeSides (q := Iso.refl _), BicatSquare.changeSides_refl]
  erw [e'] at h
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h <;>
    ext <;> simp [readingBesideIso, whiskerLeftIso] <;>
    dsimp only [Word.reading, Word.eval, letterValue, letter, nest, Word.flatten] <;>
    bicategory

/-- The exchange of two letters read behind the bracketing and the identity. -/
theorem isCompatible_swap_identity (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible
      ((Canon.SymmetricMonoidalComputad.braidReading (obj := letterValue D) (G := RibbonLayer)
        (layerHom := fun f => layerValue D f) circle circle).square L)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (swapHeadSquare D.obj D.obj (nest (letterValue D) L))
          (swapIdentitySquare D.obj D.obj (nest (letterValue D) L))))
      (readingAfterIso D.obj D.obj (nest (letterValue D) L) (circle.reading (letterValue D) L))
      (readingBesideIso D.obj D.obj (nest (letterValue D) L)
        (circle.reading (letterValue D) (letter :: L))) := by
  change BicatSquare.IsCompatible ((PathReading.swap letter letter).square L) _ _ _
  simp only [BicatSquare.IsCompatible, PathReading.swap, swapIdentitySquare, readingAfterIso,
    readingBesideIso, associatorReadingIso]
  dsimp [whiskerLeftIso, whiskerRightIso]
  dsimp only [nest, letterValue, letter]
  generalize swapHeadSquare D.obj D.obj (nest (fun _ => D.obj) L) = σ
  generalize tensorId D.obj (tensorObj D.obj (nest (fun _ => D.obj) L)) = T
  bicategory

/-- The slide of a letter past the pants, between the two paths. -/
def pantsPassage (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.cons letter (.of (.pants L))) (.cons (.swap letter letter L) (.nil _))) ≅
      pathValue D (.cons (.swap letter letter (letter :: L))
        (.cons (.cons letter (.swap letter letter L))
          (.cons (.of (.pants (letter :: L))) (.nil _)))) :=
  whiskerLeftIso _ (ρ_ _) ≪≫
    whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)) _ ≪≫
    (Forest.pantsSlide D.mul (nest (letterValue D) L)).symm ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _
      (whiskerLeftIso _ ((pantsLayerIso D (letter :: L)).symm ≪≫ (ρ_ _).symm))

/-- The layer of the pants is the head of the pants, with the bracketing undone. -/
theorem pantsLayerIso_eq (L : List PUnit.{u + 1}) :
    pantsLayerIso D L = whiskerRightIso (pairReadingInvIso D L) _ ≪≫ whiskerLeftIso _ (ρ_ _) :=
  rfl

open Canon.HomFunctor (tensorHom₂_comp compTensorLeft_natural_right)
open Canon.SymmetricMonoidalBicategoryData (compTensorLeft compTensorRight compTensorLeft_comp_id
  comp₃TensorLeft swapPair swapPairSquare swapElbowSquare blockExchange)

/-- A cell into a lifted 1-cell with a final identity, the identity removed. -/
theorem lift_rightUnitor {M : Type*} [Bicategory M] [Canon.SymmetricMonoidalBicategory M] (x : M)
    {p q : M} (f : p ⟶ q) {g e : p ⟶ q} (η : g ⟶ f ≫ 𝟙 q) (θ : f ⟶ e) :
    (tensorHom₂ (𝟙 (𝟙 x)) η ≫
        (whiskerLeftIso _ (tensorId x q).symm ≪≫ compTensorLeft x f (𝟙 q)).inv) ≫
      (ρ_ (tensorHom (𝟙 x) f)).hom ≫ tensorHom₂ (𝟙 (𝟙 x)) θ =
      tensorHom₂ (𝟙 (𝟙 x)) (η ≫ (ρ_ f).hom ≫ θ) := by
  have k : (whiskerLeftIso _ (tensorId x q).symm ≪≫ compTensorLeft x f (𝟙 q)).inv ≫
      (ρ_ (tensorHom (𝟙 x) f)).hom = tensorHom₂ (𝟙 (𝟙 x)) (ρ_ f).hom := by
    rw [Iso.inv_comp_eq, ← compTensorLeft_comp_id x f]
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [Category.assoc, reassoc_of% k, ← tensorHom₂_comp, ← tensorHom₂_comp]
  simp

/-- The head of the pants behind a letter, read from the layer. -/
theorem pantsHeadReading_lift (L : List PUnit.{u + 1}) :
    (tensorIso (Iso.refl (𝟙 D.obj)) (pantsHeadReading D L) ≪≫
        (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
          ((pantsReading D).path L)).symm).hom ≫
        (ρ_ (tensorHom (𝟙 D.obj) (layerValue D (.pants L)))).hom ≫
          tensorHom₂ (𝟙 (𝟙 D.obj)) (pantsLayerIso D L).hom =
      tensorHom₂ (𝟙 (𝟙 D.obj)) ((associator D.obj D.obj (nest (letterValue D) L)).inv ◁
        (ρ_ (tensorHom D.mul (𝟙 (nest (letterValue D) L)))).hom) := by
  refine (lift_rightUnitor D.obj (layerValue D (.pants L)) (pantsHeadReading D L).hom
    (pantsLayerIso D L).hom).trans ?_
  refine congrArg (fun z => tensorHom₂ (𝟙 (𝟙 D.obj)) z) ?_
  rw [pantsLayerIso_eq]
  dsimp [pantsHeadReading, whiskerLeftIso, whiskerRightIso]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact inv_hom_whiskerRight_assoc (pairReadingInvIso D L) _ _

/-- The slide between the paths, read from the heads. -/
theorem pantsPassage_reading (L : List PUnit.{u + 1}) :
    ((whiskerRightIso
          (tensorIso (Iso.refl (𝟙 D.obj)) (pantsHeadReading D L) ≪≫
            (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
              ((pantsReading D).path L)).symm)
          (swapHead D.obj D.obj (nest (letterValue D) L)) ≪≫
        whiskerLeftIso _ (ρ_ (swapHead D.obj D.obj (nest (letterValue D) L))).symm ≪≫
        (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
          ((pantsReading D).path L |>.lift letter)
          (.cons (.swap letter letter L) (.nil _))).symm).hom ≫
      (pantsPassage D L).hom) =
    ((comp₃TensorLeft D.obj (associator D.obj D.obj (nest (letterValue D) L)).inv
          (tensorHom D.mul (𝟙 (nest (letterValue D) L)))
          (𝟙 (tensorObj D.obj (nest (letterValue D) L)))).inv ▷
          swapHead D.obj D.obj (nest (letterValue D) L) ⊗≫
        tensorHom (𝟙 D.obj) (associator D.obj D.obj (nest (letterValue D) L)).inv ◁
          tensorHom (𝟙 D.obj) (tensorHom D.mul (𝟙 (nest (letterValue D) L))) ◁
            (swapIdentitySquare D.obj D.obj (nest (letterValue D) L)).inv ⊗≫
        tensorHom (𝟙 D.obj) (associator D.obj D.obj (nest (letterValue D) L)).inv ◁
          (swapElbowSquare D.mul D.obj (nest (letterValue D) L)).inv ▷
            𝟙 (tensorObj D.obj (tensorObj D.obj (nest (letterValue D) L))) ⊗≫
        tensorHom (𝟙 D.obj) (associator D.obj D.obj (nest (letterValue D) L)).inv ◁
          swapHead D.obj (tensorObj D.obj D.obj) (nest (letterValue D) L) ◁
            (associator D.obj D.obj (tensorObj D.obj (nest (letterValue D) L))).unit.hom ▷
              (tensorHom D.mul (𝟙 (tensorObj D.obj (nest (letterValue D) L))) ≫
                𝟙 (tensorObj D.obj (tensorObj D.obj (nest (letterValue D) L)))) ⊗≫
        (blockExchange D.obj D.obj D.obj (nest (letterValue D) L)).inv ▷
          ((associator D.obj D.obj (tensorObj D.obj (nest (letterValue D) L))).inv ≫
            tensorHom D.mul (𝟙 (tensorObj D.obj (nest (letterValue D) L))) ≫
              𝟙 (tensorObj D.obj (tensorObj D.obj (nest (letterValue D) L)))) ⊗≫
        𝟙 ((swapHead D.obj D.obj (tensorObj D.obj (nest (letterValue D) L)) ≫
            tensorHom (𝟙 D.obj) (swapHead D.obj D.obj (nest (letterValue D) L))) ≫
          (associator D.obj D.obj (tensorObj D.obj (nest (letterValue D) L))).inv ≫
            tensorHom D.mul (𝟙 (tensorObj D.obj (nest (letterValue D) L))) ≫
              𝟙 (tensorObj D.obj (tensorObj D.obj (nest (letterValue D) L))))) ≫
      (whiskerRightIso
          (whiskerLeftIso (swapHead D.obj D.obj (tensorObj D.obj (nest (letterValue D) L)))
            (ρ_ (tensorHom (𝟙 D.obj) (swapHead D.obj D.obj (nest (letterValue D) L)))).symm)
          _ ≪≫
        whiskerLeftIso _ (pantsHeadReading D (letter :: L)) ≪≫
        (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
          (.cons (.swap letter letter (letter :: L))
            (.cons (.cons letter (.swap letter letter L)) (.nil _)))
          ((pantsReading D).path (letter :: L))).symm).hom := by
  have h₁ := pantsHeadReading_lift D L
  have h₂ := compTensorLeft_natural_right D.obj
    (associator D.obj D.obj (nest (letterValue D) L)).inv
    (ρ_ (tensorHom D.mul (𝟙 (nest (letterValue D) L)))).hom
  have h₃ := compTensorLeft_comp_id D.obj (tensorHom D.mul (𝟙 (nest (letterValue D) L)))
  have hk : (pantsHeadReading D (letter :: L)).hom =
      (associator D.obj D.obj (nest (letterValue D) (letter :: L))).inv ◁ (ρ_ _).hom ≫
        (pantsLayerIso D (letter :: L)).inv ≫ (ρ_ _).inv := by
    rw [pantsLayerIso_eq]
    simp
  simp only [pantsPassage, Forest.pantsSlide, comp₃TensorLeft, swapPairSquare,
    swapIdentitySquare]
  dsimp only [Word.reading] at h₁ h₂ h₃ hk ⊢
  generalize tensorIso (Iso.refl (𝟙 D.obj)) (pantsHeadReading D L) ≪≫
      (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
        ((pantsReading D).path L)).symm = e₁ at h₁ ⊢
  change _ ≫ _ ≫ (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)).hom = _ at h₁
  generalize tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L) = i,
    compTensorLeft D.obj (associator D.obj D.obj (nest (letterValue D) L)).inv
      (tensorHom D.mul (𝟙 (nest (letterValue D) L))) = c,
    compTensorLeft D.obj (tensorHom D.mul (𝟙 (nest (letterValue D) L)))
      (𝟙 (tensorObj D.obj (nest (letterValue D) L))) = d,
    compTensorLeft D.obj (associator D.obj D.obj (nest (letterValue D) L)).inv
      (tensorHom D.mul (𝟙 (nest (letterValue D) L)) ≫
        𝟙 (tensorObj D.obj (nest (letterValue D) L))) = c',
    tensorId D.obj (tensorObj D.obj (nest (letterValue D) L)) = τ,
    swapElbowSquare D.mul D.obj (nest (letterValue D) L) = σe,
    blockExchange D.obj D.obj D.obj (nest (letterValue D) L) = β,
    pantsLayerIso D (letter :: L) = j, pantsHeadReading D (letter :: L) = k
    at h₁ h₂ h₃ hk ⊢
  have key := BicatSquare.layer_slide_reading (associator D.obj D.obj _) e₁ i c d c' τ σe β j
    h₁ h₂ h₃ hk
  dsimp only [pantsReading, Layers.lift, Layers.append, Layers.evalAppend, Layers.eval,
    Layer.eval, nest, letterValue, letter, Forest.pantsHead, Word.reading] at key ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
    bicategoricalIsoComp, BicategoricalCoherence.iso] at key ⊢
  dsimp only [whiskerRightIso, whiskerLeftIso, swapPair] at key ⊢
  calc _ = _ := by bicategory
    _ = _ := key
    _ = _ := by bicategory

variable {D}

/-- The naturality of the braiding of a letter at the pants matches the slide past the pants. -/
theorem matches_pantsPassage (h : D.RigidityLaw) (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches
      (f := .comp (.tensor (.id circle) (.of GeneratorHom.pants)) (.braiding circle circle))
      (g := .comp (.braiding circle (.tensor circle circle))
        (.tensor (.of GeneratorHom.pants) (.id circle)))
      (Canon.SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) D.mul).hom L
      (pantsPassage D L).hom := by
  change BicatSquare.IsNatural
    ((((PathReading.id (obj := letterValue D) (G := RibbonLayer)
      (layerHom := fun f => layerValue D f) circle).tensor (pantsReading D)).comp
        (Canon.SymmetricMonoidalComputad.braidReading circle circle)).square L)
    (((Canon.SymmetricMonoidalComputad.braidReading (obj := letterValue D) (G := RibbonLayer)
      (layerHom := fun f => layerValue D f) circle (.tensor circle circle)).comp
        ((pantsReading D).tensor (PathReading.id circle))).square L) _ _
  have hS := ((isCompatible_id_tensor_pants D L).comp
    (isCompatible_swap_identity D L)).changeSides
      (Canon.SymmetricMonoidalBicategoryData.compTensorRight _ _ _)
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
        ((pantsReading D).path L |>.lift letter) (.cons (.swap letter letter L) (.nil _))).symm
  have hT := ((PathReading.isCompatible_braidReading_pair (obj := letterValue D)
    (G := RibbonLayer) (layerHom := fun f => layerValue D f) letter letter letter L).comp
    (isCompatible_pants_tensor_id D L)).changeSides
      (Canon.SymmetricMonoidalBicategoryData.compTensorRight _ _ _)
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
        (.cons (.swap letter letter (letter :: L))
          (.cons (.cons letter (.swap letter letter L)) (.nil _)))
        ((pantsReading D).path (letter :: L))).symm
  refine BicatSquare.IsNatural.congr hS.symm hT.symm ?_
  refine BicatSquare.IsNatural.comp_changeSides_left
    (Canon.SymmetricMonoidalBicategoryData.isNatural_elbowSlide D.mul D.obj
      (nest (letterValue D) L)) ?_ ?_
  · change (_ ≫ tensorHom₂ _ _) = (_ ≫ _ ≫ _) ≫ _
    simp [Canon.SymmetricMonoidalBicategoryData.compTensorRight, tensorHom₂,
      ← PrelaxFunctor.map₂_comp, unitors_equal]
  · exact pantsPassage_reading D L

end BordismPresentation.Push
