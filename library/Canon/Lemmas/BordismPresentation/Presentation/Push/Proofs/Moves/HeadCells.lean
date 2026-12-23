/-
The twist, births, deaths, joins and splits at the head of a nested product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Paragraphs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps.Heads
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.LayerHeads

/-!
# Twists, caps and cups at the head

The twist `θ`, the cells `ν`, `ν†` of a cup followed by a cap and the cells `μ`, `μ†` of a cap
followed by a cup are read at the head of a nested product as the twist of the first factor and as
cells of the layers, through the composites of the two heads.  A class of cells of paths with
these members matches the paragraphs of these generators.

## Main definitions

* `Push.twistHead`, `Push.nuHead`, `Push.nuDaggerHead`, `Push.muHead`, `Push.muDaggerHead`.

## Main results

* `Push.isMatchedParagraph_theta` and its analogues for `θ⁻¹`, `ν`, `ν†`, `μ`, `μ†`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorId tensorHom tensorHom₂
  tensorIso compTensorRight)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading)

noncomputable section

namespace BordismPresentation.Push

section Equivalence

variable {B : Type*} [Bicategory B] {a n : B} (e : a ≌ n)

/-- The unit of an equivalence in front of it is the inverse counit behind it. -/
theorem unit_whiskerRight_hom :
    e.unit.hom ▷ e.hom = (λ_ e.hom).hom ≫ (ρ_ e.hom).inv ≫ e.hom ◁ e.counit.inv ≫
      (α_ e.hom e.inv e.hom).inv := by
  have tri := e.left_triangle_hom
  simp only [leftZigzag] at tri
  calc _ = 𝟙 _ ⊗≫ e.unit.hom ▷ e.hom ⊗≫ e.hom ◁ (e.counit.hom ≫ e.counit.inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (e.unit.hom ▷ e.hom ⊗≫ e.hom ◁ e.counit.hom) ⊗≫ e.hom ◁ e.counit.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory

/-- The inverse unit of an equivalence in front of it is the counit behind it. -/
theorem unit_inv_whiskerRight_hom :
    e.unit.inv ▷ e.hom = (α_ e.hom e.inv e.hom).hom ≫ e.hom ◁ e.counit.hom ≫
      (ρ_ e.hom).hom ≫ (λ_ e.hom).inv := by
  have tri := e.left_triangle_hom
  simp only [leftZigzag] at tri
  calc _ = 𝟙 _ ⊗≫ e.unit.inv ▷ e.hom ⊗≫ ((λ_ e.hom).hom ≫ (ρ_ e.hom).inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (e.unit.inv ≫ e.unit.hom) ▷ e.hom ⊗≫ e.hom ◁ e.counit.hom ⊗≫ 𝟙 _ := by
        rw [← tri]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A cell from the identity conjugated by an equivalence, read in front of it. -/
theorem whiskerLeft_conjugateUnit {g : a ⟶ a} (x : 𝟙 a ⟶ g) :
    e.hom ◁ (e.counit.inv ⊗≫ e.inv ◁ x ▷ e.hom ⊗≫ 𝟙 (e.inv ≫ g ≫ e.hom)) =
      𝟙 _ ⊗≫ x ▷ e.hom ⊗≫ e.unit.hom ▷ (g ≫ e.hom) ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ ((λ_ e.hom).hom ≫ (ρ_ e.hom).inv ≫ e.hom ◁ e.counit.inv ≫
          (α_ e.hom e.inv e.hom).inv) ⊗≫
        (e.hom ≫ e.inv) ◁ x ▷ e.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (e.unit.hom ▷ 𝟙 a ≫ (e.hom ≫ e.inv) ◁ x) ▷ e.hom ⊗≫ 𝟙 _ := by
        rw [← unit_whiskerRight_hom]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A cell to the identity conjugated by an equivalence, read in front of it. -/
theorem whiskerLeft_conjugateCounit {g : a ⟶ a} (x : g ⟶ 𝟙 a) :
    e.hom ◁ (𝟙 (e.inv ≫ g ≫ e.hom) ⊗≫ e.inv ◁ x ▷ e.hom ⊗≫ e.counit.hom) =
      𝟙 _ ⊗≫ e.unit.inv ▷ (g ≫ e.hom) ⊗≫ x ▷ e.hom ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (e.hom ≫ e.inv) ◁ x ▷ e.hom ⊗≫
        ((α_ e.hom e.inv e.hom).hom ≫ e.hom ◁ e.counit.hom ≫ (ρ_ e.hom).hom ≫
          (λ_ e.hom).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((e.hom ≫ e.inv) ◁ x ≫ e.unit.inv ▷ 𝟙 a) ▷ e.hom ⊗≫ 𝟙 _ := by
        rw [← unit_inv_whiskerRight_hom]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Equivalence

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The value of a generating 2-morphism is that of its datum, up to the normalisation. -/
theorem heq_hom₂_gen {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (e : RibbonGen₂ f g) :
    HEq ((interpretation D).hom₂ (.gen e))
      (N.normCell (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom D)
        (dataHom₂ D e)) :=
  (exists_cellValue D e).choose_spec

/-- Between sentences which are their own normal forms a cell is its normalisation. -/
theorem heq_normCell {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b}
    (x : N.evalSentence (fun _ => D.obj) (dataHom D) f ⟶
      N.evalSentence (fun _ => D.obj) (dataHom D) g)
    (ef : N.normHom (fun _ => D.obj) (dataHom D) f = N.evalSentence (fun _ => D.obj) (dataHom D) f)
    (eg : N.normHom (fun _ => D.obj) (dataHom D) g = N.evalSentence (fun _ => D.obj) (dataHom D) g)
    (hf : HEq (N.normIso (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom D) f).inv
      (𝟙 (N.evalSentence (fun _ => D.obj) (dataHom D) f)))
    (hg : HEq (N.normIso (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom D) g).hom
      (𝟙 (N.evalSentence (fun _ => D.obj) (dataHom D) g))) :
    HEq (N.normCell (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom D) x) x := by
  revert hf hg
  unfold SymMonBicat.normCell
  generalize
    (N.normIso (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom D) f).inv = i
  generalize
    (N.normIso (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom D) g).hom = j
  revert i j
  rw [ef, eg]
  intro i j hf hg
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  simp

/-- Two layers are their two head composites. -/
def twoLayers {L L' L'' : List PUnit.{u + 1}} (f : RibbonLayer L L') (g : RibbonLayer L' L'')
    {F : nest (letterValue D) L ⟶ nest (letterValue D) L'}
    {G : nest (letterValue D) L' ⟶ nest (letterValue D) L''}
    (i : layerValue D f ≅ F) (j : layerValue D g ≅ G) :
    pathValue D (.cons (.of f) (.cons (.of g) (.nil _))) ≅ F ≫ G :=
  whiskerLeftIso _ (ρ_ _) ≪≫ whiskerRightIso i _ ≪≫ whiskerLeftIso F j

/-- The twist of the first factor. -/
def twistHead (L : List PUnit.{u + 1}) :
    pathValue D (.nil (letter :: L)) ≅ pathValue D (.nil (letter :: L)) :=
  (tensorId _ _).symm ≪≫ tensorIso D.twist (Iso.refl _) ≪≫ tensorId _ _

/-- A cap followed by a cup disappears by `μ`. -/
def muHead (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.of (.cap L)) (.cons (.of (.cup L)) (.nil _))) ⟶
      pathValue D (.nil (letter :: L)) :=
  (twoLayers D _ _ (capLayerIso D L) (cupLayerIso D L)).hom ≫
    (Forest.capCup D.unit D.counit _).hom ≫ tensorHom₂ D.mu (𝟙 _) ≫ (tensorId _ _).hom

/-- A cap followed by a cup appears by `μ†`. -/
def muDaggerHead (L : List PUnit.{u + 1}) :
    pathValue D (.nil (letter :: L)) ⟶
      pathValue D (.cons (.of (.cap L)) (.cons (.of (.cup L)) (.nil _))) :=
  (tensorId _ _).inv ≫ tensorHom₂ D.muDagger (𝟙 _) ≫ (Forest.capCup D.unit D.counit _).inv ≫
    (twoLayers D _ _ (capLayerIso D L) (cupLayerIso D L)).inv

/-- A cup followed by a cap appears by `ν`. -/
def nuHead (L : List PUnit.{u + 1}) :
    pathValue D (.nil L) ⟶ pathValue D (.cons (.of (.cup L)) (.cons (.of (.cap L)) (.nil _))) :=
  (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).counit.inv ⊗≫
    (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).inv ◁
      ((tensorId Canon.SymmetricMonoidalBicategoryData.unit (nest (letterValue D) L)).inv ≫
        tensorHom₂ D.nu (𝟙 _)) ▷
        (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).hom ⊗≫
    ((Forest.cupCap D.unit D.counit (nest (letterValue D) L)).inv ≫
      (twoLayers D _ _ (cupLayerIso D L) (capLayerIso D L)).inv)

/-- A cup followed by a cap disappears by `ν†`. -/
def nuDaggerHead (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.of (.cup L)) (.cons (.of (.cap L)) (.nil _))) ⟶ pathValue D (.nil L) :=
  ((twoLayers D _ _ (cupLayerIso D L) (capLayerIso D L)).hom ≫
      (Forest.cupCap D.unit D.counit (nest (letterValue D) L)).hom) ⊗≫
    (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).inv ◁
      (tensorHom₂ D.nuDagger (𝟙 _) ≫
        (tensorId Canon.SymmetricMonoidalBicategoryData.unit (nest (letterValue D) L)).hom) ▷
        (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).hom ⊗≫
    (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).counit.hom

variable {D} (h : D.RigidityLaw)

/-- The twist matches the twist of the first factor. -/
theorem matches_twistHead (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches (f := .id circle) (g := .id circle) D.twist.hom L
      (twistHead D L).hom := by
  change BicatSquare.IsNatural
    (BicatSquare.changeSides (tensorId D.obj (nest (letterValue D) L)).symm (Iso.refl _)
      (BicatSquare.idSides (𝟙 _)))
    (BicatSquare.changeSides (tensorId D.obj (nest (letterValue D) L)).symm (Iso.refl _)
      (BicatSquare.idSides (𝟙 _))) _ _
  simp only [BicatSquare.IsNatural, twistHead]
  simp

/-- `μ` matches its cell at the head. -/
theorem matches_muHead (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches (f := .comp (.of .cap) (.of .cup)) (g := .id circle) D.mu L
      (muHead D L) := by
  change BicatSquare.IsNatural
    (BicatSquare.changeSides (compTensorRight D.counit D.unit _)
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (.cons (.of (.cap L)) (.nil _))
        (.cons (.of (.cup L)) (.nil _))).symm
      (BicatSquare.comp (headSquare D circle .unit D.counit L)
        (headSquare D .unit circle D.unit L)))
    (BicatSquare.changeSides (tensorId D.obj (nest (letterValue D) L)).symm (Iso.refl _)
      (BicatSquare.idSides (𝟙 _))) _ _
  simp only [BicatSquare.IsNatural, muHead, twoLayers, Forest.capCup]
  generalize compTensorRight D.counit D.unit (nest (letterValue D) L) = C
  generalize tensorId D.obj (nest (letterValue D) L) = T
  generalize tensorHom₂ D.mu (𝟙 (𝟙 (nest (letterValue D) L))) = p
  simp only [headSquare, capLayerIso, cupLayerIso, Layers.evalAppend]
  dsimp [whiskerLeftIso, whiskerRightIso, Word.readingInverse, Canon.WeakInverse.ofEquivalence]
  dsimp only [Word.reading, Word.readingInv, Word.flatten, Word.eval, layerValue, headValue,
    Forest.capHead, Forest.cupHead, nest, letterValue, letter, Layers.eval, Layer.eval]
  generalize
    (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).unit = U
  symm
  calc _ = 𝟙 _ ⊗≫ C.inv ⊗≫
        tensorHom D.counit (𝟙 _) ◁ (U.hom ≫ U.inv) ▷ tensorHom D.unit (𝟙 _) ⊗≫
        (C.hom ≫ p ≫ T.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (C.inv ≫ C.hom) ⊗≫ p ≫ T.hom ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- `μ†` matches its cell at the head. -/
theorem matches_muDaggerHead (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches (f := .id circle) (g := .comp (.of .cap) (.of .cup)) D.muDagger L
      (muDaggerHead D L) := by
  change BicatSquare.IsNatural
    (BicatSquare.changeSides (tensorId D.obj (nest (letterValue D) L)).symm (Iso.refl _)
      (BicatSquare.idSides (𝟙 _)))
    (BicatSquare.changeSides (compTensorRight D.counit D.unit _)
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (.cons (.of (.cap L)) (.nil _))
        (.cons (.of (.cup L)) (.nil _))).symm
      (BicatSquare.comp (headSquare D circle .unit D.counit L)
        (headSquare D .unit circle D.unit L))) _ _
  simp only [BicatSquare.IsNatural, muDaggerHead, twoLayers, Forest.capCup]
  generalize compTensorRight D.counit D.unit (nest (letterValue D) L) = C
  generalize tensorId D.obj (nest (letterValue D) L) = T
  generalize tensorHom₂ D.muDagger (𝟙 (𝟙 (nest (letterValue D) L))) = p
  simp only [headSquare, capLayerIso, cupLayerIso, Layers.evalAppend]
  dsimp [whiskerLeftIso, whiskerRightIso, Word.readingInverse, Canon.WeakInverse.ofEquivalence]
  dsimp only [Word.reading, Word.readingInv, Word.flatten, Word.eval, layerValue, headValue,
    Forest.capHead, Forest.cupHead, nest, letterValue, letter, Layers.eval, Layer.eval]
  generalize
    (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).unit = U
  calc _ = 𝟙 _ ⊗≫ (p ≫ C.inv) ⊗≫
        tensorHom D.counit (𝟙 _) ◁ U.hom ▷ tensorHom D.unit (𝟙 _) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (T.hom ≫ T.inv) ⊗≫ (p ≫ C.inv) ⊗≫
        tensorHom D.counit (𝟙 _) ◁ U.hom ▷ tensorHom D.unit (𝟙 _) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by bicategory

/-- `ν` matches its cell at the head. -/
theorem matches_nuHead (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches (f := .id .unit) (g := .comp (.of .cup) (.of .cap)) D.nu L
      (nuHead D L) := by
  let e := Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)
  change BicatSquare.IsNatural
    (BicatSquare.changeSides
      (tensorId Canon.SymmetricMonoidalBicategoryData.unit (nest (letterValue D) L)).symm
      (Iso.refl _) (BicatSquare.idSides e.hom))
    (BicatSquare.changeSides (compTensorRight D.unit D.counit _)
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (.cons (.of (.cup L)) (.nil _))
        (.cons (.of (.cap L)) (.nil _))).symm
      (BicatSquare.comp (headSquare D .unit circle D.unit L)
        (headSquare D circle .unit D.counit L))) _ _
  simp only [BicatSquare.IsNatural, nuHead, twoLayers, Forest.cupCap]
  generalize compTensorRight D.unit D.counit (nest (letterValue D) L) = C
  generalize tensorId Canon.SymmetricMonoidalBicategoryData.unit (nest (letterValue D) L) = T
  generalize tensorHom₂ D.nu (𝟙 (𝟙 (nest (letterValue D) L))) = p
  simp only [headSquare, capLayerIso, cupLayerIso, Layers.evalAppend]
  dsimp [whiskerLeftIso, whiskerRightIso, Word.readingInverse, Canon.WeakInverse.ofEquivalence]
  dsimp only [Word.reading, Word.readingInv, Word.flatten, Word.eval, layerValue, headValue,
    Forest.capHead, Forest.cupHead, nest, letterValue, letter, Layers.eval, Layer.eval]
  symm
  calc _ = 𝟙 _ ⊗≫ T.hom ▷ e.hom ⊗≫
        e.hom ◁ (e.counit.inv ⊗≫ e.inv ◁ (T.inv ≫ p ≫ C.inv) ▷ e.hom ⊗≫
          𝟙 (e.inv ≫ (tensorHom D.unit (𝟙 (nest (letterValue D) L)) ≫
            tensorHom D.counit (𝟙 (nest (letterValue D) L))) ≫ e.hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((T.hom ≫ T.inv) ≫ p ≫ C.inv) ▷ e.hom ⊗≫
        e.unit.hom ▷ ((tensorHom D.unit (𝟙 (nest (letterValue D) L)) ≫
          tensorHom D.counit (𝟙 (nest (letterValue D) L))) ≫ e.hom) ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_conjugateUnit]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- `ν†` matches its cell at the head. -/
theorem matches_nuDaggerHead (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches (f := .comp (.of .cup) (.of .cap)) (g := .id .unit) D.nuDagger L
      (nuDaggerHead D L) := by
  let e := Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)
  change BicatSquare.IsNatural
    (BicatSquare.changeSides (compTensorRight D.unit D.counit _)
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (.cons (.of (.cup L)) (.nil _))
        (.cons (.of (.cap L)) (.nil _))).symm
      (BicatSquare.comp (headSquare D .unit circle D.unit L)
        (headSquare D circle .unit D.counit L)))
    (BicatSquare.changeSides
      (tensorId Canon.SymmetricMonoidalBicategoryData.unit (nest (letterValue D) L)).symm
      (Iso.refl _) (BicatSquare.idSides e.hom)) _ _
  simp only [BicatSquare.IsNatural, nuDaggerHead, twoLayers, Forest.cupCap]
  generalize compTensorRight D.unit D.counit (nest (letterValue D) L) = C
  generalize tensorId Canon.SymmetricMonoidalBicategoryData.unit (nest (letterValue D) L) = T
  generalize tensorHom₂ D.nuDagger (𝟙 (𝟙 (nest (letterValue D) L))) = p
  simp only [headSquare, capLayerIso, cupLayerIso, Layers.evalAppend]
  dsimp [whiskerLeftIso, whiskerRightIso, Word.readingInverse, Canon.WeakInverse.ofEquivalence]
  dsimp only [Word.reading, Word.readingInv, Word.flatten, Word.eval, layerValue, headValue,
    Forest.capHead, Forest.cupHead, nest, letterValue, letter, Layers.eval, Layer.eval]
  symm
  calc _ = 𝟙 _ ⊗≫ C.inv ▷ e.hom ⊗≫
        e.unit.hom ▷ ((tensorHom D.unit (𝟙 (nest (letterValue D) L)) ≫
          tensorHom D.counit (𝟙 (nest (letterValue D) L))) ≫ e.hom) ⊗≫
        e.hom ◁ (𝟙 (e.inv ≫ (tensorHom D.unit (𝟙 (nest (letterValue D) L)) ≫
            tensorHom D.counit (𝟙 (nest (letterValue D) L))) ≫ e.hom) ⊗≫
          e.inv ◁ (C.hom ≫ p ≫ T.hom) ▷ e.hom ⊗≫ e.counit.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ C.inv ▷ e.hom ⊗≫
        (e.unit.hom ≫ e.unit.inv) ▷ ((tensorHom D.unit (𝟙 (nest (letterValue D) L)) ≫
          tensorHom D.counit (𝟙 (nest (letterValue D) L))) ≫ e.hom) ⊗≫
        (C.hom ≫ p ≫ T.hom) ▷ e.hom ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_conjugateCounit]; bicategory
    _ = 𝟙 _ ⊗≫ (C.inv ≫ C.hom) ▷ e.hom ⊗≫ (p ≫ T.hom) ▷ e.hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {Q : CellClass.{w, v, u₁, u} D} {h}

/-- The twist is matched by the twist of the first factor. -/
theorem isMatchedParagraph_theta (hQ : ∀ L, Q (twistHead D L).hom) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.theta) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.theta)) L _
  rw [eq_of_heq ((heq_hom₂_gen D _).trans (heq_normCell D _ rfl rfl HEq.rfl HEq.rfl))]
  exact matches_twistHead h L

/-- The inverse twist is matched by the inverse twist of the first factor. -/
theorem isMatchedParagraph_thetaInv (hQ : ∀ L, Q (twistHead D L).inv) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.thetaInv) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.thetaInv)) L _
  rw [eq_of_heq ((heq_hom₂_gen D _).trans (heq_normCell D _ rfl rfl HEq.rfl HEq.rfl))]
  exact (matches_twistHead h L).inv

/-- `μ` is matched by its cell at the head. -/
theorem isMatchedParagraph_mu (hQ : ∀ L, Q (muHead D L)) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.mu) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.mu)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.mu).trans (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    HEq.rfl))
  exact e ▸ matches_muHead h L

/-- `μ†` is matched by its cell at the head. -/
theorem isMatchedParagraph_muDagger (hQ : ∀ L, Q (muDaggerHead D L)) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.muDagger) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.muDagger)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.muDagger).trans (heq_normCell D _ rfl rfl
    HEq.rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  exact e ▸ matches_muDaggerHead h L

/-- `ν` is matched by its cell at the head. -/
theorem isMatchedParagraph_nu (hQ : ∀ L, Q (nuHead D L)) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.nu) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.nu)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.nu).trans (heq_normCell D _ rfl rfl
    HEq.rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  exact e ▸ matches_nuHead h L

/-- `ν†` is matched by its cell at the head. -/
theorem isMatchedParagraph_nuDagger (hQ : ∀ L, Q (nuDaggerHead D L)) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.nuDagger) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.nuDagger)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.nuDagger).trans (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    HEq.rfl))
  exact e ▸ matches_nuDaggerHead h L

end BordismPresentation.Push
