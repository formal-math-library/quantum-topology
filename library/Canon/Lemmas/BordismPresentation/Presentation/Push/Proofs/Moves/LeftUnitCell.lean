/-
The left unit of the algebra at the head of a nested product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.BraidCell
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SwapUnitOver
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Zigzags.Second

/-!
# The left unit at the head

The cell `λ` is read at the head of a nested product as a new first circle multiplied into the
next one disappearing.  A class of cells of paths with these members matches the paragraphs of
`λ`, `λ⁻¹`.

## Main definitions

* `Push.leftUnitHead`.

## Main results

* `Push.isMatchedParagraph_lam`, `Push.isMatchedParagraph_lamInv`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

section
variable {M : Type*} [Bicategory M] {P Q R P' Q' : M} (A : P ≌ Q) (e : Q ≌ R) (A' : P' ≌ Q')
  {F : P ⟶ P'} {G : Q ⟶ Q'} {m : P' ⟶ R} {H : P ⟶ R}
  (n : BicatSquare A.hom A'.hom F G) (Φ : F ≫ m ≅ H) (U : H ≅ A.hom ≫ e.hom)

/-- A cell absorbed through two equivalences, moved to the front. -/
theorem isNatural_unitAbsorb :
    BicatSquare.IsNatural
      (BicatSquare.comp
          (n ≪≫ whiskerLeftIso A.hom ((λ_ G).symm ≪≫ whiskerRightIso e.unit G ≪≫ α_ _ _ _) ≪≫
            (α_ _ _ _).symm : BicatSquare (A.hom ≫ e.hom) A'.hom F (e.inv ≫ G))
          (BicatSquare.equivalenceSquare A' m (𝟙 R)))
      (ρ_ H ≪≫ U ≪≫ (ρ_ _).symm : BicatSquare (A.hom ≫ e.hom) (𝟙 R) H (𝟙 R)) Φ.hom
      (𝟙 _ ⊗≫ e.inv ◁ (n.mate.hom ▷ m ⊗≫ A.inv ◁ (Φ.hom ≫ U.hom) ⊗≫ A.counit.hom ▷ e.hom) ⊗≫
        e.counit.hom) := by
  have hm := BicatSquare.isCompatible_paste_mate n
  simp only [BicatSquare.IsCompatible] at hm
  generalize n.mate = W at hm ⊢
  dsimp [BicatSquare.IsNatural, BicatSquare.equivalenceSquare, whiskerLeftIso,
    whiskerRightIso] at hm ⊢
  have h' : 𝟙 ((F ≫ A'.hom) ≫ A'.inv) ⊗≫ n.hom ▷ A'.inv ⊗≫ A.hom ◁ W.hom ⊗≫
      𝟙 ((A.hom ≫ A.inv) ≫ F) = 𝟙 _ ⊗≫ F ◁ A'.unit.inv ⊗≫ A.unit.hom ▷ F := by
    rw [← cancel_mono (A.unit.inv ▷ F), ← cancel_mono (λ_ F).hom]
    calc _ = 𝟙 _ ⊗≫ (((α_ F A'.hom A'.inv).inv ≫ n.hom ▷ A'.inv ≫ (α_ A.hom G A'.inv).hom ≫
          A.hom ◁ W.hom ≫ (α_ A.hom A.inv F).inv) ≫ A.unit.inv ▷ F) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ F ◁ A'.unit.inv ⊗≫ (A.unit.hom ≫ A.unit.inv) ▷ F ⊗≫ 𝟙 _ := by
        rw [← hm, Iso.hom_inv_id]; bicategory
      _ = _ := by bicategory
  have tA := A.left_triangle_hom
  have te := e.left_triangle_hom
  simp only [leftZigzag] at tA te
  symm
  calc _ = 𝟙 _ ⊗≫ F ◁ A'.unit.hom ▷ m ⊗≫ n.hom ▷ (A'.inv ≫ m) ⊗≫
        A.hom ◁ (e.unit.hom ▷ (G ≫ A'.inv ≫ m) ≫ (e.hom ≫ e.inv) ◁
          (𝟙 _ ⊗≫ W.hom ▷ m ⊗≫ A.inv ◁ (Φ.hom ≫ U.hom) ⊗≫ A.counit.hom ▷ e.hom ⊗≫ 𝟙 e.hom)) ⊗≫
        A.hom ◁ e.hom ◁ e.counit.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ A'.unit.hom ▷ m ⊗≫
        (𝟙 ((F ≫ A'.hom) ≫ A'.inv) ⊗≫ n.hom ▷ A'.inv ⊗≫ A.hom ◁ W.hom ⊗≫
          𝟙 ((A.hom ≫ A.inv) ≫ F)) ▷ m ⊗≫
        A.hom ◁ A.inv ◁ (Φ.hom ≫ U.hom) ⊗≫ A.hom ◁ A.counit.hom ▷ e.hom ⊗≫
        A.hom ◁ (e.unit.hom ▷ e.hom ⊗≫ e.hom ◁ e.counit.hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ F ◁ (A'.unit.hom ≫ A'.unit.inv) ▷ m ⊗≫
        (A.unit.hom ▷ (F ≫ m) ≫ (A.hom ≫ A.inv) ◁ (Φ.hom ≫ U.hom)) ⊗≫
        A.hom ◁ A.counit.hom ▷ e.hom ⊗≫ 𝟙 _ := by
      rw [h', te]; bicategory
    _ = 𝟙 _ ⊗≫ Φ.hom ⊗≫ U.hom ⊗≫
        (A.unit.hom ▷ A.hom ⊗≫ A.hom ◁ A.counit.hom) ▷ e.hom ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, ← whisker_exchange]; bicategory
    _ = _ := by rw [tA]; bicategory

/-- A cell behind an equivalence, behind a square, read as one square. -/
theorem isCompatible_paste_equivalenceSquare (A : P ⟶ Q) (e : Q ≌ R) {A' : P' ⟶ Q'}
    (n : BicatSquare A A' F G) :
    BicatSquare.IsCompatible
      (BicatSquare.paste n (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.equivalenceSquare e G (𝟙 Q'))))
      (BicatSquare.changeSides (Iso.refl _) (whiskerLeftIso _ (ρ_ _).symm ≪≫ (ρ_ _).symm)
        (n ≪≫ whiskerLeftIso A ((λ_ G).symm ≪≫ whiskerRightIso e.unit G ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm : BicatSquare (A ≫ e.hom) A' F (e.inv ≫ G)))
      (Iso.refl _) (ρ_ A') := by
  dsimp [BicatSquare.IsCompatible, BicatSquare.equivalenceSquare, whiskerLeftIso, whiskerRightIso]
  bicategory

end

open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorId tensorHom tensorHom₂
  tensorIso tensorObj associatorNatFirst compTensorRight associatorReadingIso readingBesideIso
  leftUnit leftUnitorInvTensor)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading PathReading)


/-- A new first factor multiplied into the next disappears through the unit cell. -/
theorem pantsLeftUnit_hom {B : Type*} [Bicategory B] [Canon.SymmetricMonoidalBicategory B] {a : B}
    {μ : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a}
    (l : tensorHom i (𝟙 a) ≫ μ ≅ (Canon.SymmetricMonoidalBicategoryData.leftUnitor a).hom)
    (c : B) :
    (Forest.pantsLeftUnit l c).hom =
      𝟙 _ ⊗≫ (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c)).inv ◁
          ((BicatSquare.mate (associatorNatFirst i a c)).hom ▷ tensorHom μ (𝟙 c) ⊗≫
            (Canon.SymmetricMonoidalBicategoryData.associator _ a c).inv ◁
              ((compTensorRight _ μ c ≪≫ tensorIso l (Iso.refl _)).hom ≫ (leftUnit a c).hom) ⊗≫
            (Canon.SymmetricMonoidalBicategoryData.associator _ a c).counit.hom ▷
              (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c)).hom) ⊗≫
        (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c)).counit.hom := by
  have hz := Canon.BicatOver.isOver_isoInv
    ((Canon.WeakInverse.ofEquivalence
      (Canon.SymmetricMonoidalBicategoryData.leftUnitor a)).tensorRight c)
    ((Canon.WeakInverse.ofEquivalence
      (Canon.SymmetricMonoidalBicategoryData.associator _ a c)).comp
      (.ofEquivalence (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c))))
    (leftUnit a c) (Canon.isZigzag_comp (Canon.isZigzag_equivalence _)
      (Canon.isZigzag_equivalence _))
  simp only [Canon.BicatOver.IsOver] at hz
  simp only [Forest.pantsLeftUnit,
    Canon.SymmetricMonoidalBicategoryData.associatorInvNatFirst_eq_mate]
  generalize BicatSquare.mate (associatorNatFirst i a c) = W
  generalize compTensorRight (tensorHom i (𝟙 a)) μ c ≪≫ tensorIso l (Iso.refl _) = Φ
  dsimp only [leftUnitorInvTensor]
  generalize Canon.WeakInverse.isoInv
    ((Canon.WeakInverse.ofEquivalence
      (Canon.SymmetricMonoidalBicategoryData.leftUnitor a)).tensorRight c)
    ((Canon.WeakInverse.ofEquivalence
      (Canon.SymmetricMonoidalBicategoryData.associator _ a c)).comp
      (.ofEquivalence (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c))))
    (leftUnit a c) = E at hz ⊢
  generalize ((Canon.WeakInverse.ofEquivalence
      (Canon.SymmetricMonoidalBicategoryData.leftUnitor a)).tensorRight c).counit = κ at hz ⊢
  dsimp [bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso] at hz ⊢
  rw [← hz]
  calc _ = 𝟙 _ ⊗≫ (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c)).inv ◁
          (W.hom ▷ tensorHom μ (𝟙 c) ⊗≫
            (Canon.SymmetricMonoidalBicategoryData.associator _ a c).inv ◁ Φ.hom) ⊗≫
        (E.inv ≫ E.hom) ▷
          tensorHom (Canon.SymmetricMonoidalBicategoryData.leftUnitor a).hom (𝟙 c) ⊗≫
        ((Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c)).inv ≫
          (Canon.SymmetricMonoidalBicategoryData.associator _ a c).inv) ◁ (leftUnit a c).hom ⊗≫
        (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c)).inv ◁
          (Canon.SymmetricMonoidalBicategoryData.associator _ a c).counit.hom ▷
            (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c)).hom ⊗≫
        (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c)).counit.hom := by
        bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A new first factor multiplied into the next is the left unit cell behind the bracketings. -/
theorem isNatural_pantsLeftUnit {B : Type*} [Bicategory B] [Canon.SymmetricMonoidalBicategory B]
    {a : B} {μ : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a}
    (l : tensorHom i (𝟙 a) ≫ μ ≅ (Canon.SymmetricMonoidalBicategoryData.leftUnitor a).hom)
    (c : B) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (associatorNatFirst i a c ≪≫
          whiskerLeftIso (Canon.SymmetricMonoidalBicategoryData.associator _ a c).hom
            ((λ_ _).symm ≪≫ whiskerRightIso
              (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c)).unit _ ≪≫
                α_ _ _ _) ≪≫ (α_ _ _ _).symm :
          BicatSquare ((Canon.SymmetricMonoidalBicategoryData.associator _ a c).hom ≫
              (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c)).hom)
            (Canon.SymmetricMonoidalBicategoryData.associator a a c).hom
            (tensorHom (tensorHom i (𝟙 a)) (𝟙 c))
            ((Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a c)).inv ≫
              tensorHom i (𝟙 (tensorObj a c))))
        (BicatSquare.equivalenceSquare (Canon.SymmetricMonoidalBicategoryData.associator a a c)
          (tensorHom μ (𝟙 c)) (𝟙 (tensorObj a c))))
      (ρ_ _ ≪≫ leftUnit a c ≪≫ (ρ_ _).symm :
        BicatSquare _ (𝟙 (tensorObj a c))
          (tensorHom (Canon.SymmetricMonoidalBicategoryData.leftUnitor a).hom (𝟙 c))
          (𝟙 (tensorObj a c)))
      (compTensorRight _ μ c ≪≫ tensorIso l (Iso.refl _)).hom
      (𝟙 _ ⊗≫ (Forest.pantsLeftUnit l c).hom) := by
  convert isNatural_unitAbsorb _ _ _ (associatorNatFirst i a c)
    (compTensorRight _ μ c ≪≫ tensorIso l (Iso.refl _)) (leftUnit a c) using 1
  rw [pantsLeftUnit_hom]
  generalize BicatSquare.mate (associatorNatFirst i a c) = W
  generalize compTensorRight (tensorHom i (𝟙 a)) μ c ≪≫ tensorIso l (Iso.refl _) = Φ
  bicategory

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)


/-- A new first factor multiplied into the next disappears by `λ`. -/
def leftUnitHead (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.of (.cup (letter :: L))) (.cons (.of (.pants L)) (.nil _))) ≅
      pathValue D (.nil (letter :: L)) :=
  twoLayers D _ _ (cupLayerIso D (letter :: L)) (pantsLayerIso D L) ≪≫
    Forest.pantsLeftUnit D.leftUnit (nest (letterValue D) L)

/-- A cup beside a letter, read by the bracketing of the two letters. -/
theorem isCompatible_cupBeside (h : D.RigidityLaw) (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible
      ((ribbonReading D h).square (.tensor (.of GeneratorHom.cup) (.id circle)) L)
      (BicatSquare.changeSides (Iso.refl _)
        (whiskerLeftIso _ (ρ_ _).symm ≪≫ (ρ_ _).symm)
        (associatorNatFirst D.unit D.obj (nest (letterValue D) L) ≪≫
          whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso
            (Canon.SymmetricMonoidalBicategoryData.leftUnitor
              (nest (letterValue D) (letter :: L))).unit _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm :
          BicatSquare ((Canon.SymmetricMonoidalBicategoryData.associator
              Canon.SymmetricMonoidalBicategoryData.unit D.obj (nest (letterValue D) L)).hom ≫
              (Canon.SymmetricMonoidalBicategoryData.leftUnitor
                (nest (letterValue D) (letter :: L))).hom)
            (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
              (nest (letterValue D) L)).hom
            (tensorHom (tensorHom D.unit (𝟙 D.obj)) (𝟙 (nest (letterValue D) L)))
            ((Canon.SymmetricMonoidalBicategoryData.leftUnitor
                (nest (letterValue D) (letter :: L))).inv ≫
              tensorHom D.unit (𝟙 (nest (letterValue D) (letter :: L))))))
      (readingBesideIso _ D.obj (nest (letterValue D) L)
        (Canon.SymmetricMonoidalBicategoryData.leftUnitor
          (nest (letterValue D) (letter :: L))).hom)
      (associatorReadingIso D.obj D.obj (nest (letterValue D) L)) := by
  have ht := LayerReading.isNatural_tensorPathSquare_nil
    ((ribbonReading D h).square (.of GeneratorHom.cup) (circle.flatten L))
  change BicatSquare.IsNatural _ _ (𝟙 _) (𝟙 _) at ht
  have h1 := PathReading.isCompatible_tensor_id (cupReading D) (letter : PUnit.{u + 1}) L
  change BicatSquare.IsCompatible (BicatSquare.paste
    (Canon.SymmetricMonoidalBicategoryData.associatorNat D.unit (𝟙 D.obj)
      (𝟙 (nest (letterValue D) L)))
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id D.unit)
        ((PathReading.id (G := RibbonLayer) (layerHom := fun f => layerValue D f) circle).square L))
      (LayerReading.tensorPathSquare
        ((ribbonReading D h).square (.of GeneratorHom.cup) (circle.flatten L))
        (Layers.nil (G := RibbonLayer) (circle.flatten L))))) _ _ _
  rw [ht.eq_of_id]
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mpr
    (h1.trans (p' := Iso.refl _) (q' := ρ_ _) ?_)
  · ext
    simp
  · ext
    simp only [associatorReadingIso, readingBesideIso, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    dsimp only [Word.reading, Word.flatten, Word.eval, nest, letterValue, letter]
    rw [← rightUnitor_naturality, ← unitors_equal]
  · rw [show (cupReading D).square (letter :: L) = BicatSquare.changeSides (Iso.refl _)
        (ρ_ _).symm (BicatSquare.equivalenceSquare
          (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) (letter :: L)))
          (tensorHom D.unit (𝟙 (nest (letterValue D) (letter :: L))))
          (𝟙 (nest (letterValue D) (letter :: letter :: L)))) from by
      ext
      simp only [cupReading, headSquare, BicatSquare.equivalenceSquare]
      dsimp [Word.readingInverse, Canon.WeakInverse.ofEquivalence, whiskerLeftIso, whiskerRightIso]
      bicategory]
    exact isCompatible_paste_equivalenceSquare _ _ _

/-- `λ` matches its cell at the head. -/
theorem matches_leftUnitHead (h : D.RigidityLaw) (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches
      (f := .comp (.tensor (.of GeneratorHom.cup) (.id circle)) (.of .pants))
      (g := .leftUnitor circle) D.leftUnit.hom L (leftUnitHead D L).hom := by
  have hA := ((isCompatible_cupBeside D h L).comp
    (isCompatible_headSquare_pair D circle D.mul L)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (.cons (.of (.cup (letter :: L))) (.nil _)) (.cons (.of (.pants L)) (.nil _))).symm
  have hB : BicatSquare.IsCompatible ((ribbonReading D h).square (.leftUnitor circle) L)
      (ρ_ _ ≪≫ leftUnit D.obj (nest (letterValue D) L) ≪≫ (ρ_ _).symm)
      (readingBesideIso _ D.obj (nest (letterValue D) L)
        (Canon.SymmetricMonoidalBicategoryData.leftUnitor
          (nest (letterValue D) (letter :: L))).hom) (Iso.refl _) := by
    have hl : Canon.SymmetricMonoidalBicategoryData.leftUnitorNat
        (𝟙 (nest (letterValue D) (letter :: L))) = _ :=
      Canon.SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_id' _
    simp only [BicatSquare.IsCompatible]
    dsimp [LayerReading.square, Canon.SymmetricMonoidalBicategoryData.leftUnitIso,
      readingBesideIso, whiskerLeftIso, whiskerRightIso]
    rw [hl]
    simp [BicatSquare.idSides, whiskerLeftIso, whiskerRightIso]
  change BicatSquare.IsNatural (BicatSquare.changeSides (compTensorRight _ _ _) _
    (BicatSquare.comp _ _)) _ _ _
  refine BicatSquare.IsNatural.congr hA.symm hB.symm ?_
  rw [BicatSquare.comp_changeSides]
  erw [BicatSquare.changeSides_changeSides]
  erw [← BicatSquare.changeSides_refl
      (ρ_ _ ≪≫ leftUnit D.obj (nest (letterValue D) L) ≪≫ (ρ_ _).symm)]
  refine (isNatural_pantsLeftUnit D.leftUnit (nest (letterValue D) L)).changeSides ?_ ?_
  · simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom]
    erw [id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.id_comp,
      Category.comp_id]
    rfl
  · change ((((Canon.SymmetricMonoidalBicategoryData.leftUnitor
          (nest (letterValue D) (letter :: L))).inv ◁
            (ρ_ (tensorHom D.unit (𝟙 (nest (letterValue D) (letter :: L))))).inv ≫
          (ρ_ _).inv) ▷
          ((Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
            (nest (letterValue D) L)).inv ≫
            tensorHom D.mul (𝟙 (nest (letterValue D) L)) ≫ 𝟙 (nest (letterValue D) (letter :: L))) ≫
        (layerValue D (.cup (letter :: L)) ≫ 𝟙 (nest (letterValue D) (letter :: letter :: L))) ◁
          ((pairReadingInvIso D L).inv ▷ (tensorHom D.mul (𝟙 (nest (letterValue D) L)) ≫
              𝟙 (nest (letterValue D) (letter :: L))) ≫ (ρ_ _).inv)) ≫
        (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
          (.cons (.of (.cup (letter :: L))) (.nil _)) (.cons (.of (.pants L)) (.nil _))).inv) ≫
      (leftUnitHead D L).hom = _ ≫ 𝟙 _
    rw [leftUnitHead, Iso.trans_hom]
    generalize Forest.pantsLeftUnit D.leftUnit (nest (letterValue D) L) = X
    rw [show pantsLayerIso D L = whiskerRightIso (pairReadingInvIso D L) _ ≪≫
      whiskerLeftIso _ (ρ_ _) from rfl]
    simp only [twoLayers, Iso.trans_hom, cupLayerIso, Layers.evalAppend,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
    generalize pairReadingInvIso D L = K
    dsimp only [Word.reading, Word.readingInv, Word.flatten, Word.eval, layerValue, headValue,
      Forest.pantsHead, Forest.cupHead, nest, letterValue, letter, Layers.eval, Layer.eval]
    calc _ = 𝟙 _ ⊗≫
          ((Canon.SymmetricMonoidalBicategoryData.leftUnitor
              (tensorObj D.obj (nest (fun _ => D.obj) L))).inv ≫
            tensorHom D.unit (𝟙 (tensorObj D.obj (nest (fun _ => D.obj) L)))) ◁
            (K.inv ≫ K.hom) ▷ tensorHom D.mul (𝟙 (nest (fun _ => D.obj) L)) ⊗≫ X.hom := by
          bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {D} {Q : CellClass.{w, v, u₁, u} D} {h : D.RigidityLaw}

/-- `λ` is matched by its cell at the head. -/
theorem isMatchedParagraph_lam (hQ : ∀ L, Q (leftUnitHead D L).hom) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.lam) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.lam)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.lam).trans (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    HEq.rfl))
  exact e ▸ matches_leftUnitHead D h L

/-- `λ⁻¹` is matched by the inverse cell at the head. -/
theorem isMatchedParagraph_lamInv (hQ : ∀ L, Q (leftUnitHead D L).inv) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.lamInv) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.lamInv)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.lamInv).trans (heq_normCell D _ rfl rfl
    HEq.rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  exact e ▸ (matches_leftUnitHead D h L).inv

end BordismPresentation.Push
