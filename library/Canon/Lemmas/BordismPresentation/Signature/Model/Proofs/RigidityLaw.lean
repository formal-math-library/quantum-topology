/-
The Rigidity relations in the componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.IdempotentWeight
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.RibbonClasses
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.SourceClosed

/-!
# Rigidity for the data of the circle

A Frobeniusator has weight zero, as a composite of cells of weight zero good at their targets, and
so has the composite named as its inverse, whose cells are good at their sources.  The composite of
the two is then of weight zero over the identity; the composite in the other order is idempotent,
and has weight zero as its bounding manifold is connected.  Weights and classes determine the
2-cells, so the Rigidity relations hold.

## Main results

* `BordismPresentation.Signature.IsCellClosed.frobeniusators`: closed properties of cells hold for
  the values of the paragraphs of the Frobeniusators and their inverses.
* `BordismPresentation.Signature.rigidityLaw_of_ribbonClasses`: the Rigidity relations.
-/

universe w v u t

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
open BordismPresentation.Model RibbonGen₁ RibbonGen₂ ParagraphCalculus
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

namespace IsCellClosed

variable {M : SymMonBicat.{w, v, u}} {S : M.carrier → Prop}
  {Z : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → Prop} (h : IsCellClosed M S Z)
  {D : ModularObjectData M} (hA : S D.obj) (hα : HoldsBothWays Z D.assoc)

include h hA hα

/-- The values of the paragraphs of the two Frobeniusators. -/
theorem frobeniusators (hη : Z D.eta) (hε : Z D.epsilon) :
    Z (dataValue D frobeniusatorLeftPara.{t}) ∧ Z (dataValue D frobeniusatorRightPara.{t}) := by
  unfold dataValue frobeniusatorLeftPara frobeniusatorRightPara tensorCompLeftInv
    tensorCompRightInv
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolCounit, Iso.refl_hom, Iso.symm_hom,
    Iso.symm_inv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  constructor <;> repeat' first
    | exact hη
    | exact hε
    | exact hα.1
    | exact hα.2
    | exact h.id _
    | exact (h.associator _ _ _).1
    | exact (h.associator _ _ _).2
    | exact (h.leftUnitor _).1
    | exact (h.leftUnitor _).2
    | exact (h.rightUnitor _).1
    | exact (h.rightUnitor _).2
    | exact (h.tensorId _ _).1
    | exact (h.tensorId _ _).2
    | exact (h.tensorator _ _ _ _).1
    | exact (h.tensorator _ _ _ _).2
    | exact (h.assocCounit _ _ _).1
    | exact (h.assocCounit _ _ _).2
    | exact hA
    | exact h.small_unit
    | apply h.small_tensor
    | apply h.comp
    | apply h.whiskerLeft
    | apply h.whiskerRight
    | apply h.tensor

/-- The values of the paragraphs of the composites named as inverses of the Frobeniusators. -/
theorem frobeniusatorInverses (hη : Z D.etaDagger) (hε : Z D.epsilonDagger) :
    Z (dataValue D frobeniusatorLeftInvPara.{t}) ∧
      Z (dataValue D frobeniusatorRightInvPara.{t}) := by
  unfold dataValue frobeniusatorLeftInvPara frobeniusatorRightInvPara tensorCompLeftHom
    tensorCompRightHom
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolCounit, Iso.refl_hom, Iso.symm_hom,
    Iso.symm_inv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  constructor <;> repeat' first
    | exact hη
    | exact hε
    | exact hα.1
    | exact hα.2
    | exact h.id _
    | exact (h.associator _ _ _).1
    | exact (h.associator _ _ _).2
    | exact (h.leftUnitor _).1
    | exact (h.leftUnitor _).2
    | exact (h.rightUnitor _).1
    | exact (h.rightUnitor _).2
    | exact (h.tensorId _ _).1
    | exact (h.tensorId _ _).2
    | exact (h.tensorator _ _ _ _).1
    | exact (h.tensorator _ _ _ _).2
    | exact (h.assocCounit _ _ _).1
    | exact (h.assocCounit _ _ _).2
    | exact hA
    | exact h.small_unit
    | apply h.small_tensor
    | apply h.comp
    | apply h.whiskerLeft
    | apply h.whiskerRight
    | apply h.tensor

end IsCellClosed

variable {B : ComponentwiseSignatureBordismBicategory}

/-- Two cells, of weight zero, over inverse classes into and out of a 1-cell with a connected
bounding manifold which has the extension property are inverse to each other. -/
theorem comp_eq_id_of_bordismClass {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}
    (hdet : WeightsDetermine (B.obj a) (B.obj b)) [Nonempty (B.obj a).bounding.carrier]
    [TietzeExtension.{0, 0} (B.hom g).bounding.carrier] {η : f ⟶ g} {θ : g ⟶ f}
    (zη : (B.hom₂ η).HasZeroSignature) (zθ : (B.hom₂ θ).HasZeroSignature)
    (h₁ : (B.hom₂ (η ≫ θ)).bordismClass = (B.hom₂ (𝟙 f)).bordismClass)
    (h₂ : (B.hom₂ (θ ≫ η)).bordismClass = (B.hom₂ (𝟙 g)).bordismClass) :
    η ≫ θ = 𝟙 f ∧ θ ≫ η = 𝟙 g := by
  have := preconnectedSpace_of_tietzeExtension (B.hom g).bounding.carrier
  have e₁ : η ≫ θ = 𝟙 f := B.hom₂.injective (WeightsDetermine.eq_of_hasZeroSignature hdet
    (hasZeroSignature_comp_of_isTargetGood zη zθ (isTargetGoodCell_of_tietzeExtension η))
    (B.bicategoryCells.hom₂_id f) h₁)
  refine ⟨e₁, B.hom₂.injective (WeightsDetermine.eq_of_hasZeroSignature hdet ?_
    (B.bicategoryCells.hom₂_id g) h₂)⟩
  refine hasZeroSignature_of_idempotent ?_ ?_ (isTargetGoodCell_of_tietzeExtension _)
  · rw [Category.assoc, reassoc_of% e₁]
  · rw [h₂]
    exact B.cells.hom₂_id g

/-- **The Rigidity relations hold** for good data for which they hold after forgetting, where
weights determine and the structure cells are good. -/
theorem rigidityLaw_of_ribbonClasses {D : ModularObjectData B.toSymMonBicat}
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hgood : HasGoodStructureCells B) (hD : IsGoodData D) (hc : RibbonClasses D) :
    D.RigidityLaw := by
  have hA := HasContractibleParts.of_isDiscBounded hD.disc
  have hball := tietzeExtension_closedBall.{0} (n := 3)
  obtain ⟨em₀⟩ := id hD.mul
  obtain ⟨ec₀⟩ := id hD.comul
  have := TietzeExtension.of_homeo.{0, 0} em₀
  have := TietzeExtension.of_homeo.{0, 0} ec₀
  have := tietzeExtension_hom_comp D.mul D.comul hD.disc
  have := tietzeExtension_of_isDiscBounded hD.disc
  have := tietzeExtension_hom_id hD.disc
  have := tietzeExtension_hom_tensor_comp D.mul (𝟙 D.obj) D.mul
  have := tietzeExtension_hom_tensor_comp (𝟙 D.obj) D.mul D.mul
  have := tietzeExtension_hom_assocApp_comp
    (B.toSymMonBicat.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul)
  have hα : HoldsBothWays (IsSourceGoodZero (B := B)) D.assoc :=
    ⟨⟨hD.assoc.1.1, isSourceGoodCell_of_tietzeExtension _⟩,
      ⟨hD.assoc.2.1, isSourceGoodCell_of_tietzeExtension _⟩⟩
  obtain ⟨zl, zr⟩ := (isCellClosed_isGoodZero hdet hgood).frobeniusators hA hD.assoc
    hD.eta hD.epsilon
  obtain ⟨zl', zr'⟩ := (isCellClosed_isSourceGoodZero hdet hgood).frobeniusatorInverses hA hα
    hD.etaDagger hD.epsilonDagger
  have hl := dataValue_frobeniusatorLeft.{1, 1, 1, 0} D
  have hr := dataValue_frobeniusatorRight.{1, 1, 1, 0} D
  rw [hl.1] at zl
  rw [hr.1] at zr
  rw [hl.2] at zl'
  rw [hr.2] at zr'
  have : Nonempty (B.obj (B.toSymMonBicat.monoidal.tensorObj D.obj D.obj)).bounding.carrier := by
    have := tietzeExtension_of_isDiscBounded hD.disc
    have := nonempty_of_tietzeExtension (B.obj D.obj).bounding.carrier
    exact ‹Nonempty (B.obj D.obj).bounding.carrier›.map (B.boundSumInl D.obj D.obj)
  exact ⟨comp_eq_id_of_bordismClass (hdet _ _) zl.1 zl'.1 hc.rigidityLeft.1 hc.rigidityLeft.2,
    comp_eq_id_of_bordismClass (hdet _ _) zr.1 zr'.1 hc.rigidityRight.1 hc.rigidityRight.2⟩

end BordismPresentation.Signature
