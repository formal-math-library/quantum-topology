/-
The classes of bordisms of the two sides of the ribbon laws for data of the circle.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.Assembly
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.Circle

/-!
# The ribbon laws after forgetting

Data forwarded to an input of the circle satisfy, after forgetting the bounding manifolds, the
Rigidity, Ribbon, Biadjoint, Pivotality and Modularity laws, since the input satisfies them.  So
in the componentwise-signature bordism bicategory each of these laws only asks for the weights of
its two sides.

## Main definitions

* `BordismPresentation.Signature.SameBordismClass x y`: the classes of bordisms are equal.
* `BordismPresentation.Signature.RibbonClasses D`: the laws after forgetting.

## Main results

* `BordismPresentation.Signature.ForwardsData.ribbonClasses`.
* `BordismPresentation.Signature.ForwardsData.bordismClass_modularity`.
* `BordismPresentation.Signature.SameBordismClass.eq`: equal classes and weights zero give equal
  cells.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open BordismPresentation.Model RibbonGen₁ RibbonGen₂ ParagraphCalculus

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- The two 2-cells have one class of bordisms. -/
def SameBordismClass {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (x y : f ⟶ g) : Prop :=
  (B.hom₂ x).bordismClass = (B.hom₂ y).bordismClass

/-- Cells of weight zero with one class of bordisms are equal, where weights determine. -/
theorem SameBordismClass.eq {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} {x y : f ⟶ g}
    (h : SameBordismClass (B := B) x y) (hdet : WeightsDetermine (B.obj a) (B.obj b))
    (hx : (B.hom₂ x).HasZeroSignature) (hy : (B.hom₂ y).HasZeroSignature) : x = y :=
  B.hom₂.injective (WeightsDetermine.eq_of_hasZeroSignature hdet hx hy h)

/-- The Rigidity, Ribbon, Biadjoint and Pivotality laws hold for the classes of bordisms. -/
structure RibbonClasses (D : ModularObjectData B.toSymMonBicat) : Prop where
  rigidityLeft : SameBordismClass (D.frobeniusatorLeft ≫ D.frobeniusatorLeftInv) (𝟙 _) ∧
    SameBordismClass (D.frobeniusatorLeftInv ≫ D.frobeniusatorLeft) (𝟙 _)
  rigidityRight : SameBordismClass (D.frobeniusatorRight ≫ D.frobeniusatorRightInv) (𝟙 _) ∧
    SameBordismClass (D.frobeniusatorRightInv ≫ D.frobeniusatorRight) (𝟙 _)
  ribbon : SameBordismClass
    (tensorMap₂ B.toSymMonBicat.monoidal.tensor D.twist.hom (𝟙 (𝟙 D.obj)) ▷ (D.mul ≫ D.counit))
    (tensorMap₂ B.toSymMonBicat.monoidal.tensor (𝟙 (𝟙 D.obj)) D.twist.hom ▷ (D.mul ≫ D.counit))
  zigzagEta : SameBordismClass (leftZigzag D.eta D.epsilon) ((λ_ _).hom ≫ (ρ_ _).inv) ∧
    SameBordismClass (rightZigzag D.eta D.epsilon) ((ρ_ _).hom ≫ (λ_ _).inv)
  zigzagNu : SameBordismClass (leftZigzag D.nu D.mu) ((λ_ _).hom ≫ (ρ_ _).inv) ∧
    SameBordismClass (rightZigzag D.nu D.mu) ((ρ_ _).hom ≫ (λ_ _).inv)
  zigzagEpsilonDagger :
    SameBordismClass (leftZigzag D.epsilonDagger D.etaDagger) ((λ_ _).hom ≫ (ρ_ _).inv) ∧
    SameBordismClass (rightZigzag D.epsilonDagger D.etaDagger) ((ρ_ _).hom ≫ (λ_ _).inv)
  zigzagMuDagger :
    SameBordismClass (leftZigzag D.muDagger D.nuDagger) ((λ_ _).hom ≫ (ρ_ _).inv) ∧
    SameBordismClass (rightZigzag D.muDagger D.nuDagger) ((ρ_ _).hom ≫ (λ_ _).inv)
  pivotality : SameBordismClass (D.bubble (D.muDagger ≫ D.mu) (𝟙 _)) (𝟙 _) ∧
    SameBordismClass (D.bubble (𝟙 _) (D.muDagger ≫ D.mu)) (𝟙 _)

namespace ForwardsData

variable {D : ModularObjectData B.toSymMonBicat} {I : BuildInput}
  {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}
  (h : ForwardsData B.cells D I hx em ec eu ee) (hI : I.IsCircleInput)

include h hI

/-- Every relation of the ribbon presentation holds for the classes of bordisms. -/
theorem forall_relations_bordismClass :
    relations.{0}.Forall fun P => SameBordismClass (B := B) (dataValue D P.2.2.2.2.1)
      (dataValue D P.2.2.2.2.2) :=
  List.forall_iff_forall_mem.2 fun P hP => h.bordismClass_eq
    (List.forall_iff_forall_mem.1 ((forall_relations_iff I.data).2 hI.isAnomalyFree_data.1.1) P hP)

omit h hI in
/-- The classes of the two zig-zag paragraphs are those of the zig-zags. -/
theorem sameBordismClass_zigzags {v w : FreeMonoidalCategory PUnit.{1}}
    (f : BinarySentence RibbonGen₁.{0} v w) (g : BinarySentence RibbonGen₁.{0} w v)
    (x : RibbonGen₂ (one v) (g.comp f)) (y : RibbonGen₂ (f.comp g) (one w))
    (H : (zigzags f g x y).Forall fun P => SameBordismClass (B := B) (dataValue D P.2.2.2.2.1)
      (dataValue D P.2.2.2.2.2)) :
    SameBordismClass (B := B) (leftZigzag (dataHom₂ D x) (dataHom₂ D y))
        ((λ_ _).hom ≫ (ρ_ _).inv) ∧
      SameBordismClass (B := B) (rightZigzag (dataHom₂ D x) (dataHom₂ D y))
        ((ρ_ _).hom ≫ (λ_ _).inv) := by
  simp only [zigzags, List.Forall] at H
  refine ⟨(congrArg₂ (SameBordismClass (B := B)) ?_ ?_).mp H.1,
    (congrArg₂ (SameBordismClass (B := B)) ?_ ?_).mp H.2⟩
  · exact evalParagraph_leftZigzagPara _ _ _ _ _ _ _ _ _ _
  · exact (evalParagraph_unitSwapPara _ _ _ _ _ _ f g).1
  · exact evalParagraph_rightZigzagPara _ _ _ _ _ _ _ _ _ _
  · exact (evalParagraph_unitSwapPara _ _ _ _ _ _ f g).2

/-- The laws hold after forgetting. -/
theorem ribbonClasses : RibbonClasses D := by
  have H := h.forall_relations_bordismClass hI
  rw [relations_eq] at H
  simp only [List.forall_append] at H
  obtain ⟨⟨⟨⟨⟨⟨-, H⟩, z₁⟩, z₂⟩, z₃⟩, z₄⟩, P⟩ := H
  simp only [List.Forall] at H P
  have hfl := dataValue_frobeniusatorLeft.{1, 1, 1, 0} D
  have hfr := dataValue_frobeniusatorRight.{1, 1, 1, 0} D
  have hr := dataValue_ribbon.{1, 1, 1, 0} D
  have hmu : dataValue D RibbonGen₂.muLoop.{0} = D.muDagger ≫ D.mu := rfl
  simp only [dataValue_bubble, hmu, evalParagraph_seq, hfl.1, hfl.2, hfr.1, hfr.2, hr.1, hr.2,
    evalParagraph_idCell] at H P
  exact
    { rigidityLeft := ⟨H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.1⟩
      rigidityRight := ⟨H.2.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.2.1⟩
      ribbon := H.2.2.2.2.2.2.2.2.2.2
      zigzagEta := sameBordismClass_zigzags _ _ _ _ z₁
      zigzagNu := sameBordismClass_zigzags _ _ _ _ z₂
      zigzagEpsilonDagger := sameBordismClass_zigzags _ _ _ _ z₃
      zigzagMuDagger := sameBordismClass_zigzags _ _ _ _ z₄
      pivotality := P }

/-- The Modularity laws hold after forgetting. -/
theorem bordismClass_modularity :
    SameBordismClass (B := B) (D.bubble D.twist.hom D.twist.inv) (D.muDagger ≫ D.mu) ∧
      SameBordismClass (B := B) (D.bubble D.twist.inv D.twist.hom) (D.muDagger ≫ D.mu) := by
  have hM := hI.isAnomalyFree_data.1.2
  constructor
  · have := h.bordismClass_eq (p := bubble (.ofGen theta) (.ofGen thetaInv)) (q := muLoop.{0})
      ((dataValue_bubble I.data _ _).trans hM.1)
    rwa [dataValue_bubble] at this
  · have := h.bordismClass_eq (p := bubble (.ofGen thetaInv) (.ofGen theta)) (q := muLoop.{0})
      ((dataValue_bubble I.data _ _).trans hM.2)
    rwa [dataValue_bubble] at this

end ForwardsData

end BordismPresentation.Signature
