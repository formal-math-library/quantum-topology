import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjoint
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop

/-!
# The twist of a left adjoint of an evaluation

At a point over three labels, read as an object, its dual and a copy of the object, a left adjoint
`L` of an evaluation `k` and the evaluation snake to a 1-morphism from the copy to the object, the
Serre twist.  It is carried along invertible 1-morphisms between such points.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.TwistFrame`, `TwistFrame.twist`
* `CobordismLow.DimensionTwo.DualPart.IsSerreTwist`: an endomorphism read from such a snake.
* `CobordismLow.DimensionTwo.DualPart.TwistFrame.exists_moved`
-/

universe u

open CategoryTheory HigherCat
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- A point over three labels with the names of its components, their folds and the pairs used by
a snake. -/
structure TwistFrame (P : LabelBicat hC threeLabel)
    (x x' x₂ o m q t : LabelBicat hC oneLabel) where
  /-- The second component beside the first. -/
  pairing : TensorObj hC x' x m
  /-- The second component beside the third. -/
  copyPairing : TensorObj hC x' x₂ q
  /-- The unit beside the third component. -/
  unitLeft : TensorObj hC o x₂ x₂
  /-- The first two components beside the third. -/
  left : TensorObj hC m x₂ t
  /-- The first component beside the last two. -/
  right : TensorObj hC x q t
  /-- The first component beside the unit. -/
  unitRight : TensorObj hC x o x
  obj_eq : (labelMap hC headLabel).obj P = x
  dual_eq : (labelMap hC midLabel).obj P = x'
  copy_eq : (labelMap hC lastLabel).obj P = x₂
  unit_eq : (labelMap hC (SegalGamma.ofFun ![0, 0, 0])).obj P = o
  fold_eq : (labelMap hC (SegalGamma.ofFun ![1, 1, 0])).obj P = m
  copyFold_eq : (labelMap hC (SegalGamma.ofFun ![0, 1, 1])).obj P = q
  all_eq : (labelMap hC foldThree).obj P = t
  pairing_eq : (labelMap hC (SegalGamma.ofFun ![2, 1, 0])).obj P = pairing.pair
  copyPairing_eq : (labelMap hC lastPair).obj P = copyPairing.pair
  unitLeft_eq : (labelMap hC (SegalGamma.ofFun ![0, 0, 2])).obj P = unitLeft.pair
  left_eq : (labelMap hC foldHead).obj P = left.pair
  right_eq : (labelMap hC foldLast).obj P = right.pair
  unitRight_eq : (labelMap hC (SegalGamma.ofFun ![1, 0, 0])).obj P = unitRight.pair

namespace TwistFrame

variable {P P₀ : LabelBicat hC threeLabel} {x x' x₂ o m q t y y' y₂ o₀ n r t₀ :
  LabelBicat hC oneLabel} (F : TwistFrame P x x' x₂ o m q t)
  (F₀ : TwistFrame P₀ y y' y₂ o₀ n r t₀)

/-- The pairing read on the copy of the object. -/
def copyEv (k : m ⟶ o) (s : x₂ ⟶ x) : q ⟶ o :=
  (TensorObj.tensor F.copyPairing F.pairing).obj (𝟙 x', s) ≫ k

/-- The snake of a 1-morphism into the pair with the pairing read on the copy. -/
def twist (L : o ⟶ m) (k : m ⟶ o) (s : x₂ ⟶ x) : x₂ ⟶ x :=
  (TensorObj.tensor F.unitLeft F.left).obj (L, 𝟙 x₂) ≫
    (TensorObj.tensor F.right F.unitRight).obj (𝟙 x, F.copyEv k s)

variable (E : P ⟶ P₀) (E' : P₀ ⟶ P)

/-- The image of a 1-morphism between the points. -/
abbrev carry {v : threeLabel ⟶ oneLabel} {a b : LabelBicat hC oneLabel}
    (ha : (labelMap hC v).obj P = a) (hb : (labelMap hC v).obj P₀ = b) : a ⟶ b :=
  (labelHom hC v ha hb).obj E

/-- The images of inverse 1-morphisms are inverse. -/
def carryComp (i : 𝟙 P ≅ E ≫ E') {v : threeLabel ⟶ oneLabel} {a b : LabelBicat hC oneLabel}
    (ha : (labelMap hC v).obj P = a) (hb : (labelMap hC v).obj P₀ = b) :
    𝟙 a ≅ carry E ha hb ≫ carry E' hb ha :=
  (labelHomId hC v ha).symm ≪≫ (labelHom hC v ha ha).mapIso i ≪≫
    (labelHomCompNat hC v ha hb ha).app (E, E')

/-- The tensor product of two images is an image. -/
def carryTensor {a b c a₀ b₀ c₀ : LabelBicat hC oneLabel} (w : TensorObj hC a b c)
    (w₀ : TensorObj hC a₀ b₀ c₀) {v : threeLabel ⟶ twoLabel} {va vb vc : threeLabel ⟶ oneLabel}
    (hw : (labelMap hC v).obj P = w.pair) (hw₀ : (labelMap hC v).obj P₀ = w₀.pair)
    (ha : (labelMap hC va).obj P = a) (ha₀ : (labelMap hC va).obj P₀ = a₀)
    (hb : (labelMap hC vb).obj P = b) (hb₀ : (labelMap hC vb).obj P₀ = b₀)
    (hc : (labelMap hC vc).obj P = c) (hc₀ : (labelMap hC vc).obj P₀ = c₀)
    (ea : v ≫ fstLabel = va := by exact SegalGamma.hom_ext (by decide +revert))
    (eb : v ≫ sndLabel = vb := by exact SegalGamma.hom_ext (by decide +revert))
    (ec : v ≫ gammaFold = vc := by exact SegalGamma.hom_ext (by decide +revert)) :
    (TensorObj.tensor w w₀).obj (carry E ha ha₀, carry E hb hb₀) ≅ carry E hc hc₀ :=
  (TensorObj.labelIso w w₀ ea eb ec hw hw₀ ha ha₀ hb hb₀ hc hc₀).app E

variable {E E'} (i : 𝟙 P ≅ E ≫ E') (j : E' ≫ E ≅ 𝟙 P₀)

/-- The moved pairing on the moved copy is the one on the copy, moved. -/
def copyEvIso (k : n ⟶ o₀) (s : y₂ ⟶ y) :
    F.copyEv (carry E F.fold_eq F₀.fold_eq ≫ k ≫ carry E' F₀.unit_eq F.unit_eq)
        (carry E F.copy_eq F₀.copy_eq ≫ s ≫ carry E' F₀.obj_eq F.obj_eq) ≅
      carry E F.copyFold_eq F₀.copyFold_eq ≫ F₀.copyEv k s ≫
        carry E' F₀.unit_eq F.unit_eq :=
  Bicategory.whiskerRightIso
      (TensorObj.tensorConstCongr (conjId (carryComp E E' i F.dual_eq F₀.dual_eq)) (Iso.refl _) ≪≫
        conjTensor F.copyPairing F₀.copyPairing F₀.pairing F.pairing (𝟙 y') s
          (carryTensor E F.copyPairing F₀.copyPairing F.copyPairing_eq F₀.copyPairing_eq
            F.dual_eq F₀.dual_eq F.copy_eq F₀.copy_eq F.copyFold_eq F₀.copyFold_eq)
          (carryTensor E' F₀.pairing F.pairing F₀.pairing_eq F.pairing_eq
            F₀.dual_eq F.dual_eq F₀.obj_eq F.obj_eq F₀.fold_eq F.fold_eq)) _ ≪≫
    conjComp (carryComp E' E j.symm F₀.fold_eq F.fold_eq).symm

/-- The moved snake is the snake moved. -/
def twistIso (L : o₀ ⟶ n) (k : n ⟶ o₀) (s : y₂ ⟶ y) :
    F.twist (carry E F.unit_eq F₀.unit_eq ≫ L ≫ carry E' F₀.fold_eq F.fold_eq)
        (carry E F.fold_eq F₀.fold_eq ≫ k ≫ carry E' F₀.unit_eq F.unit_eq)
        (carry E F.copy_eq F₀.copy_eq ≫ s ≫ carry E' F₀.obj_eq F.obj_eq) ≅
      carry E F.copy_eq F₀.copy_eq ≫ F₀.twist L k s ≫ carry E' F₀.obj_eq F.obj_eq :=
  Bicategory.whiskerRightIso
      (TensorObj.tensorConstCongr (Iso.refl _) (conjId (carryComp E E' i F.copy_eq F₀.copy_eq)) ≪≫
        conjTensor F.unitLeft F₀.unitLeft F₀.left F.left L (𝟙 y₂)
          (carryTensor E F.unitLeft F₀.unitLeft F.unitLeft_eq F₀.unitLeft_eq
            F.unit_eq F₀.unit_eq F.copy_eq F₀.copy_eq F.copy_eq F₀.copy_eq)
          (carryTensor E' F₀.left F.left F₀.left_eq F.left_eq
            F₀.fold_eq F.fold_eq F₀.copy_eq F.copy_eq F₀.all_eq F.all_eq)) _ ≪≫
    Bicategory.whiskerLeftIso _
      (TensorObj.tensorConstCongr (conjId (carryComp E E' i F.obj_eq F₀.obj_eq))
          (F.copyEvIso F₀ i j k s) ≪≫
        conjTensor F.right F₀.right F₀.unitRight F.unitRight (𝟙 y) (F₀.copyEv k s)
          (carryTensor E F.right F₀.right F.right_eq F₀.right_eq
            F.obj_eq F₀.obj_eq F.copyFold_eq F₀.copyFold_eq F.all_eq F₀.all_eq)
          (carryTensor E' F₀.unitRight F.unitRight F₀.unitRight_eq F.unitRight_eq
            F₀.obj_eq F.obj_eq F₀.unit_eq F.unit_eq F₀.obj_eq F.obj_eq)) ≪≫
    conjComp (carryComp E' E j.symm F₀.all_eq F.all_eq).symm

include F in
/-- Bending before the pairing beside any pair with the object in second place is an
equivalence. -/
theorem isEquivalence_bendBefore {k : m ⟶ o} (hk : IsEvaluation F.pairing k)
    {a c : LabelBicat hC oneLabel} (w : TensorObj hC a x c) :
    (TensorObj.bendBefore w F.pairing k).IsEquivalence := by
  have sub : ∀ {l : SegalGamma} {f : threeLabel ⟶ l} {g : l ⟶ oneLabel} {h : threeLabel ⟶ oneLabel}
      {d : LabelBicat hC oneLabel}, f ≫ g = h → (labelMap hC h).obj P = d →
        (labelMap hC g).obj ((labelMap hC f).obj P) = d :=
    fun e he => (labelMap_obj_comp hC e P).symm.trans he
  let pB : TensorObj hC o x' x' := ⟨(labelMap hC (SegalGamma.ofFun ![0, 2, 0])).obj P,
    sub (SegalGamma.hom_ext (by decide +revert)) F.unit_eq,
    sub (SegalGamma.hom_ext (by decide +revert)) F.dual_eq,
    sub (SegalGamma.hom_ext (by decide +revert)) F.dual_eq⟩
  let pBm : TensorObj hC o m m := ⟨(labelMap hC (SegalGamma.ofFun ![2, 2, 0])).obj P,
    sub (SegalGamma.hom_ext (by decide +revert)) F.unit_eq,
    sub (SegalGamma.hom_ext (by decide +revert)) F.fold_eq,
    sub (SegalGamma.hom_ext (by decide +revert)) F.fold_eq⟩
  let pbo : TensorObj hC o o o := ⟨(labelMap hC (SegalGamma.ofFun ![0, 0, 0])).obj P,
    sub (SegalGamma.hom_ext (by decide +revert)) F.unit_eq,
    sub (SegalGamma.hom_ext (by decide +revert)) F.unit_eq,
    sub (SegalGamma.hom_ext (by decide +revert)) F.unit_eq⟩
  let z : TripleObj hC o x' x := ⟨(labelMap hC (SegalGamma.ofFun ![3, 2, 0])).obj P,
    sub (SegalGamma.hom_ext (by decide +revert)) F.unit_eq,
    sub (SegalGamma.hom_ext (by decide +revert)) F.dual_eq,
    sub (SegalGamma.hom_ext (by decide +revert)) F.obj_eq⟩
  have hz : TripleObj.Bracketing z pB F.pairing F.pairing pBm :=
    ⟨(labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) P).symm,
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) P).symm.trans F.pairing_eq,
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) P).symm.trans F.pairing_eq,
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) P).symm⟩
  refine hk.isEquivalence_bendBefore w F.pairing hz (pbo := pbo) (jb := 𝟙 o) (isInvertible_id o)
    ((TensorObj.unitLeftIso
      (o := (labelMap hC (SegalGamma.ofFun (m' := 0) ![0, 0, 0])).obj P) pBm pbo ?_ ?_ ?_ ?_
      ?_).app k).symm
  · exact (congrArg (labelMap hC inrLabel).obj F.fold_eq.symm).trans
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) P).symm
  · exact (congrArg (labelMap hC inrLabel).obj F.unit_eq.symm).trans
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) P).symm
  · exact (congrArg (labelMap hC (gammaToZero 1)).obj F.fold_eq.symm).trans
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) P).symm
  · exact (congrArg (labelMap hC (gammaToZero 1)).obj F.unit_eq.symm).trans
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) P).symm
  · exact sub (SegalGamma.hom_ext (by decide +revert)) F.unit_eq

end TwistFrame

/-- The data of a Serre twist in a frame: an evaluation with a left adjoint, an invertible
identification of the copy with the object and of the object with `a`, and the endomorphism `S` of
`a` which the snake is. -/
structure TwistFrame.HasTwist {P : LabelBicat hC threeLabel}
    {x x' x₂ o m q t : LabelBicat hC oneLabel} (F : TwistFrame P x x' x₂ o m q t) (L : o ⟶ m)
    (k : m ⟶ o) (s : x₂ ⟶ x) {a : LabelBicat hC oneLabel} (e : x ⟶ a) (S : a ⟶ a) : Prop where
  adjunction : Nonempty (L ⊣ k)
  isEvaluation : IsEvaluation F.pairing k
  isInvertible_copy : IsInvertible s
  isInvertible_obj : IsInvertible e
  twist_iso : Nonempty (F.twist L k s ≫ e ≅ s ≫ e ≫ S)

/-- An endomorphism is a Serre twist when in some frame it is the snake of a left adjoint of an
evaluation. -/
def IsSerreTwist (a : LabelBicat hC oneLabel) (S : a ⟶ a) : Prop :=
  ∃ (P : LabelBicat hC threeLabel) (x x' x₂ o m q t : LabelBicat hC oneLabel)
    (F : TwistFrame P x x' x₂ o m q t) (L : o ⟶ m) (k : m ⟶ o) (s : x₂ ⟶ x) (e : x ⟶ a),
    F.HasTwist L k s e S

/-- **A Serre twist may be read in every frame joined to its own.** -/
theorem TwistFrame.exists_moved {P P₀ : LabelBicat hC threeLabel}
    {x x' x₂ o m q t y y' y₂ o₀ n r t₀ : LabelBicat hC oneLabel}
    (F : TwistFrame P x x' x₂ o m q t) (F₀ : TwistFrame P₀ y y' y₂ o₀ n r t₀) {L : o₀ ⟶ n}
    {k : n ⟶ o₀} {s : y₂ ⟶ y} {a : LabelBicat hC oneLabel} {e : y ⟶ a} {S : a ⟶ a}
    (h : F₀.HasTwist L k s e S) {E : P ⟶ P₀} (hE : IsInvertible E) :
    ∃ (L' : o ⟶ m) (k' : m ⟶ o) (s' : x₂ ⟶ x) (e' : x ⟶ a), F.HasTwist L' k' s' e' S := by
  obtain ⟨E', ⟨i⟩, ⟨j⟩⟩ := hE
  obtain ⟨⟨adj⟩, hev, hs, he, ⟨ht⟩⟩ := h
  have hi : ∀ {v : threeLabel ⟶ oneLabel} {a b : LabelBicat hC oneLabel}
      (ha : (labelMap hC v).obj P = a) (hb : (labelMap hC v).obj P₀ = b),
      IsInvertible (carry E ha hb) ∧ IsInvertible (carry E' hb ha) := fun ha hb =>
    ⟨⟨carry E' hb ha, ⟨carryComp E E' i ha hb⟩, ⟨(carryComp E' E j.symm hb ha).symm⟩⟩,
      ⟨carry E ha hb, ⟨carryComp E' E j.symm hb ha⟩, ⟨(carryComp E E' i ha hb).symm⟩⟩⟩
  let ec := carry E F.obj_eq F₀.obj_eq
  refine ⟨carry E F.unit_eq F₀.unit_eq ≫ L ≫ carry E' F₀.fold_eq F.fold_eq,
    carry E F.fold_eq F₀.fold_eq ≫ k ≫ carry E' F₀.unit_eq F.unit_eq,
    carry E F.copy_eq F₀.copy_eq ≫ s ≫ carry E' F₀.obj_eq F.obj_eq, ec ≫ e, ⟨?_, ?_,
      (hi F.copy_eq F₀.copy_eq).1.comp (hs.comp (hi F.obj_eq F₀.obj_eq).2),
      (hi F.obj_eq F₀.obj_eq).1.comp he, ?_⟩⟩
  · obtain ⟨adju⟩ := Bicategory.nonempty_adjunction_of_iso_id
      (carryComp E E' i F.unit_eq F₀.unit_eq) (carryComp E' E j.symm F₀.unit_eq F.unit_eq).symm
    obtain ⟨adjm⟩ := Bicategory.nonempty_adjunction_of_iso_id
      (carryComp E' E j.symm F₀.fold_eq F.fold_eq) (carryComp E E' i F.fold_eq F₀.fold_eq).symm
    exact ⟨(adju.comp (adj.comp adjm)).ofIsoRight (α_ _ _ _)⟩
  · refine hev.of_iso F.pairing (fy := carry E' F₀.dual_eq F.dual_eq)
      (fx := carry E' F₀.obj_eq F.obj_eq) (j := carry E F.unit_eq F₀.unit_eq)
      (hi F.dual_eq F₀.dual_eq).2 (hi F.obj_eq F₀.obj_eq).2 (hi F.unit_eq F₀.unit_eq).1 ?_
    exact (Bicategory.rightUnitor _).symm ≪≫
      Bicategory.whiskerLeftIso k (carryComp E' E j.symm F₀.unit_eq F.unit_eq) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ (Bicategory.leftUnitor _).symm ≪≫
      Bicategory.whiskerRightIso (carryComp E' E j.symm F₀.fold_eq F.fold_eq) _ ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerRightIso (carryTensor E' F₀.pairing F.pairing F₀.pairing_eq F.pairing_eq
        F₀.dual_eq F.dual_eq F₀.obj_eq F.obj_eq F₀.fold_eq F.fold_eq).symm _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm
  · exact ⟨Bicategory.whiskerRightIso (F.twistIso F₀ i j L k s) _ ≪≫
      Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ ((Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (carryComp E' E j.symm F₀.obj_eq F.obj_eq).symm e ≪≫
          Bicategory.leftUnitor e) ≪≫ ht ≪≫
        Bicategory.whiskerLeftIso s ((Bicategory.leftUnitor _).symm ≪≫
          Bicategory.whiskerRightIso (carryComp E' E j.symm F₀.obj_eq F.obj_eq) _ ≪≫
          Bicategory.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm) ≪≫
        (Bicategory.associator _ _ _).symm) ≪≫ (Bicategory.associator _ _ _).symm⟩

end CobordismLow.DimensionTwo.DualPart
