import Canon.FusionFieldTheory.Proofs.Caps.SerreTwist

/-!
# The Serre twist of the unit

All components of an image of an object over no labels are units, and the images of its identity
form a duality whose twist is the identity.

## Main results

* `CobordismLow.DimensionTwo.DualPart.TwistFrame.isSerreTwist_of_unit`: a frame of units.
* `CobordismLow.DimensionTwo.DualPart.isSerreTwist_unit`
-/

universe u

open CategoryTheory HigherCat
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  (o : LabelBicat hC noLabel)

section Images

variable {a b c a' b' c' : LabelBicat hC oneLabel}
  (ha : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = a)
  (hb : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = b)
  (hc : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = c)

/-- The image of the identity over no labels, between two names of the unit. -/
def unitArr : a ⟶ b := (labelHom hC (SegalGamma.unitHom oneLabel) ha hb).obj (𝟙 o)

/-- The images of the identity compose. -/
def unitArrComp : unitArr o ha hb ≫ unitArr o hb hc ≅ unitArr o ha hc :=
  ((labelHomCompNat hC (SegalGamma.unitHom oneLabel) ha hb hc).app (𝟙 o, 𝟙 o)).symm ≪≫
    (labelHom hC (SegalGamma.unitHom oneLabel) ha hc).mapIso (Bicategory.leftUnitor _)

/-- The images of the identity are inverse to each other. -/
def unitArrId : 𝟙 a ≅ unitArr o ha hb ≫ unitArr o hb ha :=
  (labelHomId hC (SegalGamma.unitHom oneLabel) ha).symm ≪≫ (unitArrComp o ha hb ha).symm

/-- The images of the identity are invertible. -/
theorem isInvertible_unitArr : IsInvertible (unitArr o ha hb) :=
  ⟨unitArr o hb ha, ⟨unitArrId o ha hb⟩, ⟨(unitArrId o hb ha).symm⟩⟩

variable {ha hb hc} (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c')
  {ha' : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = a'}
  {hb' : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = b'}
  {hc' : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = c'}

/-- The images of the identity tensor to one. -/
def unitArrTensor (hw : (labelMap hC (SegalGamma.unitHom twoLabel)).obj o = w.pair)
    (hw' : (labelMap hC (SegalGamma.unitHom twoLabel)).obj o = w'.pair) :
    (TensorObj.tensor w w').obj (unitArr o ha ha', unitArr o hb hb') ≅ unitArr o hc hc' :=
  (TensorObj.labelIso w w' (g := SegalGamma.unitHom twoLabel)
    (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
    (SegalGamma.hom_ext (by decide +revert)) hw hw' ha ha' hb hb' hc hc').app (𝟙 o)

end Images

/-- The images of the identity are endomorphisms isomorphic to identities. -/
theorem nonempty_id_iso_unitArr {a : LabelBicat hC oneLabel}
    (ha : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = a) :
    Nonempty (𝟙 a ≅ unitArr o ha ha) :=
  ⟨(labelHomId hC (SegalGamma.unitHom oneLabel) ha).symm⟩

section Snakes

variable {a b c a' b' c' : LabelBicat hC oneLabel}
  {ha : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = a}
  {hb : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = b}
  {ha' : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = a'}
  {hb' : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = b'}

/-- A tensor product of images of the identity is invertible. -/
theorem isInvertible_tensor_unitArr
    (hc : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = c)
    (hc' : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = c')
    (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c')
    (hw : (labelMap hC (SegalGamma.unitHom twoLabel)).obj o = w.pair)
    (hw' : (labelMap hC (SegalGamma.unitHom twoLabel)).obj o = w'.pair)
    {f : a ⟶ a'} (i : Nonempty (f ≅ unitArr o ha ha'))
    {g : b ⟶ b'} (j : Nonempty (g ≅ unitArr o hb hb')) :
    IsInvertible ((TensorObj.tensor w w').obj (f, g)) := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  exact IsInvertible.of_iso (isInvertible_unitArr o hc hc')
    (TensorObj.tensorConstCongr i j ≪≫ unitArrTensor o w w' hw hw').symm

variable {P : LabelBicat hC threeLabel} {x x' x₂ e m q t : LabelBicat hC oneLabel}

/-- The snake of images of the identity in a frame of units is the identity. -/
theorem TwistFrame.isSerreTwist_of_unit (F : TwistFrame P x x' x₂ e m q t)
    (hP : (labelMap hC (SegalGamma.unitHom threeLabel)).obj o = P)
    (hev : ∀ hm he, IsEvaluation F.pairing (unitArr o hm he : m ⟶ e)) :
    IsSerreTwist ((labelMap hC (SegalGamma.unitHom oneLabel)).obj o) (𝟙 _) := by
  have img : ∀ {k : SegalGamma} (g : threeLabel ⟶ k),
      (labelMap hC (SegalGamma.unitHom k)).obj o = (labelMap hC g).obj P := fun g =>
    (labelMap_obj_comp hC (SegalGamma.hom_zero_ext _ _) o).trans (congrArg _ hP)
  have hx := (img _).trans F.obj_eq
  have hx' := (img _).trans F.dual_eq
  have hx₂ := (img _).trans F.copy_eq
  have he := (img _).trans F.unit_eq
  have hm := (img _).trans F.fold_eq
  have hq := (img _).trans F.copyFold_eq
  have ht := (img _).trans F.all_eq
  obtain ⟨ix⟩ := nonempty_id_iso_unitArr o hx
  obtain ⟨ix'⟩ := nonempty_id_iso_unitArr o hx'
  obtain ⟨ix₂⟩ := nonempty_id_iso_unitArr o hx₂
  have c : F.copyEv (unitArr o hm he) (unitArr o hx₂ hx) ≅ unitArr o hq he :=
    Bicategory.whiskerRightIso
      (TensorObj.tensorConstCongr ix' (Iso.refl _) ≪≫
        unitArrTensor o F.copyPairing F.pairing (hc := hq) (hc' := hm)
          ((img _).trans F.copyPairing_eq) ((img _).trans F.pairing_eq)) _ ≪≫
      unitArrComp o _ _ _
  have τ : F.twist (unitArr o he hm) (unitArr o hm he) (unitArr o hx₂ hx) ≅
      unitArr o hx₂ hx :=
    Bicategory.whiskerRightIso
      (TensorObj.tensorConstCongr (Iso.refl _) ix₂ ≪≫
        unitArrTensor o F.unitLeft F.left (hc := hx₂) (hc' := ht)
          ((img _).trans F.unitLeft_eq) ((img _).trans F.left_eq)) _ ≪≫
    Bicategory.whiskerLeftIso _
      (TensorObj.tensorConstCongr ix c ≪≫
        unitArrTensor o F.right F.unitRight (hc := ht) (hc' := hx)
          ((img _).trans F.right_eq) ((img _).trans F.unitRight_eq)) ≪≫
    unitArrComp o _ _ _
  refine ⟨_, _, _, _, _, _, _, _, F, unitArr o he hm, unitArr o hm he, unitArr o hx₂ hx,
    unitArr o hx rfl, ⟨?_, hev hm he, isInvertible_unitArr o _ _, isInvertible_unitArr o _ _,
      ⟨?_⟩⟩⟩
  · exact Bicategory.nonempty_adjunction_of_iso_id (unitArrId o _ _) (unitArrId o _ _).symm
  · exact Bicategory.whiskerRightIso τ _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.rightUnitor _).symm

end Snakes

/-- The unit over six labels. -/
abbrev unitPoint : LabelBicat hC sixLabel :=
  (labelMap hC (SegalGamma.unitHom sixLabel)).obj o

/-- Every image of the unit over six labels is a unit. -/
theorem unit_eq_img {k : SegalGamma} (g : sixLabel ⟶ k) :
    (labelMap hC (SegalGamma.unitHom k)).obj o = (labelMap hC g).obj (unitPoint o) :=
  labelMap_obj_comp hC (SegalGamma.hom_ext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (SegalGamma.unitHom sixLabel ≫ g).hom.map_point.trans
      (SegalGamma.unitHom k).hom.map_point.symm) o

/-- Every component of the unit over six labels is a unit. -/
theorem unit_eq_component (v : Fin 6 → Fin 2) :
    (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = img (unitPoint o) v :=
  unit_eq_img o (SegalGamma.ofFun v)

/-- Every pair of components of the unit over six labels is a pair of units. -/
theorem unit_eq_pairAt (v : Fin 6 → Fin 3) {a b c : Fin 6 → Fin 2} {ea eb ec} :
    (labelMap hC (SegalGamma.unitHom twoLabel)).obj o =
      (pairAt (unitPoint o) v ea eb ec : TensorObj hC (img (unitPoint o) a) (img (unitPoint o) b)
        (img (unitPoint o) c)).pair :=
  unit_eq_img o _

/-- The trivial duality on units. -/
def unitData : BendData (unitPoint o) where
  coev := unitArr o (unit_eq_component o _) (unit_eq_component o _)
  ev := unitArr o (unit_eq_component o _) (unit_eq_component o _)
  coev' := unitArr o (unit_eq_component o _) (unit_eq_component o _)

/-- The zigzags of the trivial duality are invertible. -/
theorem isInvertible_zigzags_unitData :
    IsInvertible (unitData o).leftZigzag ∧ IsInvertible (unitData o).rightZigzag := by
  constructor
  · rw [BendData.leftZigzag, BendData.coevSide, BendData.evSide]
    refine IsInvertible.comp
      (isInvertible_tensor_unitArr o (ha := ?_) (hb := ?_) (ha' := ?_) (hb' := ?_)
          ?_ ?_ _ _ ?_ ?_ ?_
        ?_)
      (isInvertible_tensor_unitArr o (ha := ?_) (hb := ?_) (ha' := ?_) (hb' := ?_)
          ?_ ?_ _ _ ?_ ?_ ?_
        ?_)
    all_goals first
      | exact unit_eq_component o _
      | exact unit_eq_pairAt o _
      | exact nonempty_id_iso_unitArr o (unit_eq_component o _)
      | exact ⟨Iso.refl _⟩
  · rw [BendData.rightZigzag]
    refine IsInvertible.comp
      (isInvertible_tensor_unitArr o (ha := ?_) (hb := ?_) (ha' := ?_) (hb' := ?_)
          ?_ ?_ _ _ ?_ ?_ ?_
        ?_)
      (isInvertible_tensor_unitArr o (ha := ?_) (hb := ?_) (ha' := ?_) (hb' := ?_)
          ?_ ?_ _ _ ?_ ?_ ?_
        ?_)
    all_goals first
      | exact unit_eq_component o _
      | exact unit_eq_pairAt o _
      | exact nonempty_id_iso_unitArr o (unit_eq_component o _)
      | exact ⟨Iso.refl _⟩

/-- The frame on the components of the unit. -/
def unitFrame : TwistFrame
    ((labelMap hC (SegalGamma.ofFun ![0, 0, 3, 2, 1, 0])).obj (unitPoint o))
    (imgX' (unitPoint o)) (imgY (unitPoint o)) (imgX (unitPoint o)) (imgU (unitPoint o))
    (img (unitPoint o) ![0, 0, 0, 1, 1, 0]) (img (unitPoint o) ![0, 0, 1, 1, 0, 0])
    (img (unitPoint o) ![0, 0, 1, 1, 1, 0]) where
  pairing := pairYX' _
  copyPairing := pairAt _ ![0, 0, 2, 1, 0, 0]
  unitLeft := pairAt _ ![0, 0, 2, 0, 0, 0]
  left := pairAt _ ![0, 0, 2, 1, 1, 0]
  right := pairAt _ ![0, 0, 2, 2, 1, 0]
  unitRight := pairAt _ ![0, 0, 0, 0, 1, 0]
  obj_eq := img_comp _
  dual_eq := img_comp _
  copy_eq := img_comp _
  unit_eq := img_comp _
  fold_eq := img_comp _
  copyFold_eq := img_comp _
  all_eq := img_comp _
  pairing_eq := img_comp _
  copyPairing_eq := img_comp _
  unitLeft_eq := img_comp _
  left_eq := img_comp _
  right_eq := img_comp _
  unitRight_eq := img_comp _

/-- **The identity is a Serre twist of the unit.** -/
theorem isSerreTwist_unit :
    IsSerreTwist ((labelMap hC (SegalGamma.unitHom oneLabel)).obj o) (𝟙 _) := by
  obtain ⟨hl, hr⟩ := isInvertible_zigzags_unitData o
  exact (unitFrame o).isSerreTwist_of_unit o (unit_eq_img o _) fun _ _ =>
    (unitData o).isEvaluation hl hr

end CobordismLow.DimensionTwo.DualPart
