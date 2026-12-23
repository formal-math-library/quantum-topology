import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ElbowEvaluations
import Canon.FusionFieldTheory.Proofs.Caps.AdjointElbows
import Canon.FusionFieldTheory.Proofs.Caps.SerreTwist

/-!
# Serre twists in theories of lists

Theories of lists whose 1-morphisms are adjointable give Serre twists of their value at the
positive point, and when all of those are trivial the cup is left adjoint to the cap.

## Main results

* `CobordismLow.DimensionTwo.DualPart.TwistFrame.nonempty_iso_of_twist`: the snake determines
  the 1-morphism into the pair.
* `CobordismLow.Slices.exists_isSerreTwist`, `hasAdjointElbows_of_isSerreTwist`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionOne (Lists.Family Lists.Name Lists.posName)
open CobordismLow.DimensionOne.Lists (Pt upAt downAt faceLevels upSnake upLower upUpper capFamily
  capPoints singleStrand singlePoint listsDiagram)
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

universe u

/-- **The snake determines the 1-morphism into the pair.** -/
theorem TwistFrame.nonempty_iso_of_twist {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}
    {hC : IsSymmetricMonoidalComplete C} {P : LabelBicat hC threeLabel}
    {x x' x₂ o m q t : LabelBicat hC oneLabel} (F : TwistFrame P x x' x₂ o m q t) {k : m ⟶ o}
    (hk : IsEvaluation F.pairing k) {s : x₂ ⟶ x} (hs : IsInvertible s) {L L' : o ⟶ m}
    (i : F.twist L k s ≅ F.twist L' k s) : Nonempty (L ≅ L') := by
  obtain ⟨s', ⟨j₁⟩, ⟨j₂⟩⟩ := hs
  have hev : IsEvaluation F.copyPairing (F.copyEv k s) :=
    hk.of_iso F.copyPairing (fy := 𝟙 x') (fx := s') (j := 𝟙 o) (isInvertible_id _)
      ⟨s, ⟨j₂.symm⟩, ⟨j₁.symm⟩⟩ (isInvertible_id _)
      ((Bicategory.leftUnitor k).symm ≪≫
        Bicategory.whiskerRightIso ((TensorObj.idIso F.pairing).symm ≪≫
          TensorObj.tensorConstCongr (Bicategory.leftUnitor (𝟙 x')).symm j₂.symm ≪≫
          (TensorObj.interchangeApp F.pairing F.copyPairing F.pairing (𝟙 x') s' (𝟙 x') s).symm) k ≪≫
        Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.rightUnitor _).symm)
  let pB : TensorObj hC x x' m :=
    ⟨(labelMap hC (SegalGamma.ofFun ![1, 2, 0])).obj P,
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) P).symm.trans F.obj_eq,
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) P).symm.trans F.dual_eq,
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) P).symm.trans F.fold_eq⟩
  let z : TripleObj hC x x' x₂ := ⟨P, F.obj_eq, F.dual_eq, F.copy_eq⟩
  have hz : TripleObj.Bracketing z pB F.left F.copyPairing F.right :=
    ⟨rfl, F.left_eq, F.copyPairing_eq, F.right_eq⟩
  have := hev.isEquivalence_bendBefore F.unitLeft F.left hz (pbo := F.unitRight)
    (isInvertible_id x) (Iso.refl _)
  exact ⟨(TensorObj.bendBefore F.unitLeft F.left
    ((TensorObj.tensor F.right F.unitRight).obj (𝟙 x, F.copyEv k s))).preimageIso i⟩

/-- A composite through the pairing beside the copy is the pairing read on the copy. -/
theorem TwistFrame.nonempty_iso_copyEv {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}
    {hC : IsSymmetricMonoidalComplete C} {P : LabelBicat hC threeLabel}
    {x x' x₂ o m q t : LabelBicat hC oneLabel} (F : TwistFrame P x x' x₂ o m q t) {k l : m ⟶ o}
    {r s : x₂ ⟶ x} {e e' : q ⟶ o} {f : q ⟶ m} {y : x' ⟶ x'} (hl : l = k) (hr : r = s)
    (he : e' = e) (c : e ≅ f ≫ l)
    (p : (TensorObj.tensor F.copyPairing F.pairing).obj (y, r) ≅ f) (i : y ≅ 𝟙 x') :
    Nonempty (e' ≅ F.copyEv k s) := by
  subst hl hr he
  exact ⟨c ≪≫ Bicategory.whiskerRightIso
    (p.symm ≪≫ (TensorObj.tensor _ _).mapIso (Iso.prod i (Iso.refl _))) _⟩

/-- A pairing is an evaluation when the one read on the copy by an invertible 1-morphism is. -/
theorem TwistFrame.isEvaluation_pairing {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}
    {hC : IsSymmetricMonoidalComplete C} {P : LabelBicat hC threeLabel}
    {x x' x₂ o m q t : LabelBicat hC oneLabel} (F : TwistFrame P x x' x₂ o m q t) {k : m ⟶ o}
    {s : x₂ ⟶ x} {e : q ⟶ o} (hs : IsInvertible s) (he : IsEvaluation F.copyPairing e)
    (i : e ≅ F.copyEv k s) : IsEvaluation F.pairing k :=
  he.of_iso F.pairing (isInvertible_id x') hs (isInvertible_id o)
    (i ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.rightUnitor k).symm)

variable {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (z : Slices.forgetLast ⋙ listsDiagram ⟶ Z) {n : Fin 5 → Lists.Name} (hn : Function.Injective n)

/-- A strand beside a point of the cap, then the cap. -/
def renameCap {a a' b : Lists.Name} (hab : a ≠ b) (hab' : a' ≠ b) : Lists.Family 1 2 :=
  DimensionOne.Lists.Family.ofVec ![[upAt 0 a', upAt 1 a, downAt 1 b, downAt 0 b]]
    (Fin.forall_fin_one.2 ⟨⟨0, 0, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
    (by simp [DimensionOne.Lists.site, hab, hab'])

/-- The two strands of `renameCap`. -/
def renameStrands {a a' b : Lists.Name} (hab : a ≠ b) (hab' : a' ≠ b) : Lists.Family 2 1 :=
  DimensionOne.Lists.Family.ofVec ![[upAt 0 a', upAt 1 a], [downAt 1 b, downAt 0 b]]
    (Fin.forall_fin_two.2
      ⟨⟨⟨0, 2, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩,
        ⟨⟨2, 0, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩⟩)
    (by simp [DimensionOne.Lists.site, hab, hab'])

/-- The frame of the first point, its dual and the copy in the five named points. -/
def listFrame : TwistFrame
    ((labelMap hZ (SegalGamma.ofFun ![0, 0, 1, 2, 3, 0])).obj (positivePoint hn hZ z))
    (imgX (positivePoint hn hZ z)) (imgY (positivePoint hn hZ z))
    (imgX' (positivePoint hn hZ z)) (imgU (positivePoint hn hZ z))
    (img (positivePoint hn hZ z) ![0, 0, 1, 1, 0, 0])
    (img (positivePoint hn hZ z) ![0, 0, 0, 1, 1, 0])
    (img (positivePoint hn hZ z) ![0, 0, 1, 1, 1, 0]) where
  pairing := pairAt _ ![0, 0, 2, 1, 0, 0]
  copyPairing := pairYX' _
  unitLeft := pairUX' _
  left := pairXYWithX' _
  right := pairXWithYX' _
  unitRight := pairXU _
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

set_option smartUnfolding false in
/-- The cap of the first two names starts at the fold of their points, where their cup ends. -/
theorem familyObj_capFamily_source : familyObj hZ z
    ((capFamily (hn.ne (by decide : (0 : Fin 5) ≠ 1))).pull some (faceLevels 0 1)) =
      img (positivePoint hn hZ z) ![0, 0, 1, 1, 0, 0] :=
  (congrArg (familyObj hZ z) (DimensionOne.Lists.capFamily_face_one.trans
    (Slices.cupFamily_face_zero (hn.ne (by decide : (0 : Fin 5) ≠ 1))).symm)).trans
      (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))

set_option smartUnfolding false in
/-- The cap of the first two names. -/
def listCap : img (positivePoint hn hZ z) ![0, 0, 1, 1, 0, 0] ⟶ imgU (positivePoint hn hZ z) :=
  familyArr hZ z (capFamily (hn.ne (by decide : (0 : Fin 5) ≠ 1)))
    (familyObj_capFamily_source hZ z hn)
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))

set_option smartUnfolding false in
/-- The strand from the copy to the first point. -/
def listStrand : imgX' (positivePoint hn hZ z) ⟶ imgX (positivePoint hn hZ z) :=
  familyArr hZ z (singleStrand true (n 2) (n 0))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))

/-- Two halves of a snake compose to its straight component. -/
theorem nonempty_iso_of_snake (σ : Lists.Family 1 2) {a a' : Lists.Name}
    (h₁ : σ.pull some (faceLevels 1 1) = singleStrand true a a')
    {A B D : LabelBicat hZ oneLabel} {f : A ⟶ B} {g : B ⟶ D} {hA hB hB' hD}
    (i : Nonempty (f ≅ familyArr hZ z (σ.pull some (faceLevels 1 2)) hA hB))
    (i' : Nonempty (g ≅ familyArr hZ z (σ.pull some (faceLevels 1 0)) hB' hD)) {hA' hD'} :
    Nonempty (f ≫ g ≅ (familyArr hZ z (singleStrand true a a') hA' hD' : A ⟶ D)) := by
  obtain ⟨i⟩ := i
  obtain ⟨i'⟩ := i'
  obtain ⟨e⟩ := nonempty_familyArr_comp_iso hZ z σ rfl rfl h₁ (hA := hA) (hB := hB) (hB' := hB')
    (hD := hD) (hA' := hA') (hD' := hD')
  exact ⟨Bicategory.whiskerRightIso i g ≪≫ Bicategory.whiskerLeftIso _ i' ≪≫ e.symm⟩

set_option smartUnfolding false in
/-- The cap of the copy is the cap after the strand. -/
theorem nonempty_positiveData_ev_iso :
    Nonempty ((positiveData hn hZ z).ev ≅
      (listFrame hZ z hn).copyEv (listCap hZ z hn) (listStrand hZ z hn)) := by
  have hab : n 0 ≠ n 1 := hn.ne (by decide)
  have hab' : n 2 ≠ n 1 := hn.ne (by decide)
  have hmid : familyObj hZ z (((renameCap hab hab').pull some (faceLevels 1 2)).pull some
      (faceLevels 0 0)) = img (positivePoint hn hZ z) ![0, 0, 1, 1, 0, 0] := by
    refine (congrArg (familyObj hZ z) ?_).trans (familyObj_capFamily_source hZ z hn)
    rw [renameCap, DimensionOne.Lists.Family.pull_pull]
    exact DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)
  obtain ⟨i⟩ := nonempty_strand_id_iso hZ z false (n 1) (A := imgY (positivePoint hn hZ z))
    ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
      (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))
  obtain ⟨p⟩ := nonempty_tensor_familyArr_iso hZ z (listFrame hZ z hn).copyPairing
    (listFrame hZ z hn).pairing (renameStrands hab hab') (SegalGamma.ofFun ![2, 1])
    (F₀ := singleStrand false (n 1) (n 1)) (F₁ := singleStrand true (n 2) (n 0))
    (H := (renameCap hab hab').pull some (faceLevels 1 2))
    (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
    (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
    (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    (hA := (congrArg (familyObj hZ z) (DimensionOne.Lists.singleStrand_faces _ _ _).1).trans
      ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
        (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))))
    (hA' := (congrArg (familyObj hZ z) (DimensionOne.Lists.singleStrand_faces _ _ _).2).trans
      ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
        (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))))
    (hB := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hD := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hD' := hmid)
  obtain ⟨c⟩ := nonempty_familyArr_comp_iso hZ z (renameCap hab hab') rfl
    (F' := capFamily hab) (F'' := capFamily hab')
    (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
    (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
    (A := img (positivePoint hn hZ z) ![0, 0, 0, 1, 1, 0]) (D := imgU (positivePoint hn hZ z))
    (hA := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB := hmid)
    (hB' := familyObj_capFamily_source hZ z hn)
    (hD := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hA' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hD' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
  refine (listFrame hZ z hn).nonempty_iso_copyEv ?_ ?_ ?_ c p i <;> rfl

/-- The cap of the first two names is an evaluation. -/
theorem isEvaluation_listCap : IsEvaluation (listFrame hZ z hn).pairing (listCap hZ z hn) := by
  obtain ⟨i⟩ := nonempty_positiveData_ev_iso hZ z hn
  exact (listFrame hZ z hn).isEvaluation_pairing
    (isInvertible_familyArr_strand hZ z true (n 2) (n 0))
    ((positiveData hn hZ z).isEvaluation (isInvertible_leftZigzag_positiveData hn hZ z)
      (isInvertible_rightZigzag_positiveData hn hZ z)) i

set_option smartUnfolding false in
/-- The snake of the cup is the strand. -/
theorem nonempty_twist_coev_iso : Nonempty ((listFrame hZ z hn).twist (positiveData hn hZ z).coev
    (listCap hZ z hn) (listStrand hZ z hn) ≅ listStrand hZ z hn) := by
  obtain ⟨e⟩ := nonempty_positiveData_ev_iso hZ z hn
  rw [TwistFrame.twist]
  have hab : n 2 ≠ n 1 := hn.ne (by decide)
  have hac : n 2 ≠ n 0 := hn.ne (by decide)
  have hbc : n 1 ≠ n 0 := hn.ne (by decide)
  refine nonempty_iso_of_snake hZ z (upSnake hab hac hbc) DimensionOne.Lists.upSnake_face_one
    (hA := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB' := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hD := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl)) ?_ ?_
  · obtain ⟨i⟩ := nonempty_strand_id_iso hZ z true (n 2) (A := imgX' (positivePoint hn hZ z))
      ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
        (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))
    obtain ⟨j⟩ := nonempty_tensor_familyArr_iso hZ z (listFrame hZ z hn).unitLeft
      (listFrame hZ z hn).left (upLower hab hac hbc) (SegalGamma.ofFun ![2, 1])
      (F₀ := cupFamily hbc) (F₁ := singleStrand true (n 2) (n 2))
      (H := (upSnake hab hac hbc).pull some (faceLevels 1 2))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hA := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hA' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    refine ⟨(TensorObj.tensor _ _).mapIso (Iso.prod (eqToIso ?_) i.symm) ≪≫ j⟩
    rfl
  · obtain ⟨i⟩ := nonempty_strand_id_iso hZ z true (n 0) (A := imgX (positivePoint hn hZ z))
      ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
        (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))
    obtain ⟨j⟩ := nonempty_tensor_familyArr_iso hZ z (listFrame hZ z hn).right
      (listFrame hZ z hn).unitRight (upUpper hab hac hbc) (SegalGamma.ofFun ![2, 1])
      (F₀ := singleStrand true (n 0) (n 0)) (F₁ := capFamily hab)
      (H := (upSnake hab hac hbc).pull some (faceLevels 1 0))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hB := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hB' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    refine ⟨(TensorObj.tensor _ _).mapIso (Iso.prod i.symm (e.symm ≪≫ eqToIso ?_)) ≪≫ j⟩
    rfl

/-- Adjunctions of values of families do not depend on the names of their objects. -/
theorem nonempty_adjunction_familyArr_congr {F G : Lists.Family 1 1}
    {A B A' B' : LabelBicat hZ oneLabel} {hA hB hC hD hA' hB' hC' hD'} (eA : A = A') (eB : B = B')
    (adj : (familyArr hZ z F hA hB : A ⟶ B) ⊣ (familyArr hZ z G hC hD : B ⟶ A)) :
    Nonempty ((familyArr hZ z F hA' hB' : A' ⟶ B') ⊣ (familyArr hZ z G hC' hD' : B' ⟶ A')) := by
  subst eA eB
  exact ⟨adj⟩

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLow.Slices

open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (hadj : ∀ f : Bridge.levelPoint (labelCells Z 1) 1, IsAdjointable (labelCells Z 1) f)
  {x : Bridge.levelPoint (labelCells Z 1) 0}

include hadj in
/-- The five named points give a Serre twist read in their frame. -/
theorem exists_hasTwist_listFrame (z : forgetLast ⋙ listsDiagram ⟶ Z) {n : Fin 5 → Lists.Name}
    (hn : Function.Injective n)
    (hz : SSet.π₀.mk (familyValue z (singlePoint true Lists.posName)) = SSet.π₀.mk x) :
    ∃ (L : imgU (positivePoint hn hZ z) ⟶ img (positivePoint hn hZ z) ![0, 0, 1, 1, 0, 0])
      (e : imgX (positivePoint hn hZ z) ⟶ (⟨x⟩ : LabelBicat hZ oneLabel))
      (S : (⟨x⟩ : LabelBicat hZ oneLabel) ⟶ ⟨x⟩),
      (listFrame hZ z hn).HasTwist L (listCap hZ z hn) (listStrand hZ z hn) e S := by
  obtain ⟨L, adj⟩ := exists_leftAdjoint (isSegalSpace_cells_row hZ oneLabel)
    (isSegalSpace_cells_column hZ oneLabel)
    (isCompleteSegalSpace_cells_row hZ oneLabel (op ⦋2⦌)) (listCap hZ z hn) (hadj _)
  have hX : familyObj hZ z (singlePoint true (n 0)) = imgX (positivePoint hn hZ z) :=
    (congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
      (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
  let r : imgX (positivePoint hn hZ z) ⟶ familyObj hZ z (singlePoint true Lists.posName) :=
    familyArr hZ z (singleStrand true (n 0) Lists.posName)
      ((congrArg (familyObj hZ z) (DimensionOne.Lists.singleStrand_faces _ _ _).1).trans hX)
      (congrArg (familyObj hZ z) (DimensionOne.Lists.singleStrand_faces _ _ _).2)
  obtain ⟨r', hr'⟩ := exists_invertible_of_π₀_eq
    (a := familyObj hZ z (singlePoint true Lists.posName))
    (b := (⟨x⟩ : LabelBicat hZ oneLabel)) hz
  have he : IsInvertible (r ≫ r') :=
    (isInvertible_familyArr_strand hZ z true (n 0) Lists.posName).comp hr'
  obtain ⟨e', ⟨i₁⟩, ⟨i₂⟩⟩ := he
  have hs : IsInvertible (listStrand hZ z hn) :=
    isInvertible_familyArr_strand hZ z true (n 2) (n 0)
  obtain ⟨s', ⟨j₁⟩, ⟨j₂⟩⟩ := hs
  refine ⟨L, r ≫ r', e' ≫ s' ≫ (listFrame hZ z hn).twist L (listCap hZ z hn)
      (listStrand hZ z hn) ≫ r ≫ r', adj, isEvaluation_listCap hZ z hn,
    ⟨s', ⟨j₁⟩, ⟨j₂⟩⟩, ⟨e', ⟨i₁⟩, ⟨i₂⟩⟩, ⟨?_⟩⟩
  exact (Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso j₁ _ ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _
      ((Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso i₁ _ ≪≫
        Bicategory.associator _ _ _)

include hadj in
/-- **Values of theories of lists have Serre twists.** -/
theorem exists_isSerreTwist (z : forgetLast ⋙ listsDiagram ⟶ Z) {a b : Lists.Name} (hab : a ≠ b)
    (hz : SSet.π₀.mk (familyValue z (singlePoint true Lists.posName)) = SSet.π₀.mk x) :
    ∃ S, IsSerreTwist (hC := hZ) ⟨x⟩ S := by
  obtain ⟨n, hn, -, -⟩ := exists_names hab
  obtain ⟨L, e, S, h⟩ := exists_hasTwist_listFrame hZ hadj z hn hz
  exact ⟨S, _, _, _, _, _, _, _, _, _, L, _, _, e, h⟩

include hadj in
/-- A trivial Serre twist makes the cup of the first two names left adjoint to their cap. -/
theorem nonempty_adjunction_coev (z : forgetLast ⋙ listsDiagram ⟶ Z) {n : Fin 5 → Lists.Name}
    (hn : Function.Injective n)
    (hz : SSet.π₀.mk (familyValue z (singlePoint true Lists.posName)) = SSet.π₀.mk x)
    (hx : ∀ S, IsSerreTwist (hC := hZ) ⟨x⟩ S → Nonempty (S ≅ 𝟙 _)) :
    Nonempty ((positiveData hn hZ z).coev ⊣ listCap hZ z hn) := by
  obtain ⟨L, e, S, h⟩ := exists_hasTwist_listFrame hZ hadj z hn hz
  obtain ⟨iS⟩ := hx S ⟨_, _, _, _, _, _, _, _, _, L, _, _, e, h⟩
  obtain ⟨adj⟩ := h.adjunction
  obtain ⟨τ⟩ := h.twist_iso
  obtain ⟨e', ⟨i₁⟩, -⟩ := h.isInvertible_obj
  obtain ⟨c⟩ := nonempty_twist_coev_iso hZ z hn
  obtain ⟨j⟩ := (listFrame hZ z hn).nonempty_iso_of_twist h.isEvaluation h.isInvertible_copy
    (L := L) (L' := (positiveData hn hZ z).coev)
    ((Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso _ i₁ ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (τ ≪≫ Bicategory.whiskerLeftIso _
        (Bicategory.whiskerLeftIso e iS ≪≫ Bicategory.rightUnitor e)) e' ≪≫
      Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ i₁.symm ≪≫
      Bicategory.rightUnitor _ ≪≫ c.symm)
  exact ⟨adj.ofIsoLeft j⟩

set_option smartUnfolding false in
/-- The empty family is the unit of the five named points. -/
theorem familyObj_empty_eq_imgU (z : forgetLast ⋙ listsDiagram ⟶ Z) {n : Fin 5 → Lists.Name}
    (hn : Function.Injective n) :
    familyObj hZ z (DimensionOne.Lists.Family.empty 1 0) = imgU (positivePoint hn hZ z) :=
  familyObj_empty_eq hZ z (Fin.forall_fin_one.2 rfl)

set_option smartUnfolding false in
/-- The fold of the first two named points. -/
theorem familyObj_capPoints_fold (z : forgetLast ⋙ listsDiagram ⟶ Z) {n : Fin 5 → Lists.Name}
    (hn : Function.Injective n) :
    (labelMap hZ gammaFold).obj
        (familyObj hZ z (capPoints (hn.ne (by decide : (0 : Fin 5) ≠ 1)))) =
      img (positivePoint hn hZ z) ![0, 0, 1, 1, 0, 0] :=
  ((labelMap_familyObj hZ z _ _).trans (congrArg (familyObj hZ z)
      (cupFamily_face_zero (hn.ne (by decide : (0 : Fin 5) ≠ 1))).symm)).trans
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))

include hadj in
/-- **Trivial Serre twists make the cup left adjoint to the cap.** -/
theorem hasAdjointElbows_of_isSerreTwist
    (hx : ∀ S, IsSerreTwist (hC := hZ) ⟨x⟩ S → Nonempty (S ≅ 𝟙 _)) :
    HasAdjointElbows hZ x := by
  intro z a b hab hz
  obtain ⟨m, hm, rfl, rfl⟩ := exists_names hab
  have hn : Function.Injective (m ∘ (![1, 2, 0, 3, 4] : Fin 5 → Fin 5)) := hm.comp (by decide)
  obtain ⟨adj⟩ := nonempty_adjunction_coev hZ hadj z hn hz hx
  exact nonempty_adjunction_familyArr_congr hZ z
    (hA := (congrArg (familyObj hZ z) (cupFamily_face_one hab)).trans
      (familyObj_empty_eq_imgU hZ z hn))
    (hB := ((congrArg (familyObj hZ z) (cupFamily_face_zero hab)).trans
      (labelMap_familyObj hZ z _ _).symm).trans (familyObj_capPoints_fold hZ z hn))
    (familyObj_empty_eq_imgU hZ z hn).symm (familyObj_capPoints_fold hZ z hn).symm adj

end CobordismLow.Slices
