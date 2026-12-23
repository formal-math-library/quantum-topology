/-
The identity passes of the 3-category of conformal nets at every sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Associators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalPairs
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# The identity passes at every sector

A sector beside an identity defect, above an identity 2-cell, passes to the sector below one. The
passes lie over the identities and are natural in morphisms of sectors, since the gap units, the
presentations and the twists are.

## Main definitions

* `FieldTheoryResults.ConformalNets.Choices.passLeft`, `FieldTheoryResults.ConformalNets.Choices.passRight`: the
  passes at every sector.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.passLeft_boundary`,
  `FieldTheoryResults.ConformalNets.Choices.passRight_boundary`: they lie over identities.
* `FieldTheoryResults.ConformalNets.Choices.passLeft_natural`,
  `FieldTheoryResults.ConformalNets.Choices.passRight_natural`: they are natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Choices

variable (C : Choices)

/-- A sector beside a left identity defect ends at the upper end of a left identity 2-cell. -/
theorem leftPass_above : ∀ h : SectorObj,
    lowerFunctor.obj (C.op.whiskerLeftObj (identityFunctor.obj h.src) h rfl) =
      upperFunctor.obj (C.op.leftUnitObj (lowerFunctor.obj h))
  | ⟨_, _, _, _, _⟩ => rfl

/-- A sector starts at the lower end of the left identity 2-cell of its upper defect. -/
theorem leftPass_below : ∀ h : SectorObj,
    lowerFunctor.obj (C.op.leftUnitObj (upperFunctor.obj h)) = upperFunctor.obj h
  | ⟨_, _, _, _, _⟩ => rfl

/-- A sector beside a right identity defect ends at the upper end of a right identity 2-cell. -/
theorem rightPass_above : ∀ h : SectorObj,
    lowerFunctor.obj (C.op.whiskerRightObj h (identityFunctor.obj h.tgt) rfl) =
      upperFunctor.obj (C.op.rightUnitObj (lowerFunctor.obj h))
  | ⟨_, _, _, _, _⟩ => rfl

/-- A sector starts at the lower end of the right identity 2-cell of its upper defect. -/
theorem rightPass_below : ∀ h : SectorObj,
    lowerFunctor.obj (C.op.rightUnitObj (upperFunctor.obj h)) = upperFunctor.obj h
  | ⟨_, _, _, _, _⟩ => rfl

/-- **The left identity pass at a sector.** -/
def passLeft : ∀ h : SectorObj,
    C.op.vertObj (C.leftPass_above h) ≅ C.op.vertObj (C.leftPass_below h)
  | ⟨_, _, _, _, H⟩ => C.leftPassIso H

/-- **The right identity pass at a sector.** -/
def passRight : ∀ h : SectorObj,
    C.op.vertObj (C.rightPass_above h) ≅ C.op.vertObj (C.rightPass_below h)
  | ⟨_, _, _, _, H⟩ => C.rightPassIso H

/-- It lies over identities. -/
theorem passLeft_boundary : ∀ h : SectorObj,
    IsEqToHom (upperFunctor.map (C.passLeft h).hom) ∧
      IsEqToHom (lowerFunctor.map (C.passLeft h).hom)
  | ⟨_, _, _, _, H⟩ =>
    ⟨⟨rfl, (C.leftPassIso_spec H).1⟩, ⟨rfl, (C.leftPassIso_spec H).2.1⟩⟩

/-- It lies over identities. -/
theorem passRight_boundary : ∀ h : SectorObj,
    IsEqToHom (upperFunctor.map (C.passRight h).hom) ∧
      IsEqToHom (lowerFunctor.map (C.passRight h).hom)
  | ⟨_, _, _, _, H⟩ =>
    ⟨⟨rfl, (C.rightPassIso_spec H).1⟩, ⟨rfl, (C.rightPassIso_spec H).2.1⟩⟩

/-- **The left identity pass is natural.** -/
theorem passLeft_natural {h h' : SectorObj} (f : h ⟶ h')
    (w₁ : (identityFunctor.map f.src).tgt ≫ eqToHom (rfl : h'.src = h'.src) =
      eqToHom (rfl : h.src = h.src) ≫ f.src)
    (w₂ : lowerFunctor.map (C.op.whiskerLeftMap (Y := identityFunctor.obj h.src)
          (Y' := identityFunctor.obj h'.src) rfl rfl (identityFunctor.map f.src) f w₁) ≫
        eqToHom (C.leftPass_above h') = eqToHom (C.leftPass_above h) ≫
          upperFunctor.map ((C.op.leftUnitFunctor C.isLeftTwist).map (lowerFunctor.map f)))
    (w₃ : lowerFunctor.map ((C.op.leftUnitFunctor C.isLeftTwist).map (upperFunctor.map f)) ≫
        eqToHom (C.leftPass_below h') = eqToHom (C.leftPass_below h) ≫ upperFunctor.map f) :
    C.op.vertMap (C.leftPass_above h) (C.leftPass_above h')
        (C.op.whiskerLeftMap (Y := identityFunctor.obj h.src)
          (Y' := identityFunctor.obj h'.src) rfl rfl (identityFunctor.map f.src) f w₁)
        ((C.op.leftUnitFunctor C.isLeftTwist).map (lowerFunctor.map f)) w₂ ≫
        (C.passLeft h').hom =
      (C.passLeft h).hom ≫ C.op.vertMap (C.leftPass_below h) (C.leftPass_below h')
        ((C.op.leftUnitFunctor C.isLeftTwist).map (upperFunctor.map f)) f w₃ := by
  obtain ⟨A, B, D, E, H⟩ := h
  obtain ⟨A', B', D', E', H'⟩ := h'
  let h₀ : SectorObj := ⟨A, B, D, E, H⟩
  let h₁ : SectorObj := ⟨A', B', D', E', H'⟩
  let L := C.op.leftUnitFunctor C.isLeftTwist
  let fu : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩ := upperFunctor.map f
  let fl : (⟨A, B, E⟩ : DefectObj) ⟶ ⟨A', B', E'⟩ := lowerFunctor.map f
  let ι := identityFunctor.map (X := A) (Y := A') f.src
  obtain ⟨hau, hal, -⟩ := (C.op.leftTwisting C.isLeftTwist).functor_map_spec fu
  obtain ⟨hbu, hbl, -⟩ := (C.op.leftTwisting C.isLeftTwist).functor_map_spec fl
  let m := C.op.whiskerLeftMap (Y := identityFunctor.obj A) (Y' := identityFunctor.obj A')
    (H := h₀) (H' := h₁) rfl rfl ι f w₁
  have hmu := C.op.upper_whiskerLeftMap (Y := identityFunctor.obj A)
    (Y' := identityFunctor.obj A') (H := h₀) (H' := h₁) rfl rfl ι f w₁
  have hml := C.op.lower_whiskerLeftMap (Y := identityFunctor.obj A)
    (Y' := identityFunctor.obj A') (H := h₀) (H' := h₁) rfl rfl ι f w₁
  have hmv := C.op.isLeftWhiskerValue_whiskerLeftMap (Y := identityFunctor.obj A)
    (Y' := identityFunctor.obj A') (H := h₀) (H' := h₁) rfl rfl ι f w₁
  have hm : IsHorizontalValue (C.op.leftFusion (Defect.identity A) H)
      (C.op.leftFusion (Defect.identity A') H') (C.op.vacuumFunctor.map ι) f (SectorHom.toCLM m) :=
    (congrArg (fun c => IsHorizontalValue (C.op.leftFusion (Defect.identity A) H)
      (C.op.leftFusion (Defect.identity A') H') (C.op.vacuumFunctor.map ι) c (SectorHom.toCLM m))
      (castSectorHom_eq_self (H := h₀) (H' := h₁) ι.tgt f w₁)).mp hmv
  obtain ⟨hku, hkl, hkv⟩ := C.op.vertMap_spec (H := C.op.whiskerLeft (Defect.identity A) H)
    (K := C.op.leftUnit E) (H' := C.op.whiskerLeft (Defect.identity A') H')
    (K' := C.op.leftUnit E') m (L.map fl) w₂
  obtain ⟨hlu, hll, hlv⟩ := C.op.vertMap_spec (H := C.op.leftUnit D) (K := H)
    (H' := C.op.leftUnit D') (K' := H') (L.map fu) f w₃
  have hw : lowerFunctor.map m = upperFunctor.map (L.map fl) :=
    (Category.comp_id _).symm.trans (w₂.trans (Category.id_comp _))
  have hκ := C.op.isFusedIso_compMap (X := identityFunctor.obj A) (X' := identityFunctor.obj A')
    (Y := lowerFunctor.obj h₀) (Y' := lowerFunctor.obj h₁) rfl rfl ι fl w₁
  have hp : Operations.RespectsVacuumMaps (C.presentation (Defect.identity A) E)
      (C.presentation (Defect.identity A') E') ι fl (lowerFunctor.map m) := by
    rw [hml]
    have h := C.respectsVacuumMaps ι fl.tgt
      (castSrcIso (Y := lowerFunctor.obj h₀) (Y' := lowerFunctor.obj h₁) rfl rfl ι.tgt fl w₁)
      (C.op.compMap (X := identityFunctor.obj A) (X' := identityFunctor.obj A')
        (Y := lowerFunctor.obj h₀) (Y' := lowerFunctor.obj h₁) rfl rfl ι fl w₁).iso hκ
    rw [← castHom_eq_self (Y := lowerFunctor.obj h₀) (Y' := lowerFunctor.obj h₁) ι.tgt fl
      w₁]
    exact h
  obtain ⟨αD, -, -, hu⟩ := C.isLeftPassTwist D
  obtain ⟨αD', -, -, hu'⟩ := C.isLeftPassTwist D'
  refine IsLeftPassIso.natural (C.leftPassIso_spec H) (C.leftPassIso_spec H')
    (C.isGapUnit A).1 (C.isGapUnit A').1 hu hu' f
    (fun hW hg => (C.gapUnit_natural f.src hW hg).1) m hp hm (C.isTwistMap_leftPassTwist fu)
    (C.isTwistMap_leftPassTwist fl) hlv
    ((congrArg (fun q : DefectHom _ _ => IsConnesFusionMap (q.iso.hom BiInterval.standard)
      _ _ _ _ _ _ _) hw).mpr hkv) ?_ ?_
  · exact (hku.trans hmu).trans (hlu.trans hau).symm
  · exact (hkl.trans hbl).trans hll.symm

/-- **The right identity pass is natural.** -/
theorem passRight_natural {h h' : SectorObj} (f : h ⟶ h')
    (w₁ : f.tgt ≫ eqToHom (rfl : h'.tgt = h'.tgt) =
      eqToHom (rfl : h.tgt = h.tgt) ≫ (identityFunctor.map f.tgt).src)
    (w₂ : lowerFunctor.map (C.op.whiskerRightMap (Y := identityFunctor.obj h.tgt)
          (Y' := identityFunctor.obj h'.tgt) rfl rfl f (identityFunctor.map f.tgt) w₁) ≫
        eqToHom (C.rightPass_above h') = eqToHom (C.rightPass_above h) ≫
          upperFunctor.map ((C.op.rightUnitFunctor C.isRightTwist).map (lowerFunctor.map f)))
    (w₃ : lowerFunctor.map ((C.op.rightUnitFunctor C.isRightTwist).map (upperFunctor.map f)) ≫
        eqToHom (C.rightPass_below h') = eqToHom (C.rightPass_below h) ≫ upperFunctor.map f) :
    C.op.vertMap (C.rightPass_above h) (C.rightPass_above h')
        (C.op.whiskerRightMap (Y := identityFunctor.obj h.tgt)
          (Y' := identityFunctor.obj h'.tgt) rfl rfl f (identityFunctor.map f.tgt) w₁)
        ((C.op.rightUnitFunctor C.isRightTwist).map (lowerFunctor.map f)) w₂ ≫
        (C.passRight h').hom =
      (C.passRight h).hom ≫ C.op.vertMap (C.rightPass_below h) (C.rightPass_below h')
        ((C.op.rightUnitFunctor C.isRightTwist).map (upperFunctor.map f)) f w₃ := by
  obtain ⟨A, B, D, E, H⟩ := h
  obtain ⟨A', B', D', E', H'⟩ := h'
  let h₀ : SectorObj := ⟨A, B, D, E, H⟩
  let h₁ : SectorObj := ⟨A', B', D', E', H'⟩
  let R := C.op.rightUnitFunctor C.isRightTwist
  let fu : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩ := upperFunctor.map f
  let fl : (⟨A, B, E⟩ : DefectObj) ⟶ ⟨A', B', E'⟩ := lowerFunctor.map f
  let ι := identityFunctor.map (X := B) (Y := B') f.tgt
  obtain ⟨hau, hal, -⟩ := (C.op.rightTwisting C.isRightTwist).functor_map_spec fu
  obtain ⟨hbu, hbl, -⟩ := (C.op.rightTwisting C.isRightTwist).functor_map_spec fl
  let m := C.op.whiskerRightMap (Y := identityFunctor.obj B) (Y' := identityFunctor.obj B')
    (H := h₀) (H' := h₁) rfl rfl f ι w₁
  have hmu := C.op.upper_whiskerRightMap (Y := identityFunctor.obj B)
    (Y' := identityFunctor.obj B') (H := h₀) (H' := h₁) rfl rfl f ι w₁
  have hml := C.op.lower_whiskerRightMap (Y := identityFunctor.obj B)
    (Y' := identityFunctor.obj B') (H := h₀) (H' := h₁) rfl rfl f ι w₁
  have hmv := C.op.isRightWhiskerValue_whiskerRightMap (Y := identityFunctor.obj B)
    (Y' := identityFunctor.obj B') (H := h₀) (H' := h₁) rfl rfl f ι w₁
  have hm : IsHorizontalValue (C.op.rightFusion H (Defect.identity B))
      (C.op.rightFusion H' (Defect.identity B')) f (C.op.vacuumFunctor.map ι)
      (SectorHom.toCLM m) :=
    (congrArg (fun c : identityFunctor.obj B ⟶ identityFunctor.obj B' =>
      IsHorizontalValue (C.op.rightFusion H (Defect.identity B))
        (C.op.rightFusion H' (Defect.identity B')) f
        (C.op.vacuumFunctor.map (X := identityFunctor.obj B) (Y := identityFunctor.obj B') c)
        (SectorHom.toCLM m))
      (castHom_eq_self (Y := identityFunctor.obj B) (Y' := identityFunctor.obj B') f.tgt ι
        w₁)).mp hmv
  obtain ⟨hku, hkl, hkv⟩ := C.op.vertMap_spec (H := C.op.whiskerRight H (Defect.identity B))
    (K := C.op.rightUnit E) (H' := C.op.whiskerRight H' (Defect.identity B'))
    (K' := C.op.rightUnit E') m (R.map fl) w₂
  obtain ⟨hlu, hll, hlv⟩ := C.op.vertMap_spec (H := C.op.rightUnit D) (K := H)
    (H' := C.op.rightUnit D') (K' := H') (R.map fu) f w₃
  have hw : lowerFunctor.map m = upperFunctor.map (R.map fl) :=
    (Category.comp_id _).symm.trans (w₂.trans (Category.id_comp _))
  have hκ := C.op.isFusedIso_compMap (X := lowerFunctor.obj h₀) (X' := lowerFunctor.obj h₁)
    (Y := identityFunctor.obj B) (Y' := identityFunctor.obj B') rfl rfl fl ι w₁
  have hp : Operations.RespectsVacuumMaps (C.presentation E (Defect.identity B))
      (C.presentation E' (Defect.identity B')) fl ι (lowerFunctor.map m) := by
    rw [hml]
    have h := C.respectsVacuumMaps fl ι.tgt
      (castSrcIso (Y := identityFunctor.obj B) (Y' := identityFunctor.obj B') rfl rfl fl.tgt ι
        w₁)
      (C.op.compMap (X := lowerFunctor.obj h₀) (X' := lowerFunctor.obj h₁)
        (Y := identityFunctor.obj B) (Y' := identityFunctor.obj B') rfl rfl fl ι w₁).iso hκ
    exact (congrArg (fun q : identityFunctor.obj B ⟶ identityFunctor.obj B' =>
      Operations.RespectsVacuumMaps (C.presentation E (Defect.identity B))
        (C.presentation E' (Defect.identity B')) fl q
        (C.op.compMap (X := lowerFunctor.obj h₀) (X' := lowerFunctor.obj h₁)
          (Y := identityFunctor.obj B) (Y' := identityFunctor.obj B') rfl rfl fl ι w₁))
      (castHom_eq_self (Y := identityFunctor.obj B) (Y' := identityFunctor.obj B') fl.tgt ι
        w₁)).mp h
  obtain ⟨αD, -, -, hu⟩ := C.isRightPassTwist D
  obtain ⟨αD', -, -, hu'⟩ := C.isRightPassTwist D'
  refine IsRightPassIso.natural (C.rightPassIso_spec H) (C.rightPassIso_spec H') hu hu' f
    (fun hW hg => (C.gapUnit_natural f.tgt hW hg).2) m hp hm (C.isTwistMap_rightPassTwist fu)
    (C.isTwistMap_rightPassTwist fl) hlv
    ((congrArg (fun q : DefectHom _ _ => IsConnesFusionMap (q.iso.hom BiInterval.standard)
      _ _ _ _ _ _ _) hw).mpr hkv) ?_ ?_
  · exact (hku.trans hmu).trans (hlu.trans hau).symm
  · exact (hkl.trans hbl).trans hll.symm

end Choices

end FieldTheoryResults.ConformalNets

end
