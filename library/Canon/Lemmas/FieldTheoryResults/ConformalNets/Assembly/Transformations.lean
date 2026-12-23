/-
The coherence cells of the 3-category of conformal nets.
-/
import Canon.Lemmas.FurtherProofs.ConformalNets.DewhiskerLeftTransformation
import Canon.Lemmas.FurtherProofs.ConformalNets.DewhiskerRightTransformation
import Canon.Lemmas.FurtherProofs.ConformalNets.SwitchTransformation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.ChoicesExist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.ExpansionMonoidal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.FlipMonoidal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityExpansionMonoidal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassLeftTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassRightTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.SwapMonoidal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VerticalBraiding
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskerAssociatorMiddle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityValues

/-!
# The coherence cells of nets

For conversions by diffeomorphisms that preserve the orientation and positive identifications of
fused vacuum sectors, the eighteen families of isomorphisms of sectors and defects are invertible
2-morphisms of symmetric monoidal categories with the prescribed boundaries.

## Main definitions

* `FieldTheoryResults.ConformalNets.LawfulChoices`: such choices.
* `FieldTheoryResults.ConformalNets.LawfulChoices.transformations`: the 2-morphisms.

## Main results

* `FieldTheoryResults.ConformalNets.nonempty_lawfulChoices`: the choices exist.
-/

noncomputable section

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc)

namespace FieldTheoryResults

/-- Equal morphisms are equal up to equalities of their ends. -/
theorem IsEqUpTo.of_eq {C : Type*} [Category C] {x y : C} {f g : x ⟶ y} (h : f = g) :
    IsEqUpTo f g :=
  ⟨rfl, rfl, by simp [h]⟩

namespace ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)
open Dicategory (Operations.lower_left Operations.lower_right Operations.compV_left
  Operations.compV_right Operations.whR_above Operations.whL_above Operations.switch_left_above
  Operations.switch_right_above)

/-- The flip lies over the associator above and the identity below. -/
theorem Choices.flip_cells (C : Choices) : ∀ (X Y : DefectObj) (e : X.tgt = Y.src),
    IsEqUpTo (upperFunctor.map (C.flip X Y e).hom)
        (C.op.compAssocIso X (identityFunctor.obj X.tgt) Y rfl e).hom ∧
      IsEqToHom (lowerFunctor.map (C.flip X Y e).hom)
  | ⟨_, _, D⟩, ⟨_, _, E⟩, rfl =>
    ⟨IsEqUpTo.of_eq (C.flip_boundary D E).1, ⟨rfl, (C.flip_boundary D E).2⟩⟩

/-- The choices from which the 3-category of conformal nets is made, with conversions by
diffeomorphisms that preserve the orientation. -/
structure LawfulChoices extends Choices where
  /-- The diffeomorphisms of the left conversion preserve the orientation. -/
  left_isPreserving : toChoices.leftFirst.IsPreserving ∧ toChoices.leftSecond.IsPreserving
  /-- So do those of the right one. -/
  right_isPreserving : toChoices.rightFirst.IsPreserving ∧ toChoices.rightSecond.IsPreserving

/-- **The choices exist.** -/
theorem nonempty_lawfulChoices : Nonempty LawfulChoices := by
  obtain ⟨O⟩ := nonempty_operations
  obtain ⟨C, -, hl, hr⟩ := exists_choices O
  exact ⟨⟨C, hl, hr⟩⟩

namespace LawfulChoices

variable (C : LawfulChoices)

/-- The chosen presentations are multiplicative. -/
theorem isMultiplicativeFamily :
    C.op.IsMultiplicativeFamily C.middleSplitting C.presentationFamily :=
  C.isMultiplicativeFamily_presentationFamily C.isPositive

set_option maxHeartbeats 800000 in
/-- **The coherence cells** over the operations of nets: symmetric monoidal transformations. -/
abbrev transformations : Dicategory.Transformations smc.{1, 0} where
  toOperations := C.operations C.middleSplitting C.op.verticalBraiding
  topId h := C.op.topIdIso h
  topId_source h := (C.op.topIdIso_boundary h).1
  topId_target h := (C.op.topIdIso_boundary h).2
  topId_isTwoIso := Operations.topIdIso_isTwoIso _ _
  bottomId h := C.op.bottomIdIso h
  bottomId_source h := (C.op.bottomIdIso_boundary h).1
  bottomId_target h := (C.op.bottomIdIso_boundary h).2
  bottomId_isTwoIso := Operations.bottomIdIso_isTwoIso _ _
  vassoc h k l e e' := C.op.vassocIso h k l e e'
  vassoc_source h k l e e' := (C.op.vassocIso_boundary h k l e e').1
  vassoc_target h k l e e' := (C.op.vassocIso_boundary h k l e e').2
  vassoc_isTwoIso := Operations.vassocIso_isTwoIso _ _ _ _
  expandR _ _ e := C.expandRight e
  expandR_source _ _ e := ⟨rfl, (C.expandRight_boundary e).1⟩
  expandR_target _ _ e := ⟨rfl, (C.expandRight_boundary e).2⟩
  expandR_isTwoIso := C.expandRight_isTwoIso C.isPositive
  expandL _ _ e := C.expandLeft e
  expandL_source _ _ e := ⟨rfl, (C.expandLeft_boundary e).1⟩
  expandL_target _ _ e := ⟨rfl, (C.expandLeft_boundary e).2⟩
  expandL_isTwoIso := C.expandLeft_isTwoIso C.isPositive
  dewhiskerR h k E e eE := C.dewhiskerRightIso h k E e eE
    (Operations.lower_left e eE) (Operations.compV_left e eE)
    (Operations.whR_above e eE)
  dewhiskerR_source h k E e eE := (C.dewhiskerRightIso_boundary h k E e eE
    (Operations.lower_left e eE) (Operations.compV_left e eE)
    (Operations.whR_above e eE)).1
  dewhiskerR_target h k E e eE := (C.dewhiskerRightIso_boundary h k E e eE
    (Operations.lower_left e eE) (Operations.compV_left e eE)
    (Operations.whR_above e eE)).2
  dewhiskerR_isTwoIso :=
    C.dewhiskerRightIso_isTwoIso _ _ C.isMultiplicativeFamily _ _ _ _ _ _ _ _
  dewhiskerL D h k e eD := C.dewhiskerLeftIso D h k e eD
    (Operations.lower_right e eD) (Operations.compV_right e eD)
    (Operations.whL_above e eD)
  dewhiskerL_source D h k e eD := (C.dewhiskerLeftIso_boundary D h k e eD
    (Operations.lower_right e eD) (Operations.compV_right e eD)
    (Operations.whL_above e eD)).1
  dewhiskerL_target D h k e eD := (C.dewhiskerLeftIso_boundary D h k e eD
    (Operations.lower_right e eD) (Operations.compV_right e eD)
    (Operations.whL_above e eD)).2
  dewhiskerL_isTwoIso :=
    C.dewhiskerLeftIso_isTwoIso _ _ C.isMultiplicativeFamily _ _ _ _ _ _ _
  switch h k e := C.switchCellIso h k e (Operations.switch_left_above e)
    (Operations.switch_right_above e)
  switch_source h k e := (C.switchCellIso_boundary h k e (Operations.switch_left_above e)
    (Operations.switch_right_above e)).1
  switch_target h k e := (C.switchCellIso_boundary h k e (Operations.switch_left_above e)
    (Operations.switch_right_above e)).2
  switch_isTwoIso :=
    C.switchCellIso_isTwoIso _ _ C.isMultiplicativeFamily _ _ _ _ _ _ _ _
  whiskerAssocR h E F e e' :=
    Operations.whiskerAssocRightIso C.presentationFamily h E F e e'
  whiskerAssocR_source h E F e e' :=
    IsEqUpTo.of_eq (Operations.whiskerAssocRightIso_boundary _ h E F e e').1
  whiskerAssocR_target h E F e e' :=
    IsEqUpTo.of_eq (Operations.whiskerAssocRightIso_boundary _ h E F e e').2
  whiskerAssocR_isTwoIso := C.op.whiskerAssocRightIso_isTwoIso _
    C.isNaturalFamily_presentationFamily C.isMultiplicativeFamily _ _ _
  whiskerAssocL D E k e e' :=
    Operations.whiskerAssocLeftIso C.presentationFamily D E k e e'
  whiskerAssocL_source D E k e e' :=
    IsEqUpTo.of_eq (Operations.whiskerAssocLeftIso_boundary _ D E k e e').1
  whiskerAssocL_target D E k e e' :=
    IsEqUpTo.of_eq (Operations.whiskerAssocLeftIso_boundary _ D E k e e').2
  whiskerAssocL_isTwoIso := C.op.whiskerAssocLeftIso_isTwoIso _
    C.isNaturalFamily_presentationFamily C.isMultiplicativeFamily _ _ _
  whiskerAssocM D h F e e' := C.op.whiskerAssocMiddleIso D h F e e'
  whiskerAssocM_source D h F e e' :=
    IsEqUpTo.of_eq (C.op.whiskerAssocMiddleIso_boundary D h F e e').1
  whiskerAssocM_target D h F e e' :=
    IsEqUpTo.of_eq (C.op.whiskerAssocMiddleIso_boundary D h F e e').2
  whiskerAssocM_isTwoIso := C.op.whiskerAssocMiddleIso_isTwoIso _ _ _ _
  hassoc D E F e e' := C.op.compAssocIso D E F e e'
  hassoc_source D E F e e' := ⟨rfl, (C.op.compAssocIso_boundary D E F e e').1⟩
  hassoc_target D E F e e' := ⟨rfl, (C.op.compAssocIso_boundary D E F e e').2⟩
  hassoc_isTwoIso := C.op.compAssocIso_isTwoIso _ _ _
  passL h := C.passLeft h
  passL_source h := (C.passLeft_boundary h).1
  passL_target h := (C.passLeft_boundary h).2
  passL_isTwoIso := C.passL_isTwoIso _ C.left_isPreserving C.isPositive
  passR h := C.passRight h
  passR_source h := (C.passRight_boundary h).1
  passR_target h := (C.passRight_boundary h).2
  passR_isTwoIso := C.passR_isTwoIso C.right_isPreserving C.isPositive _
  swap a := C.swapIso a
  swap_source a := ⟨rfl, (C.swapIso_spec a).1⟩
  swap_target a := ⟨rfl, (C.swapIso_spec a).2.1⟩
  swap_isTwoIso := C.swap_isTwoIso C.left_isPreserving
  idExpandL D E e := C.idExpandLeft D E e
  idExpandL_source D E e := IsEqUpTo.of_eq (C.idExpandLeft_boundary D E e).1
  idExpandL_target D E e := ⟨rfl, (C.idExpandLeft_boundary D E e).2⟩
  idExpandL_isTwoIso := C.idExpandLeft_isTwoIso C.isPositive
  idExpandR D E e := C.idExpandRight D E e
  idExpandR_source D E e := IsEqUpTo.of_eq (C.idExpandRight_boundary D E e).1
  idExpandR_target D E e := ⟨rfl, (C.idExpandRight_boundary D E e).2⟩
  idExpandR_isTwoIso := C.idExpandRight_isTwoIso C.isPositive
  flip D E e := C.flip D E e
  flip_source D E e := (C.flip_cells D E e).1
  flip_target D E e := (C.flip_cells D E e).2
  flip_isTwoIso := C.flip_isTwoIso C.isPositive

end LawfulChoices

end ConformalNets

end FieldTheoryResults

end
