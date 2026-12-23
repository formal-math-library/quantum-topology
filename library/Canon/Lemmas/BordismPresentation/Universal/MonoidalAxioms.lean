/-
The axioms (HTA1) and (HTA2) for the pseudofunctor given by a model.
-/
import Canon.Lemmas.BordismPresentation.Universal.Cells

/-!
# The monoidal axioms of the pseudofunctor of a model

At words both sides of each axiom are those of the identity homomorphism of the target at the
values, once the pentagonator and the middle 2-unitor of the free bicategory are replaced by
their values, the structure cells of the target of the same names.

* `BordismPresentation.Universal.Coordinates.hta1`,
  `BordismPresentation.Universal.Coordinates.hta2`: the axioms.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal.Coordinates

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}
  (c : Coordinates P F) {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)

set_option maxHeartbeats 1600000 in
-- each lift is abstracted from a large goal
/-- The pseudofunctor given by a model satisfies the axiom (HTA1). -/
theorem hta1 :
    TensorComparison.HTA1 (c.tensorComparison φ).hom (c.omegaCell φ) F.monoidal.pentagonator
      N.monoidal.pentagonator := by
  intro x y z t
  obtain ⟨a, rfl⟩ := c.word_bijective.2 x
  obtain ⟨b, rfl⟩ := c.word_bijective.2 y
  obtain ⟨d, rfl⟩ := c.word_bijective.2 z
  obtain ⟨e, rfl⟩ := c.word_bijective.2 t
  dsimp +instances only [TensorComparison.hta1Left, TensorComparison.hta1Right,
    TensorComparison.hta1Source, TensorComparison.hta1Target, TensorComparison.ωFig,
    TensorComparison.χApp, TensorComparison.χNat, Pseudofunctor.mapComp₃, pseudofunctor_map₂]
  dsimp +instances only [tensorObj_word, id_word, comp_sentence, tensorHom_sentence,
    assocApp_word]
  dsimp +instances only [omegaCell_word, comp_pseudofunctor_obj, prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  iterate 16
    generalize c.objLift (c.word _) = l
    obtain rfl : l = ⟨_, rfl⟩ := Subsingleton.elim _ _
  iterate 12
    generalize c.homLift _ _ (c.sentence _) = l
    obtain rfl : l = ⟨_, HEq.rfl⟩ := Subsingleton.elim _ _
  erw [liftValue_eq c φ (c.correspondsIso_pentagonator φ a b d e).1]
  exact SymBicatId.monoidalId_hta1 N.monoidal (φ.word a) (φ.word b) (φ.word d) (φ.word e)

set_option maxHeartbeats 1600000 in
-- each lift is abstracted from a large goal
/-- The pseudofunctor given by a model satisfies the axiom (HTA2). -/
theorem hta2 :
    TensorComparison.HTA2 (U := F.monoidal.tensorUnit) (U' := N.monoidal.tensorUnit)
      (c.tensorComparison φ).hom (c.unitComparison φ).hom (c.omegaCell φ) (c.gammaCell φ)
      (c.deltaCell φ) F.monoidal.twoUnitors N.monoidal.twoUnitors := by
  intro x y
  obtain ⟨a, rfl⟩ := c.word_bijective.2 x
  obtain ⟨b, rfl⟩ := c.word_bijective.2 y
  dsimp +instances only [TensorComparison.hta2Left, TensorComparison.hta2Right,
    TensorComparison.hta2Source, TensorComparison.ωFig, TensorComparison.γFig,
    TensorComparison.δFig, TensorComparison.χApp, TensorComparison.χNat, Pseudofunctor.mapComp₃,
    pseudofunctor_map₂, pseudofunctor_map₂Iso]
  dsimp +instances only [tensorObj_word, c.unit_word, id_word, comp_sentence, tensorHom_sentence,
    assocApp_word, lApp_word, rApp_word, rInvApp_word]
  dsimp +instances only [omegaCell_word, gammaCell_word, deltaCell_word, unitComparison_hom,
    comp_pseudofunctor_obj, prod_pseudofunctor_obj, pseudofunctor_obj, pseudofunctor_map,
    pseudofunctor_mapId, pseudofunctor_mapComp, tensorComparison_app,
    tensorComparisonNat_tensorComparison]
  iterate 8
    generalize c.objLift (c.word _) = l
    obtain rfl : l = ⟨_, rfl⟩ := Subsingleton.elim _ _
  iterate 13
    generalize c.homLift _ _ (c.sentence _) = l
    obtain rfl : l = ⟨_, HEq.rfl⟩ := Subsingleton.elim _ _
  erw [liftValueIso_eq c φ (c.correspondsIso_rightUnitorUnit φ a).symm,
    liftValue_eq c φ (c.correspondsIso_sym φ (.middleUnitor a b)).1]
  exact SymBicatId.monoidalId_hta2 N.monoidal (φ.word a) (φ.word b)

end BordismPresentation.Universal.Coordinates
