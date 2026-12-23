/-
The axioms (BHA1), (BHA2) and (SHA1) for the pseudofunctor given by a model.
-/
import Canon.Lemmas.BordismPresentation.Universal.Cells

/-!
# The braided and sylleptic axioms of the pseudofunctor of a model

At words both sides of each axiom are those of the identity homomorphism of the target at the
values, once the hexagonators, the units of the associator and the full twist of the free
bicategory are replaced by their values, the structure cells of the target of the same names.

* `BordismPresentation.Universal.Coordinates.bha1`, `bha2`, `sha1`: the axioms.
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
/-- The pseudofunctor given by a model satisfies the axiom (BHA1). -/
theorem bha1 (x y z : F.carrier) :
    (TensorComparison.bha1a (c.tensorComparison φ).hom (c.omegaCell φ) (c.braidCell φ)
        x y z).hom =
      (TensorComparison.bha1b (c.tensorComparison φ).hom (c.omegaCell φ) (c.braidCell φ) x y
          z).hom := by
  obtain ⟨a, rfl⟩ := c.word_bijective.2 x
  obtain ⟨b, rfl⟩ := c.word_bijective.2 y
  obtain ⟨d, rfl⟩ := c.word_bijective.2 z
  dsimp +instances only [TensorComparison.bha1a, TensorComparison.bha1b,
    Pseudofunctor.mapComp₃, pseudofunctor_map₂Iso]
  dsimp +instances only [tensorObj_word, id_word, comp_sentence, tensorHom_sentence,
    assocApp_word, bApp_word]
  dsimp +instances only [omegaCell_word, braidCell_word, comp_pseudofunctor_obj,
    prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  iterate 14
    generalize c.objLift (c.word _) = l
    obtain rfl : l = ⟨_, rfl⟩ := Subsingleton.elim _ _
  iterate 14
    generalize c.homLift _ _ (c.sentence _) = l
    obtain rfl : l = ⟨_, HEq.rfl⟩ := Subsingleton.elim _ _
  erw [liftValueIso_eq c φ (c.correspondsIso_hexR φ a b d).symm]
  exact SymBicatId.braidedId_bha1 (Sm := N.symmetric) (φ.word a) (φ.word b) (φ.word d)

set_option maxHeartbeats 1600000 in
-- each lift is abstracted from a large goal
/-- The pseudofunctor given by a model satisfies the axiom (BHA2). -/
theorem bha2 (x y z : F.carrier) :
    (TensorComparison.bha2a (c.tensorComparison φ).hom (c.omegaCell φ) (c.braidCell φ)
        x y z).hom =
      (TensorComparison.bha2b (c.tensorComparison φ).hom (c.omegaCell φ) (c.braidCell φ) x y
          z).hom := by
  obtain ⟨a, rfl⟩ := c.word_bijective.2 x
  obtain ⟨b, rfl⟩ := c.word_bijective.2 y
  obtain ⟨d, rfl⟩ := c.word_bijective.2 z
  dsimp +instances only [TensorComparison.bha2a, TensorComparison.bha2b, TensorComparison.ωStar,
    Pseudofunctor.mapComp₃, pseudofunctor_map₂Iso]
  dsimp +instances only [tensorObj_word, id_word, comp_sentence, tensorHom_sentence,
    assocApp_word, assocInvApp_word, bApp_word]
  dsimp +instances only [omegaCell_word, braidCell_word, comp_pseudofunctor_obj,
    prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  iterate 14
    generalize c.objLift (c.word _) = l
    obtain rfl : l = ⟨_, rfl⟩ := Subsingleton.elim _ _
  iterate 23
    generalize c.homLift _ _ (c.sentence _) = l
    obtain rfl : l = ⟨_, HEq.rfl⟩ := Subsingleton.elim _ _
  erw [liftValueIso_eq c φ (c.correspondsIso_sym φ (.unit (.assoc a b d))).symm,
    liftValueIso_eq c φ (c.correspondsIso_sym φ (.unit (.assoc d a b))).symm,
    liftValueIso_eq c φ (c.correspondsIso_sym φ (.unit (.assoc a d b))).symm,
    liftValueIso_eq c φ (c.correspondsIso_hexS φ a b d).symm]
  exact SymBicatId.braidedId_bha2 N.symmetric (φ.word a) (φ.word b) (φ.word d)

set_option maxHeartbeats 1600000 in
-- each lift is abstracted from a large goal
/-- The pseudofunctor given by a model satisfies the axiom (SHA1). -/
theorem sha1 :
    TensorComparison.SyllepsisCompatible (Sy := F.sylleptic) (Sy' := N.sylleptic)
      (c.tensorComparison φ).hom (c.braidCell φ) := by
  intro x y
  obtain ⟨a, rfl⟩ := c.word_bijective.2 x
  obtain ⟨b, rfl⟩ := c.word_bijective.2 y
  dsimp +instances only [pseudofunctor_map₂]
  dsimp +instances only [tensorObj_word, id_word, comp_sentence, bApp_word]
  dsimp +instances only [braidCell_word, comp_pseudofunctor_obj, prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  iterate 4
    generalize c.objLift (c.word _) = l
    obtain rfl : l = ⟨_, rfl⟩ := Subsingleton.elim _ _
  iterate 4
    generalize c.homLift _ _ (c.sentence _) = l
    obtain rfl : l = ⟨_, HEq.rfl⟩ := Subsingleton.elim _ _
  erw [liftValue_eq c φ (c.correspondsIso_fullTwistIso φ a b).1]
  exact SymBicatId.law_sha1 N.symmetric (φ.word a) (φ.word b)

end BordismPresentation.Universal.Coordinates
