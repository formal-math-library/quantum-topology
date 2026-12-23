/-
The four cells of the pseudofunctor given by a model are modifications.
-/
import Canon.Lemmas.BordismPresentation.Universal.Cells

/-!
# Naturality of the cells of the pseudofunctor of a model

At words and sentences the cells `ω`, `γ`, `δ`, `u` and their naturality squares are those of
the identity homomorphism of the target at the values, by the correspondence of structure cells;
so the four families are modifications.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal.Coordinates

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}
  (c : Coordinates P F) {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)

/-- The associativity cells `ω` form a modification. -/
theorem omega_naturality :
    TensorComparison.AssocCellNatural (c.tensorComparison φ).hom (c.omegaCell φ) := by
  intro x y z x' y' z' f g h
  obtain ⟨a, rfl⟩ := c.word_bijective.2 x
  obtain ⟨b, rfl⟩ := c.word_bijective.2 y
  obtain ⟨d, rfl⟩ := c.word_bijective.2 z
  obtain ⟨a', rfl⟩ := c.word_bijective.2 x'
  obtain ⟨b', rfl⟩ := c.word_bijective.2 y'
  obtain ⟨d', rfl⟩ := c.word_bijective.2 z'
  obtain ⟨r, rfl⟩ := (c.sentence_bijective a a').2 f
  obtain ⟨s, rfl⟩ := (c.sentence_bijective b b').2 g
  obtain ⟨t, rfl⟩ := (c.sentence_bijective d d').2 h
  dsimp +instances only [Pseudofunctor.mapSquare, pseudofunctor_map₂Iso]
  dsimp +instances only [tensorObj_word, comp_sentence, tensorHom_sentence,
    assocApp_word]
  dsimp +instances only [omegaCell_word, comp_pseudofunctor_obj, prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  iterate 14
    generalize c.objLift (c.word _) = l
    obtain rfl : l = ⟨_, rfl⟩ := Subsingleton.elim _ _
  iterate 11
    generalize c.homLift _ _ (c.sentence _) = l
    obtain rfl : l = ⟨_, HEq.rfl⟩ := Subsingleton.elim _ _
  erw [liftValueIso_eq c φ (c.correspondsIso_assocNat φ r s t)]
  exact SymBicatId.law_omega_naturality (S := N.monoidal.toTensorAssociator) (φ.sentence r)
    (φ.sentence s) (φ.sentence t)

/-- The left unit cells `γ` form a modification. -/
theorem gamma_naturality :
    TensorComparison.LeftUnitCellNatural (U := F.monoidal.tensorUnit) (U' := N.monoidal.tensorUnit)
      (c.tensorComparison φ).hom (c.unitComparison φ).hom (c.gammaCell φ) := by
  intro x x' f
  obtain ⟨a, rfl⟩ := c.word_bijective.2 x
  obtain ⟨a', rfl⟩ := c.word_bijective.2 x'
  obtain ⟨r, rfl⟩ := (c.sentence_bijective a a').2 f
  dsimp +instances only [Pseudofunctor.mapSquare, pseudofunctor_map₂Iso]
  dsimp +instances only [tensorObj_word, comp_sentence, tensorHom_sentence,
    c.unit_word, id_word, lApp_word]
  dsimp +instances only [gammaCell_word, unitComparison_hom, comp_pseudofunctor_obj,
    prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  iterate 5
    generalize c.objLift (c.word _) = l
    obtain rfl : l = ⟨_, rfl⟩ := Subsingleton.elim _ _
  iterate 7
    generalize c.homLift _ _ (c.sentence _) = l
    obtain rfl : l = ⟨_, HEq.rfl⟩ := Subsingleton.elim _ _
  erw [liftValueIso_eq c φ (c.correspondsIso_lNat φ r)]
  exact SymBicatId.law_gamma_naturality (U := N.monoidal.tensorUnit) (φ.sentence r)

/-- The right unit cells `δ` form a modification. -/
theorem delta_naturality :
    TensorComparison.RightUnitCellNatural (U := F.monoidal.tensorUnit)
      (U' := N.monoidal.tensorUnit)
      (c.tensorComparison φ).hom (c.unitComparison φ).hom (c.deltaCell φ) := by
  intro x x' f
  obtain ⟨a, rfl⟩ := c.word_bijective.2 x
  obtain ⟨a', rfl⟩ := c.word_bijective.2 x'
  obtain ⟨r, rfl⟩ := (c.sentence_bijective a a').2 f
  dsimp +instances only [Pseudofunctor.mapSquare, pseudofunctor_map₂Iso]
  dsimp +instances only [tensorObj_word, comp_sentence, tensorHom_sentence,
    c.unit_word, id_word, rApp_word]
  dsimp +instances only [deltaCell_word, unitComparison_hom, comp_pseudofunctor_obj,
    prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  iterate 5
    generalize c.objLift (c.word _) = l
    obtain rfl : l = ⟨_, rfl⟩ := Subsingleton.elim _ _
  iterate 7
    generalize c.homLift _ _ (c.sentence _) = l
    obtain rfl : l = ⟨_, HEq.rfl⟩ := Subsingleton.elim _ _
  erw [liftValueIso_eq c φ (c.correspondsIso_rNat φ r)]
  exact SymBicatId.law_delta_naturality (U := N.monoidal.tensorUnit) (φ.sentence r)

/-- The braiding cells `u` form a modification. -/
theorem u_naturality :
    TensorComparison.BraidingCellNatural (c.tensorComparison φ).hom (c.braidCell φ) := by
  intro x y x' y' f g
  obtain ⟨a, rfl⟩ := c.word_bijective.2 x
  obtain ⟨b, rfl⟩ := c.word_bijective.2 y
  obtain ⟨a', rfl⟩ := c.word_bijective.2 x'
  obtain ⟨b', rfl⟩ := c.word_bijective.2 y'
  obtain ⟨r, rfl⟩ := (c.sentence_bijective a a').2 f
  obtain ⟨s, rfl⟩ := (c.sentence_bijective b b').2 g
  dsimp +instances only [Pseudofunctor.mapSquare, pseudofunctor_map₂Iso]
  dsimp +instances only [tensorObj_word, comp_sentence, tensorHom_sentence,
    bApp_word]
  dsimp +instances only [braidCell_word, comp_pseudofunctor_obj, prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  iterate 8
    generalize c.objLift (c.word _) = l
    obtain rfl : l = ⟨_, rfl⟩ := Subsingleton.elim _ _
  iterate 8
    generalize c.homLift _ _ (c.sentence _) = l
    obtain rfl : l = ⟨_, HEq.rfl⟩ := Subsingleton.elim _ _
  erw [liftValueIso_eq c φ (c.correspondsIso_bNat φ r s)]
  exact SymBicatId.law_u_naturality (Sm := N.symmetric) (φ.sentence r) (φ.sentence s)

end BordismPresentation.Universal.Coordinates
