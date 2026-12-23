/-
The realised objects as a map of diagrams over Segal's category.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Realisation
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LabelMonoidal
import Canon.Lemmas.CobordismLow.DimensionOne.HoDiagram
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap

/-!
# Realised pairings

The functors from the categories under the unit to the homotopy categories of the undercategory
form a map of diagrams over Segal's category, so the one at a single label is braided monoidal. It
carries the halves of the circle of an exact pairing to those of an exact pairing of the images.

## Main definitions and results

* `FusionFieldTheory.Codiagonal.realiseDiagram`: the map of diagrams.
* `FusionFieldTheory.Codiagonal.exists_realisedPairing`: **the pairing of the images.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Codiagonal

open CobordismLow.DualLink (segalDiagram_hoDiagram)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) (hC : IsSymmetricMonoidalComplete C)

/-- **The functors under the unit as a map of diagrams.** -/
def realiseDiagram :
    UnderUnits.diagram (U := fun r ↦ (⟨unitPoint C e r⟩ : LabelBicat hC r))
        (labelMap_unitPoint e hC) ⟶
      hoDiagram (obj (decalage C)) where
  app r := (realiseUnder e hC r).toCatHom
  naturality _ _ g := Cat.ext (realiseUnder_natural e hC g (labelMap_unitPoint e hC g))

/-- **The pairing of the images.** The images of the halves of the circle of an exact pairing are,
up to isomorphisms of the corners, those of an exact pairing of the images, for the monoidal
structure of the diagram of homotopy categories. -/
theorem exists_realisedPairing
    {X Y : gammaLevel (UnderUnits.diagram (U := fun r ↦ (⟨unitPoint C e r⟩ : LabelBicat hC r))
      (labelMap_unitPoint e hC)) 1}
    (p : ExactPairing X Y) :
    letI hP := UnderUnits.segalDiagram (labelMap_unitPoint e hC)
    letI hP' := segalDiagram_hoDiagram (isSymmetricMonoidalComplete_under hC).1
    letI := hP.monoidalCategory
    letI := hP.symmetricCategory
    letI := hP'.monoidalCategory
    letI := hP'.symmetricCategory
    letI R := SegalDiagram.levelFunctor (realiseDiagram e hC) 1
    ∃ (p' : ExactPairing (R.obj X) (R.obj Y)) (a : R.obj (𝟙_ _) ≅ 𝟙_ _)
      (m : R.obj (X ⊗ Y) ≅ R.obj X ⊗ R.obj Y),
      R.map p.coevaluation' ≫ m.hom = a.hom ≫ p'.coevaluation' ∧
        R.map ((β_ X Y).hom ≫ p.evaluation') ≫ a.hom =
          m.hom ≫ (β_ _ _).hom ≫ p'.evaluation' := by
  let hP := UnderUnits.segalDiagram (labelMap_unitPoint e hC)
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  let hP' := segalDiagram_hoDiagram (isSymmetricMonoidalComplete_under hC).1
  let := hP'.monoidalCategory
  let := hP'.symmetricCategory
  obtain ⟨b⟩ := SegalDiagram.nonempty_braided_map (realiseDiagram e hC) hP hP'
  have := b
  let F := SegalDiagram.levelFunctor (realiseDiagram e hC) 1
  refine ⟨@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ X Y p, (Functor.Monoidal.εIso F).symm,
    (Functor.Monoidal.μIso F X Y).symm, ?_, ?_⟩
  · change _ = _ ≫ Functor.LaxMonoidal.ε F ≫ F.map p.coevaluation' ≫ _
    simp [F]
  · change _ = _ ≫ _ ≫ Functor.LaxMonoidal.μ F Y X ≫ F.map p.evaluation' ≫ _
    simp [F, Functor.map_braiding]

end FusionFieldTheory.Codiagonal
