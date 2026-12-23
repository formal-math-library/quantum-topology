/-
The two births of the straight direction and of the positive signs as configurations of members.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideMembers
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CornerImage

/-!
# The births as oriented configurations

The births of indices zero and one in the straight direction and those of indices one and two at
the positive signs are configurations of oriented squares. A theory on oriented bordisms reads
them as its configurations at the positive sign. The corner of the first has the minimum as its
box and its upper left box is a birth box, and the corner of the second is a birth box and its
upper left box the maximum. A theory with values in a target with duals, read in any diagram,
makes both of them pairs over unit corners.

## Main definitions

* `FusionFieldTheory.Extension.firstBirth`, `secondBirth`: the configurations.

## Main results

* `FusionFieldTheory.Extension.postcomp_firstBirth`, `postcomp_secondBirth`: as read by a theory.
* `FusionFieldTheory.Extension.cornerBox_firstBirth`, `cellValue_firstBirth`,
  `cornerBox_secondBirth`, `cellValue_secondBirth`: their boxes.
* `FusionFieldTheory.Extension.unitCorner_firstBirth`, `unitCorner_secondBirth`: **unit corners.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.DimensionTwo.Generation (birthSub birthSub_le saddleSub_le maximumSub_le)
open CobordismLow.DimensionTwo.Framed (forgetLabels framedSub)
open CobordismLow.Local (part pairRegion insertParam model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (birthZeroOnePair birthOneTwoPair)
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

/-- **The first births**, oriented at the positive sign. -/
def firstBirth :
    (mapSpace (part pairRegion).toDiagram (fieldBord (structureClassType 2 (Signs 2)))) _⦋0⦌ :=
  mapSpace.ofHom ((insertParam (part pairRegion).toDiagram planeVertex ≫ birthZeroOnePair ≫
    Local.Sub.homOfLE saddleSub_le) ≫ birthOriented)

/-- **The second births**, oriented at the positive sign. -/
def secondBirth :
    (mapSpace (part pairRegion).toDiagram (fieldBord (structureClassType 2 (Signs 2)))) _⦋0⦌ :=
  mapSpace.ofHom ((insertParam (part pairRegion).toDiagram positiveSigns ≫ birthOneTwoPair ≫
    Local.Sub.homOfLE maximumSub_le) ≫ framedSub.ι ≫ forgetLabels ≫
      frameAt (QuotientGroup.mk 1 : Signs 2))

variable {Z : Local.Diagram 2} (G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z)

/-- A theory reads the first births as its configuration at the positive sign. -/
theorem postcomp_firstBirth :
    (mapSpace.postcomp _ G).app (op ⦋0⦌) firstBirth =
      (mapSpace.precomp (insertParam (part pairRegion).toDiagram planeVertex ≫ birthZeroOnePair ≫
        Local.Sub.homOfLE saddleSub_le) Z).app (op ⦋0⦌)
          ((mapSpace.precomp (Local.Sub.homOfLE (birthSub_le.trans maximumSub_le)) Z).app
            (op ⦋0⦌) (framedReading G)) := by
  rw [firstBirth, mapSpace.postcomp_ofHom, framedReading, mapSpace.precomp_ofHom,
    mapSpace.precomp_ofHom]
  rfl

/-- A theory reads the second births as its configuration at the positive signs. -/
theorem postcomp_secondBirth :
    (mapSpace.postcomp _ G).app (op ⦋0⦌) secondBirth =
      (mapSpace.precomp (insertParam (part pairRegion).toDiagram positiveSigns ≫ birthOneTwoPair ≫
        Local.Sub.homOfLE maximumSub_le) Z).app (op ⦋0⦌) (framedReading G) := by
  rw [secondBirth, mapSpace.postcomp_ofHom, framedReading, mapSpace.precomp_ofHom]
  rfl

/-- **The corner of the first births is the minimum.** -/
theorem cornerBox_firstBirth : cornerBox (oldCorner (oldPart firstBirth)) = minimumMember := by
  have h := cornerBox_minimumMember (𝟙 (fieldBord (structureClassType 2 (Signs 2))))
  rw [← postcomp_firstBirth, firstBirth, mapSpace.postcomp_ofHom, Category.comp_id] at h
  exact h

/-- **The upper left box of the first births** is the box of a birth. -/
theorem cellValue_firstBirth :
    cellValue firstBirth (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide)) =
      (birthOriented.app _).app (op ⦋0⦌) upperLeftMember := by
  have h := (cellValue_upperLeftMember
    (framedReading (𝟙 (fieldBord (structureClassType 2 (Signs 2)))))).trans
      (birthValues_framedReading upperLeftMember)
  rw [← postcomp_firstBirth, firstBirth, mapSpace.postcomp_ofHom, Category.comp_id] at h
  exact h

/-- **The corner of the second births** is the box of a birth. -/
theorem cornerBox_secondBirth :
    cornerBox (oldCorner (oldPart secondBirth)) =
      (birthOriented.app _).app (op ⦋0⦌) cornerMember := by
  have h := (cornerBox_cornerMember
    (framedReading (𝟙 (fieldBord (structureClassType 2 (Signs 2)))))).trans
      (birthValues_framedReading cornerMember)
  rw [← postcomp_secondBirth, secondBirth, mapSpace.postcomp_ofHom, Category.comp_id] at h
  exact h

/-- **The upper left box of the second births is the maximum.** -/
theorem cellValue_secondBirth :
    cellValue secondBirth (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide)) =
      maximumMember := by
  have h := cellValue_maximumMember (𝟙 (fieldBord (structureClassType 2 (Signs 2))))
  rw [← postcomp_secondBirth, secondBirth, mapSpace.postcomp_ofHom, Category.comp_id] at h
  exact h

section Unit

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  (hd : HasDuals C) (G₀ : fieldBord (structureClassType 2 (Signs 2)) ⟶ model C)
  (ψ : model C ⟶ Z) (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

/-- The conditions of a pair over a unit corner. -/
structure IsUnitPair (y : (mapSpace (part pairRegion).toDiagram Z) _⦋0⦌) : Prop where
  /-- The left regular box is invertible. -/
  left : (boxArrow y 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
    (pairFace_mem (by decide) (by decide))).IsIso
  /-- The right regular box is invertible. -/
  right : (boxArrow y 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
    (pairFace_mem (by decide) (by decide))).IsIso
  /-- The long box is invertible. -/
  long : (boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
    (pairFace_mem (by decide) (by decide))).IsIso
  /-- The middle edge is adjointable. -/
  adjointable : IsAdjointable (diagramCells Z) (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 2
    (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide)))
  /-- The corner is a unit. -/
  unit : IsUnitCorner (oldCorner (oldPart y)) hZ

include hC hd in
/-- **The first births are pairs over unit corners.** -/
theorem unitCorner_firstBirth :
    IsUnitPair hZ ((mapSpace.postcomp _ (G₀ ≫ ψ)).app (op ⦋0⦌) firstBirth) := by
  have e : (mapSpace.postcomp _ (G₀ ≫ ψ)).app (op ⦋0⦌) firstBirth =
      (mapSpace.postcomp _ ψ).app (op ⦋0⦌) ((mapSpace.precomp
        (insertParam (part pairRegion).toDiagram planeVertex ≫ birthZeroOnePair ≫
        Local.Sub.homOfLE saddleSub_le) (model C)).app (op ⦋0⦌)
          ((mapSpace.precomp (Local.Sub.homOfLE (birthSub_le.trans maximumSub_le)) (model C)).app
            (op ⦋0⦌) (framedReading G₀))) := by
    rw [← postcomp_firstBirth, firstBirth, mapSpace.postcomp_ofHom, mapSpace.postcomp_ofHom,
      mapSpace.postcomp_ofHom]
    simp only [Category.assoc]
  obtain ⟨hl, hr, hlong, -, hu⟩ := unitCorner_birthZeroOne hC hd
    ((mapSpace.precomp (Local.Sub.homOfLE (birthSub_le.trans maximumSub_le)) (model C)).app
      (op ⦋0⦌) (framedReading G₀)) planeVertex
  obtain ⟨il, ir, ilong, ia, iu⟩ := unitCorner_postcomp ψ _ hZ hl hr hlong
    (isAdjointable_model hC hd _) hu
  rw [e]
  exact ⟨il, ir, ilong, ia, iu⟩

include hC hd in
/-- **The second births are pairs over unit corners.** -/
theorem unitCorner_secondBirth :
    IsUnitPair hZ ((mapSpace.postcomp _ (G₀ ≫ ψ)).app (op ⦋0⦌) secondBirth) := by
  have e : (mapSpace.postcomp _ (G₀ ≫ ψ)).app (op ⦋0⦌) secondBirth =
      (mapSpace.postcomp _ ψ).app (op ⦋0⦌) ((mapSpace.precomp
        (insertParam (part pairRegion).toDiagram positiveSigns ≫ birthOneTwoPair ≫
        Local.Sub.homOfLE maximumSub_le) (model C)).app (op ⦋0⦌) (framedReading G₀)) := by
    rw [← postcomp_secondBirth, secondBirth, mapSpace.postcomp_ofHom, mapSpace.postcomp_ofHom,
      mapSpace.postcomp_ofHom]
    simp only [Category.assoc]
  obtain ⟨hl, hr, hlong, -, hu⟩ := unitCorner_birthOneTwo hC hd (framedReading G₀) positiveSigns
  obtain ⟨il, ir, ilong, ia, iu⟩ := unitCorner_postcomp ψ _ hZ hl hr hlong
    (isAdjointable_model hC hd _) hu
  rw [e]
  exact ⟨il, ir, ilong, ia, iu⟩

end Unit

end FusionFieldTheory.Extension
