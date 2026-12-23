/-
The sides of an oriented boundary and the extremal boxes of the births as members.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MinimumTransfer
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SaddleComponents

/-!
# The sides of the boundary and the boxes of the extrema as members

Among all oriented squares the square of the lower side of the boundary lies in the component of
the corner of the first births in the straight direction, and that of the upper side in the
component of the maximum of the second births at the positive signs. Their values are those of
the edges of the boundary and of the boxes, in whatever diagram the theory is read.

## Main definitions

* `FusionFieldTheory.Extension.lowerMember`, `upperMember`: the squares of the two sides.
* `FusionFieldTheory.Extension.minimumMember`, `maximumMember`: the boxes of the two extrema.

## Main results

* `FusionFieldTheory.Extension.π₀_mk_lowerMember`, `π₀_mk_upperMember`: **their components.**
* `FusionFieldTheory.Extension.cornerBox_minimumMember`, `cellValue_maximumMember`: the boxes.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.DimensionTwo.Generation (birthSub birthSub_le saddleSub_le maximumSub_le)
open CobordismLow.DimensionTwo.Framed (forgetLabels framedSub)
open CobordismLow.Local (part pairRegion pairCorner unitIndex insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (rotatedFrames stdReading birthZeroOnePair birthOneTwoPair directionPoint)
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The square of the plane is the cell with one interval in both directions. -/
theorem cubeCell_eq_cell : cubeCell 1 = Local.Index.mk 1 (cellIndex 1 1) :=
  squareFace_id_eq_eqToHom.choose

/-- Oriented squares as members of the cells. -/
abbrev squareMember : (fieldBord (structureClassType 2 (Signs 2))).obj (cubeCell 1) ⟶
    (fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk 1 (cellIndex 1 1)) :=
  (fieldBord (structureClassType 2 (Signs 2))).map (eqToHom cubeCell_eq_cell)

/-- **The square of the lower side.** -/
def lowerMember :
    ((fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
  squareMember.app (op ⦋0⦌) (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedLower 0).1)

/-- **The square of the upper side.** -/
def upperMember :
    ((fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
  squareMember.app (op ⦋0⦌) (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedUpper 0).1)

/-- **The corner of the first births in the straight direction.** -/
def minimumMember :
    ((fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
  squareMember.app (op ⦋0⦌) (((forgetLabels ≫ frameAt (QuotientGroup.mk 1 : Signs 2)).app
    (cubeCell 1)).app (op ⦋0⦌) birthCorner)

/-- **The maximum of the second births at the positive signs.** -/
def maximumMember :
    ((fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
  squareMember.app (op ⦋0⦌) (((forgetLabels ≫ frameAt (QuotientGroup.mk 1 : Signs 2)).app
    (cubeCell 1)).app (op ⦋0⦌) birthMaximum.1)

/-- **The lower side is in the component of the minimum.** -/
theorem π₀_mk_lowerMember : SSet.π₀.mk lowerMember = SSet.π₀.mk minimumMember := by
  obtain ⟨w, hw⟩ := exists_minimum_π₀_mk_birthCorner
  have e := (π₀_mk_signMap_shearedLower_minimum w).trans ((SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ ((forgetLabels ≫
      frameAt (QuotientGroup.mk 1 : Signs 2)).app (cubeCell 1))) hw.symm).trans
        (SSet.mapπ₀_mk _ _)))
  exact (SSet.mapπ₀_mk squareMember _).symm.trans
    ((congrArg (SSet.mapπ₀ squareMember) e).trans (SSet.mapπ₀_mk squareMember _))

/-- **The upper side is in the component of the maximum.** -/
theorem π₀_mk_upperMember : SSet.π₀.mk upperMember = SSet.π₀.mk maximumMember :=
  (SSet.mapπ₀_mk squareMember _).symm.trans
    ((congrArg (SSet.mapπ₀ squareMember) π₀_mk_signMap_shearedUpper_birthMaximum).trans
      (SSet.mapπ₀_mk squareMember _))

section Boundary

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
    (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)

/-- The squares of the plane read in the truncation are the values at members. -/
theorem squareReading_memberSquare_eq
    (σ : ((fieldBord (structureClassType 2 (Signs 2))).obj (cubeCell 1)) _⦋0⦌) :
    (squareReading D).app (op ⦋0⦌) (memberSquare W σ) =
      ((strictHom W).app _).app (op ⦋0⦌) (squareMember.app (op ⦋0⦌) σ) := by
  obtain ⟨ψ, h, hψ, hR⟩ := exists_memberSquares_squareReading W
  obtain rfl : ψ = strictHom W := mapSpace.ofHom_injective (hψ.trans (ofHom_strictHom W).symm)
  rw [← memberSquares_app_zero, ← NatTrans.comp_app_apply, hR]
  rfl

/-- The square of the lower edge is the value at the square of the lower side. -/
theorem squareReading_planeEdge_lowerEdge :
    (squareReading D).app (op ⦋0⦌) (planeEdge (lowerEdge (boundarySlices W))) =
      ((strictHom W).app _).app (op ⦋0⦌) lowerMember :=
  (congrArg _ (planeEdge_lowerEdge_boundarySlices W)).trans (squareReading_memberSquare_eq W _)

/-- The square of the upper edge is the value at the square of the upper side. -/
theorem squareReading_planeEdge_upperEdge :
    (squareReading D).app (op ⦋0⦌) (planeEdge (upperEdge (boundarySlices W))) =
      ((strictHom W).app _).app (op ⦋0⦌) upperMember :=
  (congrArg _ (planeEdge_upperEdge_boundarySlices W)).trans (squareReading_memberSquare_eq W _)

end Boundary

section Boxes

variable {Z : Local.Diagram 2} (G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z)

/-- **The box of the minimum** in any diagram has the value at its member. -/
theorem cornerBox_minimumMember :
    cornerBox (oldCorner (oldPart ((mapSpace.precomp (insertParam (part pairRegion).toDiagram
        planeVertex ≫ birthZeroOnePair ≫ Local.Sub.homOfLE saddleSub_le) Z).app (op ⦋0⦌)
          ((mapSpace.precomp (Local.Sub.homOfLE (birthSub_le.trans maximumSub_le)) Z).app
            (op ⦋0⦌) (framedReading G))))) =
      (G.app _).app (op ⦋0⦌) minimumMember := by
  simp only [oldCorner, oldPart, framedReading, mapSpace.precomp_ofHom]
  let c := Local.Sub.homOfLE (Local.part_mono Local.pairCorner_le_old) ≫
    Local.Sub.homOfLE (Local.part_mono (Local.pairOld_le.trans Local.pairCell_le)) ≫
      (insertParam (part pairRegion).toDiagram planeVertex ≫ birthZeroOnePair ≫
        Local.Sub.homOfLE saddleSub_le) ≫
      Local.Sub.homOfLE (birthSub_le.trans maximumSub_le)
  let q := forgetLabels ≫ frameAt (QuotientGroup.mk 1 : Signs 2)
  refine Eq.trans (show _ = ((c ≫ framedSub.ι ≫ q ≫ G).app _).app (op ⦋0⦌) _ from rfl) ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine congrArg ((G.app _).app (op ⦋0⦌)) ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (q.naturality (eqToHom cubeCell_eq_cell)) (op ⦋0⦌)) _)
  refine congrArg ((q.app _).app (op ⦋0⦌)) ?_
  obtain ⟨e, he⟩ := squareFace_id_eq_eqToHom
  obtain ⟨k, k', -, hk, -⟩ := Local.exists_isPushout_pairCorner
  let k₁ := k' ≫ Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
    (Local.pairOld_le.trans Local.pairCell_le)))
  have hstart : birthCorner = (((k₁ ≫ insertParam (part pairRegion).toDiagram planeVertex ≫
      rotatedFrames.pairMap (stdReading Slices.Directions)).app (Local.Index.mk 1 unitIndex)).app
        (op ⦋0⦌)) (𝟙 (Local.Index.mk 1 unitIndex)) := by
    rw [← rotatedFrames.cornerPath_start (directionPoint planeVertex)
      (stdReading Slices.Directions) k₁ hk planeVertex (Sites.read_eq_directionPoint planeVertex)]
    rfl
  have hsq : (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3)), pairFace_mem_corner (by decide) (by decide)
        (Or.inl (by decide))⟩ : ((part pairCorner).toDiagram.obj
          (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌) =
      ((part pairCorner).toDiagram.map (eqToHom cubeCell_eq_cell)).app (op ⦋0⦌)
        ((k'.app _).app (op ⦋0⦌) (𝟙 _)) := by
    refine Subtype.ext ((Local.pairFace_eq_faceHom_comp (v := Local.cornerVertices)
      (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl)).trans ?_)
    rw [he]
    refine congrArg (· ≫ eqToHom e) ?_
    have hc : (((k' ≫ (part pairCorner).ι).app (Local.Index.mk 1 unitIndex)).app (op ⦋0⦌))
        (𝟙 (Local.Index.mk 1 unitIndex)) =
          Local.faceHom Local.cornerVertices (Function.Embedding.refl (Fin 1)) ≫ 𝟙 _ := by
      rw [hk]
      rfl
    exact (Category.comp_id _).symm.trans hc.symm
  rw [hsq, hstart]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((c ≫ framedSub.ι).naturality
    (eqToHom cubeCell_eq_cell)) (op ⦋0⦌)) _

/-- **The box of the maximum** in any diagram has the value at its member. -/
theorem cellValue_maximumMember :
    cellValue ((mapSpace.precomp (insertParam (part pairRegion).toDiagram positiveSigns ≫
        birthOneTwoPair ≫ Local.Sub.homOfLE maximumSub_le) Z).app (op ⦋0⦌) (framedReading G))
        (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)) (SimplexCategory.δ (0 : Fin 3))
        (pairFace_mem (by decide) (by decide)) =
      (G.app _).app (op ⦋0⦌) maximumMember := by
  rw [framedReading, mapSpace.precomp_ofHom]
  let c := insertParam (part pairRegion).toDiagram positiveSigns ≫ birthOneTwoPair ≫
    Local.Sub.homOfLE maximumSub_le
  let q := forgetLabels ≫ frameAt (QuotientGroup.mk 1 : Signs 2)
  refine Eq.trans (show _ = ((c ≫ framedSub.ι ≫ q ≫ G).app _).app (op ⦋0⦌) _ from rfl) ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine congrArg ((G.app _).app (op ⦋0⦌)) ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (q.naturality (eqToHom cubeCell_eq_cell)) (op ⦋0⦌)) _)
  refine congrArg ((q.app _).app (op ⦋0⦌)) ?_
  obtain ⟨e, he⟩ := squareFace_id_eq_eqToHom
  have hsq : (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
      (SimplexCategory.δ (0 : Fin 3)), pairFace_mem (by decide) (by decide)⟩ :
        ((part pairRegion).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌) =
      ((part pairRegion).toDiagram.map (eqToHom cubeCell_eq_cell)).app (op ⦋0⦌)
        ((Sites.upperLeftRegion.app _).app (op ⦋0⦌) (𝟙 (Local.Index.mk 1 unitIndex))) := by
    refine Subtype.ext ((Local.pairFace_eq_faceHom_comp (v := Local.upperLeftVertices)
      (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl)).trans ?_)
    rw [he]
    exact congrArg (· ≫ eqToHom e) (Category.comp_id _).symm
  rw [hsq]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((c ≫ framedSub.ι).naturality
    (eqToHom cubeCell_eq_cell)) (op ⦋0⦌)) _

end Boxes

end FusionFieldTheory.Extension
