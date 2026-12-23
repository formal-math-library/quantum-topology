/-
The maximum of the second births carries a counit.
-/
import Canon.CobordismGeneral.Values.Proofs.Forced.ShiftedCounit
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.BirthMembers

/-!
# The counit at the maximum of the second births

At the second births the corner carries a unit, so the upper left box, the maximum, carries a
counit: a unit is a surjective cap, and the other boxes are invertible or idle.

## Main results

* `FusionFieldTheory.Extension.hasSurjectiveCap_of_isUnitSquare`: units are surjective caps.
* `FusionFieldTheory.Extension.isCounitUpperLeft_secondBirth`: the second births carry a counit.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.Bridge HomotopicalAlgebra
  SSet.modelCategoryQuillen HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.DimensionTwo.Generation (noCriticalSub noCriticalSub_le minimumSub_le
  saddleSub_le birthSub_le maximumSub_le)
open CobordismLow.DimensionTwo.Framed (forgetLabels framedSub)
open CobordismLow.Local (part pairRegion insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (signFrames stdReading birthOneTwoPair signSimplices)
open CobordismGeneral.Slices (appendLast appendLastAdjunction)
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

section Move

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- **A unit is a surjective cap**: composing with it is surjective by the left triangle. -/
theorem hasSurjectiveCap_of_isUnitSquare {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsUnitSquare hrows hcols U z) : HasSurjectiveCap hrows hcols U z := by
  obtain ⟨L, P, k, w, a, b, f, g, i₀₁, i₁₂, φ, adj, hL, hk, hw, hi, hj, hφ, hη⟩ := hU
  have : IsIso (Bicategory.whiskerRight adj.unit f ≫ (Bicategory.associator f g f).hom ≫
      Bicategory.whiskerLeft f adj.counit) := by
    have h := adj.left_triangle
    simp only [Bicategory.leftZigzag, bicategoricalComp] at h
    simp at h
    rw [h]
    infer_instance
  exact ⟨L, P, k, w, a, b, f, i₀₁, hL, hk, hw, hi,
    (markAt_eq_of_cell (by decide : (1 : Fin 3) ≤ 2) i₁₂).2,
    surjective_capMap_of_zigzag i₁₂ φ hη adj.counit⟩

end Move

section Birth

variable {Z : Local.Diagram 2}

/-- **The second births carry a counit.** Where all edges are adjointable and the corner of the
second births carries a unit, their maximum carries a counit over the triangle above it. -/
theorem isCounitUpperLeft_birthOneTwo (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) (r : framedSub.toDiagram ⟶ Z)
    (hadj : ∀ q : levelPoint (diagramCells Z) 1, IsAdjointable (diagramCells Z) q)
    (hcorner : IsUnitCorner (regionCorner ((mapSpace.precomp
      (insertParam (part pairRegion).toDiagram positiveSigns ≫ birthOneTwoPair ≫
        Local.Sub.homOfLE maximumSub_le) Z).app (op ⦋0⦌) (mapSpace.ofHom r))) hZ) :
    IsCounitUpperLeft hZ ((mapSpace.precomp
      (insertParam (part pairRegion).toDiagram positiveSigns ≫ birthOneTwoPair ≫
        Local.Sub.homOfLE maximumSub_le) Z).app (op ⦋0⦌) (mapSpace.ofHom r)) := by
  let w := birthOneTwoPair ≫ Local.Sub.homOfLE maximumSub_le
  let n : noCriticalSub.toDiagram ⟶ framedSub.toDiagram := Local.Sub.homOfLE
    (((noCriticalSub_le.trans minimumSub_le).trans saddleSub_le).trans
      (birthSub_le.trans maximumSub_le))
  obtain ⟨⟨gl, hl⟩, gr, hr⟩ := Local.exists_pairFace_regularBoxes
  obtain ⟨gc, hc⟩ := Local.pairFace_eq_faceHom
    (α := SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (β := SimplexCategory.δ (1 : Fin 3))
    (v := Local.longVertices) (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl)
  obtain ⟨z, hz⟩ := exists_π₀_mk_long_of_mem (stdReading _) signFrames
    (((noCriticalSub_le.trans minimumSub_le).trans saddleSub_le).trans
      (birthSub_le.trans maximumSub_le))
    (fun z ↦ Sites.secondStepSub_le_framedSub _
      (Sites.PairData.bendCylinder_mem_secondStepSub _ signFrames z))
    gc positiveSigns (maximumSub_le _ ((birthOneTwoPair.app _).app _
      ((Sites.longRegion.app _).app _ gc, positiveSigns)).2)
  obtain ⟨x₁, hx₁⟩ := exists_π₀_mk_cellValue_idle w positiveSigns (mapSpace.ofHom r) _
    (𝟙 framedSub.toDiagram) (α := SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide))
    ⟨_, maximumSub_le _ ((birthOneTwoPair.app _).app _
      (⟨_, pairFace_mem (by decide) (by decide)⟩, positiveSigns)).2⟩ rfl
    (signFrames.surjects_pairMap_bottom (stdReading _) _
      (fun i => show (1 : Fin 4) ≤ (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).toOrderHom
        i by revert i; decide) fun _ ↦ rfl)
  obtain ⟨x₂, hx₂⟩ := exists_π₀_mk_cellValue_idle w positiveSigns (mapSpace.ofHom r) _
    (𝟙 framedSub.toDiagram) (α := SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
    (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem (by decide) (by decide))
    ⟨_, maximumSub_le _ ((birthOneTwoPair.app _).app _
      (⟨_, pairFace_mem (by decide) (by decide)⟩, positiveSigns)).2⟩ rfl
    (signFrames.surjects_pairMap_top (stdReading _) _
      (fun i => show (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).toOrderHom i ≤ (2 : Fin 4)
        by revert i; decide) fun _ ↦ rfl)
  exact isCounitUpperLeft_of_surjectiveCap hF _
    (isIso_ofEdge_cellValue_member w positiveSigns (mapSpace.ofHom r) hZ n
      (z := ⟨_, signFrames.pairMap_mem_noCriticalSub_lowerLeft (stdReading _) gl _ hl⟩) rfl)
    (isIso_ofEdge_cellValue_member w positiveSigns (mapSpace.ofHom r) hZ n
      (z := ⟨_, signFrames.pairMap_mem_noCriticalSub_upperRight (stdReading _) gr _ hr⟩) rfl)
    (isIso_ofEdge_cellValue_member_of_π₀_eq w positiveSigns (mapSpace.ofHom r) hZ n (z := z) (by
      refine Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_)) hz
      exact congrArg (fun u ↦ ((signFrames.pairMap (stdReading _)).app _).app (op ⦋0⦌)
        (u, positiveSigns)) (Subtype.ext hc)))
    hx₁ hx₂ hadj (hasSurjectiveCap_of_isUnitSquare hcorner)

/-- **The maximum of the second births carries a counit** under every oriented theory with values
in a model of a target with duals. -/
theorem isCounitUpperLeft_secondBirth {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Local.model C) :
    IsCounitUpperLeft (Local.isSymmetricMonoidalComplete_curry_model hC)
      ((mapSpace.postcomp _ G).app (op ⦋0⦌) secondBirth) := by
  rw [postcomp_secondBirth]
  refine isCounitUpperLeft_birthOneTwo
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)) _ _
    (fun _ ↦ isAdjointable_model hC hd _) ?_
  have h := (unitCorner_birthOneTwo hC hd (framedReading G) positiveSigns).2.2.2.2
  simp only [oldCorner, oldPart, framedReading, mapSpace.precomp_ofHom, Category.assoc] at h
  simp only [regionCorner, mapSpace.precomp_ofHom, Category.assoc]
  exact Eq.mp (congrArg (fun t ↦ IsUnitCorner (mapSpace.ofHom t) _)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) rfl))) h

end Birth

end FusionFieldTheory.Extension
