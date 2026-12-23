/-
The births of the framed bordisms as pairs over unit corners.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MaximumClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths
import Canon.FusionFieldTheory.Proofs.Extension.UnitSlabs

/-!
# The two births as pairs over unit corners

In a map to a target with duals, out of the bordisms with births of indices zero and one or out of
all framed bordisms, the configurations of both births have invertible regular boxes and long
boxes, idle bottoms and corners with universal caps. So `exists_unit_counit_of_unitCorner`
applies: at the first births the minimum is a unit and the saddle its counit, at the second the
saddle is a unit and the maximum its counit.

## Main results

* `FusionFieldTheory.Extension.unitCorner_birthZeroOne`: the first births.
* `FusionFieldTheory.Extension.unitCorner_birthOneTwo`: the second births.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (noCriticalSub noCriticalSub_le minimumSub_le
  saddleSub_le birthSub birthSub_le maximumSub_le)
open CobordismLow.DimensionTwo.Framed (framedSub)
open CobordismLow.Local (isSymmetricMonoidalComplete_curry_model part pairRegion pairOld pairCorner
    insertParam model pointClasses
  adjunctionClasses classesOver part_mono pairOld_le pairCell_le pairFace_eq_faceHom)
open CobordismLow.Sites (birthZeroOnePair birthZeroOneOld birthOneTwoPair birthOneTwoOld
  rotatedFrames signFrames stdReading signSimplices)
open CobordismLow.Slices (directionSimplices)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

/-- A long box of a sign is joined, in any part which has the path of long boxes, to a box without
critical points. -/
theorem exists_π₀_mk_long_of_mem {P : Type} [TopologicalSpace P] [T2Space P] {S : SSet.{0}}
    (Rd : DimensionOne.SimplexReading S P) {ε : ℝ} (A : Sites.PairData P ε)
    {U : Local.Sub (Opens.fieldBord DimensionTwo.Framed.labelType)} (hU₀ : noCriticalSub ≤ U)
    (hU : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
      (z : (((Local.corep (Local.Index.mk 1 Local.unitIndex) ⋙ tensorRight S) ⋙
        tensorRight Δ[1]).obj d).obj l), U.Mem (((A.bendCylinder Rd).app d).app l z))
    {d : Local.Index 2} (g : Local.Index.mk 1 Local.unitIndex ⟶ d) (t : S _⦋0⦌)
    (hmem : U.Mem (((A.pairMap Rd).app d).app (op ⦋0⦌)
      ((Sites.longRegion.app d).app (op ⦋0⦌) g, t))) :
    ∃ z : (noCriticalSub.toDiagram.obj d) _⦋0⦌,
      SSet.π₀.mk (⟨_, hmem⟩ : (U.toDiagram.obj d) _⦋0⦌) =
        SSet.π₀.mk (((Local.Sub.homOfLE hU₀).app d).app (op ⦋0⦌) z) := by
  let G := Local.Sub.lift (A.bendCylinder Rd) U fun z ↦ hU z
  let X := Local.corep (Local.Index.mk 1 Local.unitIndex) ⋙ tensorRight S
  let q : (X.obj d) _⦋0⦌ := (g, t)
  have e : SSet.π₀.mk (((SSet.ι₀ : X.obj d ⟶ _) ≫ G.app d).app (op ⦋0⦌) q) =
      SSet.π₀.mk (((SSet.ι₁ : X.obj d ⟶ _) ≫ G.app d).app (op ⦋0⦌) q) :=
    (Canon.IsHomotopic.of_homotopy (G.app d) rfl rfl).π₀_mk_eq q
  refine ⟨⟨_, A.bendEnd_mem_noCriticalSub Rd q⟩,
    Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_)) e⟩
  have h₂ : ((Functor.whiskerRight Sites.longRegion (tensorRight S) ≫ A.pairMap Rd).app d).app
      (op ⦋0⦌) q =
      ((A.pairMap Rd).app d).app (op ⦋0⦌) ((Sites.longRegion.app d).app (op ⦋0⦌) g, t) := by
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply]
    rfl
  refine h₂.symm.trans ?_
  rw [← A.start_bendCylinder Rd, NatTrans.comp_app, NatTrans.comp_app,
    ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The old data of a map over families of unit configurations have unit corners. -/
theorem isUnitCorner_of_mem_pointClasses {Y : Local.Diagram 2} {L : SSet.{0}}
    (hC : IsSymmetricMonoidalComplete C) {w : (part pairRegion).toDiagram ⋙ tensorRight L ⟶ Y}
    {w₀ : (part pairOld).toDiagram ⋙ tensorRight L ⟶ Y}
    (hw₀ : Functor.whiskerRight (Local.Sub.homOfLE (part_mono (pairOld_le.trans pairCell_le)))
      (tensorRight L) ≫ w = w₀)
    {y : (mapSpace Y (model C)) _⦋0⦌}
    (hy : SSet.π₀.mk y ∈ classesOver w₀ (pointClasses (adjunctionClasses hC) L)) (t : L _⦋0⦌) :
    IsUnitCorner (oldCorner (oldPart ((mapSpace.precomp
      (insertParam (part pairRegion).toDiagram t ≫ w) (model C)).app (op ⦋0⦌) y)))
      (isSymmetricMonoidalComplete_curry_model hC) := by
  rw [Local.classesOver_pointClasses, Set.mem_iInter] at hy
  obtain ⟨o, ho, hu⟩ := Local.mk_mem_classesOver.1 (hy t)
  refine hu.corner.of_π₀_eq
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)) ?_
  have e : oldPart ((mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫ w)
      (model C)).app (op ⦋0⦌) y) =
      (mapSpace.precomp (insertParam (part pairOld).toDiagram t ≫ w₀) (model C)).app
        (op ⦋0⦌) y := by
    rw [← hw₀, ← Category.assoc (insertParam (part pairOld).toDiagram t),
      ← Local.insertParam_naturality, Category.assoc]
    simp only [Canon.mapSpace.precomp_comp]
    rfl
  have h := congrArg (SSet.mapπ₀ (mapSpace.precomp
    (Local.Sub.homOfLE (part_mono Local.pairCorner_le_old)) (model C))) ho
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  rw [e]
  exact h

/-- **The first births.** The configuration of every direction has invertible regular boxes and
long box, an idle bottom and a corner with a universal cap. -/
theorem unitCorner_birthZeroOne (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌) (t : directionSimplices _⦋0⦌) :
    let v := (mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫
      birthZeroOnePair ≫ Local.Sub.homOfLE saddleSub_le) (model C)).app (op ⦋0⦌) y
    (boxArrow v 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem (by decide) (by decide))).IsIso ∧
      (boxArrow v 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
        (pairFace_mem (by decide) (by decide))).IsIso ∧
      (boxArrow v 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
        (pairFace_mem (by decide) (by decide))).IsIso ∧
      (∃ x₁, SSet.π₀.mk (cellValue v (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide))) =
        SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁)) ∧
      IsUnitCorner (oldCorner (oldPart v)) (isSymmetricMonoidalComplete_curry_model hC) := by
  intro v
  have hZ := isSymmetricMonoidalComplete_curry_model hC
  let w := birthZeroOnePair ≫ Local.Sub.homOfLE saddleSub_le
  let g := Local.Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))
  obtain ⟨⟨gl, hl⟩, gr, hr⟩ := Local.exists_pairFace_regularBoxes
  obtain ⟨z, hz⟩ := Local.exists_π₀_mk_birthZeroOnePair_long t
  exact ⟨isIso_ofEdge_cellValue_member w t y hZ g
      (z := ⟨_, rotatedFrames.pairMap_mem_noCriticalSub_lowerLeft (stdReading _) gl _ hl⟩) rfl,
    isIso_ofEdge_cellValue_member w t y hZ g
      (z := ⟨_, rotatedFrames.pairMap_mem_noCriticalSub_upperRight (stdReading _) gr _ hr⟩) rfl,
    isIso_ofEdge_cellValue_member_of_π₀_eq w t y hZ g hz,
    Local.exists_π₀_mk_birthZeroOnePair_bottom y t,
    isUnitCorner_of_mem_pointClasses hC (w := w) rfl
      (Local.mk_mem_classesOver_birthZeroOne hC hd y) t⟩

/-- **The second births.** In a map out of all framed bordisms the configuration of every pair of
signs has invertible regular boxes and long box, an idle bottom and a corner with a universal
cap. -/
theorem unitCorner_birthOneTwo (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (y : (mapSpace framedSub.toDiagram (model C)) _⦋0⦌) (s : signSimplices _⦋0⦌) :
    let v := (mapSpace.precomp (insertParam (part pairRegion).toDiagram s ≫
      birthOneTwoPair ≫ Local.Sub.homOfLE maximumSub_le) (model C)).app (op ⦋0⦌) y
    (boxArrow v 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem (by decide) (by decide))).IsIso ∧
      (boxArrow v 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
        (pairFace_mem (by decide) (by decide))).IsIso ∧
      (boxArrow v 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
        (pairFace_mem (by decide) (by decide))).IsIso ∧
      (∃ x₁, SSet.π₀.mk (cellValue v (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide))) =
        SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁)) ∧
      IsUnitCorner (oldCorner (oldPart v)) (isSymmetricMonoidalComplete_curry_model hC) := by
  intro v
  have hZ := isSymmetricMonoidalComplete_curry_model hC
  let w := birthOneTwoPair ≫ Local.Sub.homOfLE maximumSub_le
  let j := Local.Sub.homOfLE (birthSub_le.trans maximumSub_le)
  let g : noCriticalSub.toDiagram ⟶ framedSub.toDiagram := Local.Sub.homOfLE
    (((noCriticalSub_le.trans minimumSub_le).trans saddleSub_le).trans
      (birthSub_le.trans maximumSub_le))
  obtain ⟨⟨gl, hl⟩, gr, hr⟩ := Local.exists_pairFace_regularBoxes
  obtain ⟨gc, hc⟩ := pairFace_eq_faceHom
    (α := SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (β := SimplexCategory.δ (1 : Fin 3))
    (v := Local.longVertices) (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl)
  obtain ⟨z, hz⟩ := exists_π₀_mk_long_of_mem (stdReading _) signFrames
    (((noCriticalSub_le.trans minimumSub_le).trans saddleSub_le).trans
      (birthSub_le.trans maximumSub_le))
    (fun z ↦ Sites.secondStepSub_le_framedSub _
      (Sites.PairData.bendCylinder_mem_secondStepSub _ signFrames z))
    gc s (maximumSub_le _ ((birthOneTwoPair.app _).app _
      ((Sites.longRegion.app _).app _ gc, s)).2)
  have hold : Functor.whiskerRight
      (Local.Sub.homOfLE (part_mono (pairOld_le.trans pairCell_le))) (tensorRight signSimplices) ≫
        w = birthOneTwoOld ≫ j := rfl
  refine ⟨isIso_ofEdge_cellValue_member w s y hZ g
      (z := ⟨_, signFrames.pairMap_mem_noCriticalSub_lowerLeft (stdReading _) gl _ hl⟩) rfl,
    isIso_ofEdge_cellValue_member w s y hZ g
      (z := ⟨_, signFrames.pairMap_mem_noCriticalSub_upperRight (stdReading _) gr _ hr⟩) rfl,
    isIso_ofEdge_cellValue_member_of_π₀_eq w s y hZ g (z := z) ?_,
    exists_π₀_mk_cellValue_idle _ s y _ (𝟙 framedSub.toDiagram) _
      ⟨_, maximumSub_le _ ((birthOneTwoPair.app _).app _
        (⟨_, pairFace_mem (by decide) (by decide)⟩, s)).2⟩ rfl
      (signFrames.surjects_pairMap_bottom (stdReading _) _
        (fun i => show (1 : Fin 4) ≤ (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).toOrderHom
          i by revert i; decide) fun _ ↦ rfl),
    isUnitCorner_of_mem_pointClasses hC (w := w) hold ?_ s⟩
  · refine Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_)) hz
    exact congrArg (fun u ↦ ((signFrames.pairMap (stdReading _)).app _).app (op ⦋0⦌) (u, s))
      (Subtype.ext hc)
  · have h := Local.mk_mem_classesOver_birthOneTwo hC hd
      ((mapSpace.precomp j (model C)).app (op ⦋0⦌) y)
    rw [Local.mk_mem_classesOver] at h ⊢
    simp only [Canon.mapSpace.precomp_comp]
    exact h

end FusionFieldTheory.Extension
