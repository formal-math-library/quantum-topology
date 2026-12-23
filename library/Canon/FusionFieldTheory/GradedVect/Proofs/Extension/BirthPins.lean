/-
Pins over the corners and the upper left boxes of the two births.
-/
import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredRegion
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.BirthMembers
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedMembers
import Canon.FusionFieldTheory.Proofs.Extension.IdlePins

/-!
# Pins of the two births

The corner of either birth has an idle bottom and the upper left box an idle top, as oriented
bordisms, and the two regular boxes and the long box are in the components of boxes degenerate in
the last direction. So each of the two squares has pins with one mark whose idle row is the
identity of the mark, with invertible values.

## Main definitions

* `FusionFieldTheory.Extension.HasRegularBoxes`, `HasIdleSides`: these conditions.

## Main results

* `FusionFieldTheory.Extension.hasRegularBoxes_firstBirth`, `hasRegularBoxes_secondBirth`,
  `hasIdleSides_firstBirth`, `hasIdleSides_secondBirth`: the two births have them.
* `FusionFieldTheory.Extension.exists_cornerPins`, `exists_upperLeftPins`: **the pins**.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.DimensionTwo.Generation (birthSub birthSub_le saddleSub_le maximumSub_le
  noCriticalSub noCriticalSub_le minimumSub_le)
open CobordismLow.DimensionTwo.Framed (forgetLabels framedSub)
open CobordismLow.Local (part pairRegion insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Sites (birthZeroOnePair birthOneTwoPair rotatedFrames signFrames stdReading)
open CobordismGeneral.Values
open Canon (mapSpace)
open HigherCat.Bridge (pinned pinnedι levelPoint levelMap markOf pinnedMark)
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The regular boxes and the long box of a configuration of oriented squares are in the
components of boxes degenerate in the last direction. -/
structure HasRegularBoxes
    (s : (mapSpace (part pairRegion).toDiagram (fieldBord (structureClassType 2 (Signs 2)))) _⦋0⦌) :
    Prop where
  /-- The left regular box. -/
  left : ∃ d₀, SSet.π₀.mk (cellValue s (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem (by decide) (by decide))) =
    SSet.π₀.mk (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀)
  /-- The right regular box. -/
  right : ∃ d₀, SSet.π₀.mk (cellValue s (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide))) =
    SSet.π₀.mk (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀)
  /-- The long box. -/
  long : ∃ d₀, SSet.π₀.mk (cellValue s (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
      (SimplexCategory.δ (1 : Fin 3)) (pairFace_mem (by decide) (by decide))) =
    SSet.π₀.mk (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀)

/-- The bottom of the corner and the top of the upper left box of a configuration of oriented
squares are in the components of degenerate edges. -/
structure HasIdleSides
    (s : (mapSpace (part pairRegion).toDiagram (fieldBord (structureClassType 2 (Signs 2)))) _⦋0⦌) :
    Prop where
  /-- The bottom of the corner. -/
  bottom : ∃ x, SSet.π₀.mk (cellValue s (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide))) =
    SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)
  /-- The top of the upper left box. -/
  top : ∃ x, SSet.π₀.mk (cellValue s (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem (by decide) (by decide))) =
    SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)

/-- **Framed bordisms without critical points are, oriented, in the component of ones degenerate
in the last direction.** -/
theorem exists_π₀_mk_degenerate
    (z : (noCriticalSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌) :
    ∃ d₀, SSet.π₀.mk ((((Local.Sub.homOfLE (((noCriticalSub_le.trans minimumSub_le).trans
        saddleSub_le).trans (birthSub_le.trans maximumSub_le)) ≫ framedSub.ι ≫ forgetLabels ≫
          frameAt (QuotientGroup.mk 1 : Signs 2)).app _).app (op ⦋0⦌)) z) =
      SSet.π₀.mk (((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀) := by
  let y := ((forgetLabels.app _).app (op ⦋0⦌)) z.1
  have hy : (((CobordismGeneral.Assembly.framesIso 2).inv.app _).app (op ⦋0⦌) y).1 = y.1 :=
    congrArg (fun t : fieldBord (frameType 2 2) ⟶ fieldBord (frameType 2 2) ↦
      ((t.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) y).1)
        (CobordismGeneral.Assembly.framesIso 2).inv_hom_id
  let v : (orientedRegular.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
    ⟨_, show orientedRegular.Mem ((((Local.Sub.homOfLE (((noCriticalSub_le.trans
      minimumSub_le).trans saddleSub_le).trans (birthSub_le.trans maximumSub_le)) ≫
        framedSub.ι ≫ forgetLabels ≫ frameAt (QuotientGroup.mk 1 : Signs 2)).app _).app
          (op ⦋0⦌)) z) by
      change CobordismLow.Slices.IsRegular
        (((CobordismGeneral.Assembly.framesIso 2).inv.app _).app (op ⦋0⦌) y).1
      rw [hy]
      exact (CobordismLow.Slices.hasCriticalPointsIn_false_iff _).1 z.2⟩
  obtain ⟨c, hc⟩ := (isWeakEquivalence_orientedRegular_cellMap 1 1
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).bijective_mapπ₀.2 (.mk v)
  obtain ⟨d, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨(orientedRegular.ι.app _).app (op ⦋0⦌) d, Eq.symm ?_⟩
  have h := congrArg (SSet.mapπ₀ (orientedRegular.ι.app _)) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  exact (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (orientedRegular.ι.naturality (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
    (op ⦋0⦌)) d).symm).trans h

/-- **The first births have regular boxes.** -/
theorem hasRegularBoxes_firstBirth : HasRegularBoxes firstBirth := by
  let w := birthZeroOnePair ≫ Local.Sub.homOfLE saddleSub_le
  let g := Local.Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))
  have key : ∀ {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
      {hm : Local.face (d := Local.Index.mk 1 (cellIndex 1 1)) (pairFace α β) ∈ pairRegion}
      (z : (noCriticalSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌),
      SSet.π₀.mk ((w.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
        (⟨pairFace α β, hm⟩, planeVertex)) = SSet.π₀.mk ((g.app _).app (op ⦋0⦌) z) →
      ∃ d₀, SSet.π₀.mk (cellValue firstBirth α β hm) = SSet.π₀.mk
        (((fieldBord (structureClassType 2 (Signs 2))).map
          (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀) := by
    intro α β hm z hz
    obtain ⟨d₀, hd⟩ := exists_π₀_mk_degenerate z
    refine ⟨d₀, Eq.trans ?_ hd⟩
    have h := π₀_mk_cellValue_member w planeVertex (mapSpace.ofHom birthOriented) hz
    rw [mapSpace.precomp_ofHom, Generation.vertexApp] at h
    exact h.trans (congrArg SSet.π₀.mk rfl)
  obtain ⟨⟨gl, hl⟩, gr, hr⟩ := Local.exists_pairFace_regularBoxes
  obtain ⟨z, hz⟩ := Local.exists_π₀_mk_birthZeroOnePair_long planeVertex
  exact ⟨key ⟨_, rotatedFrames.pairMap_mem_noCriticalSub_lowerLeft (stdReading _) gl _ hl⟩ rfl,
    key ⟨_, rotatedFrames.pairMap_mem_noCriticalSub_upperRight (stdReading _) gr _ hr⟩ rfl,
    key z hz⟩

/-- **The second births have regular boxes.** -/
theorem hasRegularBoxes_secondBirth : HasRegularBoxes secondBirth := by
  let w := birthOneTwoPair ≫ Local.Sub.homOfLE maximumSub_le
  let g : noCriticalSub.toDiagram ⟶ framedSub.toDiagram := Local.Sub.homOfLE
    (((noCriticalSub_le.trans minimumSub_le).trans saddleSub_le).trans
      (birthSub_le.trans maximumSub_le))
  have key : ∀ {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
      {hm : Local.face (d := Local.Index.mk 1 (cellIndex 1 1)) (pairFace α β) ∈ pairRegion}
      (z : (noCriticalSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌),
      SSet.π₀.mk ((w.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
        (⟨pairFace α β, hm⟩, positiveSigns)) = SSet.π₀.mk ((g.app _).app (op ⦋0⦌) z) →
      ∃ d₀, SSet.π₀.mk (cellValue secondBirth α β hm) = SSet.π₀.mk
        (((fieldBord (structureClassType 2 (Signs 2))).map
          (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀) := by
    intro α β hm z hz
    obtain ⟨d₀, hd⟩ := exists_π₀_mk_degenerate z
    refine ⟨d₀, Eq.trans ?_ hd⟩
    have h := π₀_mk_cellValue_member w positiveSigns (mapSpace.ofHom (framedSub.ι ≫ forgetLabels ≫
      frameAt (QuotientGroup.mk 1 : Signs 2))) hz
    rw [mapSpace.precomp_ofHom, Generation.vertexApp] at h
    exact h.trans (congrArg SSet.π₀.mk rfl)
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
  exact ⟨key ⟨_, signFrames.pairMap_mem_noCriticalSub_lowerLeft (stdReading _) gl _ hl⟩ rfl,
    key ⟨_, signFrames.pairMap_mem_noCriticalSub_upperRight (stdReading _) gr _ hr⟩ rfl,
    key z (by
      refine Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_)) hz
      exact congrArg (fun u ↦ ((signFrames.pairMap (stdReading _)).app _).app (op ⦋0⦌)
        (u, positiveSigns)) (Subtype.ext hc))⟩

/-- **The first births have idle sides.** -/
theorem hasIdleSides_firstBirth : HasIdleSides firstBirth := by
  have e : firstBirth = (mapSpace.precomp (insertParam (part pairRegion).toDiagram planeVertex ≫
      birthZeroOnePair ≫ Local.Sub.homOfLE saddleSub_le) _).app (op ⦋0⦌)
        (mapSpace.ofHom birthOriented) := by
    rw [mapSpace.precomp_ofHom]
    rfl
  rw [e]
  exact ⟨Local.exists_π₀_mk_birthZeroOnePair_bottom _ planeVertex,
    exists_π₀_mk_cellValue_idle _ planeVertex _ _ (𝟙 birthSub.toDiagram) _
      ⟨_, saddleSub_le _ ((birthZeroOnePair.app _).app _ (⟨_, pairFace_mem (by decide) (by decide)⟩,
        planeVertex)).2⟩ rfl (rotatedFrames.surjects_pairMap_top (stdReading _) _
          (fun j ↦ show (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).toOrderHom j ≤ (2 : Fin 4)
            by revert j; decide) fun _ ↦ rfl)⟩

/-- **The second births have idle sides.** -/
theorem hasIdleSides_secondBirth : HasIdleSides secondBirth := by
  have e : secondBirth = (mapSpace.precomp (insertParam (part pairRegion).toDiagram positiveSigns ≫
      birthOneTwoPair ≫ Local.Sub.homOfLE maximumSub_le) _).app (op ⦋0⦌)
        (mapSpace.ofHom (framedSub.ι ≫ forgetLabels ≫
          frameAt (QuotientGroup.mk 1 : Signs 2))) := by
    rw [mapSpace.precomp_ofHom]
    rfl
  rw [e]
  let w := birthOneTwoPair ≫ Local.Sub.homOfLE maximumSub_le
  exact ⟨exists_π₀_mk_cellValue_idle w positiveSigns _ _ (𝟙 framedSub.toDiagram) _
    ⟨_, maximumSub_le _ ((birthOneTwoPair.app _).app _
      (⟨_, pairFace_mem (by decide) (by decide)⟩, positiveSigns)).2⟩ rfl
    (signFrames.surjects_pairMap_bottom (stdReading _) _
      (fun i => show (1 : Fin 4) ≤ (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).toOrderHom
        i by revert i; decide) fun _ ↦ rfl),
    exists_π₀_mk_cellValue_idle w positiveSigns _ _ (𝟙 framedSub.toDiagram) _
    ⟨_, maximumSub_le _ ((birthOneTwoPair.app _).app _
      (⟨_, pairFace_mem (by decide) (by decide)⟩, positiveSigns)).2⟩ rfl
    (signFrames.surjects_pairMap_top (stdReading _) _
      (fun i => show (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).toOrderHom i ≤ (2 : Fin 4)
        by revert i; decide) fun _ ↦ rfl)⟩

section Pins

variable {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (hF : Canon.IsInjectivelyFibrant Z)
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {W : Codiagonal.joinIndex ⋙ fieldBord (frameType 1 1) ⟶
    Codiagonal.onLevels Codiagonal.shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  {s : (mapSpace (part pairRegion).toDiagram (fieldBord (structureClassType 2 (Signs 2)))) _⦋0⦌}

include hW hu hF in
/-- Pins over a square with an idle row, for both ways round. -/
theorem exists_pins_of_idle {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {j : Fin 2} {c : Fin 3}
    (hc : β.toOrderHom j = c) {hm} {hm'}
    (hx : ∃ x, SSet.π₀.mk (cellValue s α (SimplexCategory.const ⦋0⦌ ⦋2⦌ c) hm') =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x))
    {e : LabelBicat hZ oneLabel} (hue : markOf (pinnedMark _) u = e.mark) :
    ∃ (z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌) (a : LabelBicat hZ oneLabel)
      (f₀ f₁ : a ⟶ a),
      (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z = cellValue s α β hm ∧
      edgeSource (pinned (diagramCells Z) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f₀.edge ∧
      edgeTarget (pinned (diagramCells Z) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f₁.edge ∧
      Nonempty (![f₀, f₁] j ≅ 𝟙 a) ∧
      ∀ {P Q : e ⟶ a} {V : P ≫ ![f₀, f₁] j ⟶ Q}, IsRowValue W u
          (((orientedMembers h 1).squareRow j ≫ (orientedMembers h 1).curve 1).app (op ⦋0⦌) z) V →
        IsIso V := by
  obtain ⟨x, hx⟩ := hx
  let D := orientedMembers h 1
  have hl : ((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app (op ⦋0⦌)
        (cellValue s α β hm) = cellValue s α (SimplexCategory.const ⦋0⦌ ⦋2⦌ c) hm' :=
    map_snd_cellValue_const s hc
  have hd : levelMap (SimplexCategory.σ (0 : Fin 1)) x =
      ((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌))).app (op ⦋0⦌) x :=
    rfl
  obtain ⟨z, x', a, f₀, f₁, hz, hr, ha, hf₀, hf₁⟩ := D.exists_idleSquare hF j
    (cellValue s α β hm) x ((congrArg SSet.π₀.mk hl).trans
      (hx.trans (congrArg SSet.π₀.mk hd))) hZ
  have hedge : (![f₀, f₁] j).edge = (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌)
      ((D.squareRow j).app (op ⦋0⦌) z) := by
    refine Eq.trans ?_ (D.fst_pinMap_app _ _ z).symm
    have he : faceAt (𝟙 ⦋1⦌) ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
        (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z :=
      congrArg (fun t ↦ (t.app (op ⦋1⦌)).app (op ⦋0⦌)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z))
        ((pinned (labelCells Z 1)).map_id (op ⦋1⦌))
    rw [he]
    fin_cases j
    · exact hf₀.symm
    · exact hf₁.symm
  exact ⟨z, a, f₀, f₁, hz, hf₀, hf₁, D.nonempty_iso_id_of_idleRow (hZ := hZ) hr ha hedge,
    fun hV ↦ D.isIso_of_idleRow hW hu hr hue ha hedge hV⟩

include hW hu hF in
/-- **Pins over the corner** with an identity as bottom, with invertible values there. -/
theorem exists_cornerPins (hs : HasIdleSides s) {e : LabelBicat hZ oneLabel}
    (hue : markOf (pinnedMark _) u = e.mark) :
    ∃ (z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌) (a : LabelBicat hZ oneLabel)
      (f₀ f₁ : a ⟶ a),
      (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z =
        cellValue s (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
          (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem (by decide) (by decide)) ∧
      edgeSource (pinned (diagramCells Z) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f₀.edge ∧
      edgeTarget (pinned (diagramCells Z) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f₁.edge ∧
      Nonempty (f₀ ≅ 𝟙 a) ∧
      ∀ {P Q : e ⟶ a} {V : P ≫ f₀ ⟶ Q}, IsRowValue W u
          (((orientedMembers h 1).squareRow 0 ≫ (orientedMembers h 1).curve 1).app (op ⦋0⦌) z) V →
        IsIso V :=
  exists_pins_of_idle hZ hF h hW hu (j := 0) (c := 0) (by decide) hs.bottom hue

include hW hu hF in
/-- **Pins over the upper left box** with an identity as top, with invertible values there. -/
theorem exists_upperLeftPins (hs : HasIdleSides s) {e : LabelBicat hZ oneLabel}
    (hue : markOf (pinnedMark _) u = e.mark) :
    ∃ (z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌) (b : LabelBicat hZ oneLabel)
      (g₀ g₁ : b ⟶ b),
      (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z =
        cellValue s (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
          (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide)) ∧
      edgeSource (pinned (diagramCells Z) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = g₀.edge ∧
      edgeTarget (pinned (diagramCells Z) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = g₁.edge ∧
      Nonempty (g₁ ≅ 𝟙 b) ∧
      ∀ {P Q : e ⟶ b} {V : P ≫ g₁ ⟶ Q}, IsRowValue W u
          (((orientedMembers h 1).squareRow 1 ≫ (orientedMembers h 1).curve 1).app (op ⦋0⦌) z) V →
        IsIso V :=
  exists_pins_of_idle hZ hF h hW hu (j := 1) (c := 2) (by decide) hs.top hue

end Pins

end FusionFieldTheory.Extension
