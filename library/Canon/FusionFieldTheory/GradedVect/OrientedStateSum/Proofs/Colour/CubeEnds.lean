/-
The edges at the ends of exact cubes.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CubeCells
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcArrows

/-!
# Ends of exact cubes

A cell of the décalage with constant paths is known by its shifted cell and its point, for the
projection onto the first row has a section. So when the boxes at an end of a slab closed by a
triangle of squares are those of lifts with exact boxes at a curve, the edge at that end is the
value of the lifts at the curve. Read in two directions through a map to a first row it then is,
at every index under it, the strict value of the lifts at the image of the curve, and where that
image is empty the point of the lifts. The curve of a closed arc over an interval is read back as
the arc, and is empty at its two ends.

## Main results

* `FusionFieldTheory.Codiagonal.decalageCell_shift_congr`: cells known by shifted cell and point.
* `FusionFieldTheory.Codiagonal.CubeCells.endEdge_eq_exactLifts`: **the edge at an end.**
* `FusionFieldTheory.Codiagonal.CubeCells.endEdge_strictHom`, `endEdge_pointValue`: it as a value
  of curves and as the point.
* `FusionFieldTheory.CircleValue.exists_emptyCurve_vertex`: the ends of arcs are empty.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow
open CobordismLow.Local (Index model)
open CobordismLow.Slices (forgetLast)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {m : ℕ} {T : SSet.{0}}
  {q : Fin 2 → SimplexCategory}

/-- The projection onto the first row has a section. -/
theorem exists_rowSection (q : Fin 2 → SimplexCategory) :
    ∃ s : rowLevels.obj q ⟶ q, s ≫ rowCollapse.app q = 𝟙 (rowLevels.obj q) :=
  ⟨fun i ↦ match i with
    | 0 => (𝟙 (q 0) : _)
    | 1 => (SimplexCategory.const ⦋0⦌ (q 1) 0 : _), funext fun i ↦ by
    fin_cases i
    · exact Category.comp_id (𝟙 (q 0))
    · exact SimplexCategory.isTerminalZero.hom_ext _ _⟩

/-- Cells with constant paths are equal when their shifted cells and their points are. -/
theorem decalageCell_shift_congr
    {x x' : T ⟶ (B.obj (m : SegalGamma)).obj (op (shiftLevels.obj q))}
    {y y' : T ⟶ (B.obj (m : SegalGamma)).obj (op (rowLevels.obj q))}
    {p p' : T ⟶ (B.obj (0 : ℕ)).obj (op pointIndex)}
    {ht : x ≫ (B.obj (m : SegalGamma)).map (shiftTail.app q).op =
      y ≫ (B.obj (m : SegalGamma)).map (rowCollapse.app q).op}
    {ht' : x' ≫ (B.obj (m : SegalGamma)).map (shiftTail.app q).op =
      y' ≫ (B.obj (m : SegalGamma)).map (rowCollapse.app q).op}
    {hh : x ≫ (B.obj (m : SegalGamma)).map (shiftHead.app q).op =
      p ≫ (unitColumn B).app (Index.mk m q)}
    {hh' : x' ≫ (B.obj (m : SegalGamma)).map (shiftHead.app q).op =
      p' ≫ (unitColumn B).app (Index.mk m q)}
    (hx : x = x') (hp : p = p') :
    decalageCell x y p ht hh = decalageCell x' y' p' ht' hh' := by
  obtain ⟨s, hs⟩ := exists_rowSection q
  have h : ∀ z : T ⟶ (B.obj (m : SegalGamma)).obj (op (rowLevels.obj q)),
      (z ≫ (B.obj (m : SegalGamma)).map (rowCollapse.app q).op) ≫
        (B.obj (m : SegalGamma)).map s.op = z := fun z ↦
    (comp_map_map z _ _).trans ((congrArg (fun t ↦ z ≫ (B.obj (m : SegalGamma)).map t.op) hs).trans
      ((congrArg (z ≫ ·) ((B.obj (m : SegalGamma)).map_id _)).trans (Category.comp_id z)))
  refine decalageCell_congr x y p ht hh hx ?_ hp
  exact (h y).symm.trans
    ((congrArg (· ≫ _) (ht.symm.trans ((congrArg (· ≫ _) hx).trans ht'))).trans (h y'))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (ρ : model C ⟶ Functor.uncurry.obj B)
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {S : SSet.{0}}
  (W : CircleValue.joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ model C)
  {φ : forgetLast ⋙ CircleValue.curves ⟶ model C}
  (hh : W ≫ CircleValue.headRestrict (model C) =
    CircleValue.pointFrom _ ≫ CircleValue.unitVertices C p)
  (ht : W ≫ CircleValue.tailRestrict (model C) =
    Canon.mapSpace.proj CircleValue.joinCurves S ≫ CircleValue.rowTrack φ)

/-- **The edge at an end of an exact cube.** When the boxes at an end of a slab are those of lifts
with exact boxes at a curve, along a map of parameters, and its point is their point, the edge at
that end is the value of the lifts at the curve. -/
theorem CubeCells.endEdge_eq_exactLifts (c : CubeCells B m T) (l : T ⟶ S) (j : Fin 2)
    (y : (CircleValue.curves.obj (lineIndex m ⦋1⦌)) _⦋0⦌)
    (hcube : c.cube ≫ (B.obj (m : SegalGamma)).map (shiftLevels.map
        (pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).op =
      l ≫ CircleValue.exactShift ρ W (Index.mk m (pairIndex ⦋1⦌ ⦋0⦌))
        (CircleValue.joinPoint m (𝟙 ⦋1⦌) _ (isBelow_const_zero _ _) y))
    (htriangle : c.triangle ≫ (B.obj (m : SegalGamma)).map (shiftLevels.map
        (pairHom (𝟙 ⦋0⦌) (CubeCells.endSideFace j))).op =
      l ≫ CircleValue.exactShift ρ W (Index.mk m (pairIndex ⦋0⦌ ⦋1⦌))
        (CircleValue.joinPoint m _ (𝟙 ⦋1⦌) (isBelow_const_last _ _) y))
    (hp : c.point = CircleValue.exactPoint ρ p) :
    c.endEdge j = l ≫ CircleValue.exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫
      coherentNat.evalAt (lineIndex m ⦋1⦌) y := by
  have hp' : c.point = l ≫ CircleValue.exactPoint ρ p := hp.trans (SSet.comp_const _ _).symm
  have hhor : c.endHor j = l ≫ CircleValue.exactCell ρ W hh ht m
      (CircleValue.joinPoint m (𝟙 ⦋1⦌) _ (isBelow_const_zero _ _) y) :=
    (decalageCell_shift_congr hcube hp').trans (comp_decalageCell _ _ _ _ _ l).symm
  have hver : c.endVer j = l ≫ CircleValue.exactCell ρ W hh ht m
      (CircleValue.joinPoint m _ (𝟙 ⦋1⦌) (isBelow_const_last _ _) y) :=
    (decalageCell_shift_congr htriangle hp').trans (comp_decalageCell _ _ _ _ _ l).symm
  rw [CircleValue.exactLifts_evalAt_edge ρ W hh ht m y, CubeCells.endEdge]
  refine (eq_edgeOfSides m _ _ (c.end_meet j) ?_ ?_).symm
  · rw [Category.assoc, edgeOfSides_horEdge, hhor, Category.assoc]
  · rw [Category.assoc, edgeOfSides_verEdge, hver, Category.assoc]

open CobordismLow.Local (toPoint)

variable {c : CubeCells B m T} {l : T ⟶ S} {j : Fin 2}
  {y : (CircleValue.curves.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
  (he : c.endEdge j = l ≫ CircleValue.exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫
    coherentNat.evalAt (lineIndex m ⦋1⦌) y)
  {L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (f : obj (decalage B) ⟶ rowCells L)

include he in
/-- At an index under it the edge at an end is the strict value at the image of the curve. -/
theorem CubeCells.endEdge_strictHom (d : Index 2) (a : lineIndex m ⦋1⦌ ⟶ forgetLast.obj d) :
    lift (SSet.const ((CircleValue.curves.map a).app (op ⦋0⦌) y)) (𝟙 T) ≫
        (strictHom (F := (forgetLast ⋙ CircleValue.curves) ⋙ tensorRight T)
          (familyTheory (l ≫ CircleValue.exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫
            Colour.rowTheories f))).app d =
      CategoryStruct.comp (Y := (Functor.uncurry.obj (obj (decalage B))).obj (lineIndex m ⦋1⦌))
        (c.endEdge j) ((Functor.uncurry.obj (obj (decalage B))).map a ≫
          (Functor.uncurry.map f).app (forgetLast.obj d) ≫ (Colour.rowDegeneracy L).app d ≫
            (Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app d) := by
  rw [CircleValue.strictHom_exactLifts_rowTheories_comp ρ W hh ht f l d,
    ← CircleValue.exactLifts_evalAt_map ρ W hh ht a y, he]
  simp only [Category.assoc]

include he in
/-- At an index under it where the image of the curve is empty the edge at an end is the point. -/
theorem CubeCells.endEdge_pointValue {π : TwoDim.pointDiagram ⟶ model L}
    (hπ : Functor.whiskerRight TwoDim.emptyCurves.ι (tensorRight T) ≫
        strictHom (familyTheory (l ≫ CircleValue.exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫
          Colour.rowTheories f)) =
      Canon.mapSpace.proj _ T ≫ toPoint TwoDim.emptyCurves.toDiagram ≫ π)
    (d : Index 2) (a : lineIndex m ⦋1⦌ ⟶ forgetLast.obj d)
    (z : (TwoDim.emptyCurves.toDiagram.obj d) _⦋0⦌)
    (hz : (TwoDim.emptyCurves.ι.app d).app (op ⦋0⦌) z =
      (CircleValue.curves.map a).app (op ⦋0⦌) y) :
    (SSet.const ((π.app d).app (op ⦋0⦌) HigherCat.pointVertex) : T ⟶ _) =
      CategoryStruct.comp (Y := (Functor.uncurry.obj (obj (decalage B))).obj (lineIndex m ⦋1⦌))
        (c.endEdge j) ((Functor.uncurry.obj (obj (decalage B))).map a ≫
          (Functor.uncurry.map f).app (forgetLast.obj d) ≫ (Colour.rowDegeneracy L).app d ≫
            (Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app d) := by
  refine (CircleValue.pointValue_eq ρ W hh ht f l hπ d z).trans ?_
  rw [hz, ← CircleValue.exactLifts_evalAt_map ρ W hh ht a y, he]
  simp only [Category.assoc]

end FusionFieldTheory.Codiagonal

namespace FusionFieldTheory.CircleValue

open Codiagonal (lineIndex lineMap)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open TwoDim (closedArcs emptyCurves)

/-- The curve of a closed arc over an interval is read back as the arc. -/
theorem map_rowLine_rowBack_arc (t : (closedArcs : SSet.{0}) _⦋0⦌) :
    (curves.map (rowLine 1 1)).app (op ⦋0⦌) ((curves.map (rowBack 1 1)).app (op ⦋0⦌) t.1) =
      t.1 := by
  rw [← NatTrans.comp_app_apply, ← curves.map_comp, rowBack_rowLine, curves.map_id]
  rfl

/-- At an index under an end of the interval the curve of a closed arc is empty. -/
theorem exists_emptyCurve_vertex (t : (closedArcs : SSet.{0}) _⦋0⦌) (i : Fin 2) (d : Index 2)
    (a : lineIndex 1 ⦋0⦌ ⟶ forgetLast.obj d) :
    ∃ z : (emptyCurves.toDiagram.obj d) _⦋0⦌, (emptyCurves.ι.app d).app (op ⦋0⦌) z =
      (curves.map (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ a)).app (op ⦋0⦌)
        ((curves.map (rowBack 1 1)).app (op ⦋0⦌) t.1) := by
  have e : rowBack 1 1 ≫ lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ a =
      forgetLast.map (RotationSphere.endVertex i) ≫ rowBack 1 0 ≫ a := by
    rw [← Category.assoc, lineMap_rowBack, Category.assoc]
  refine ⟨⟨(curves.map (rowBack 1 0 ≫ a)).app (op ⦋0⦌)
      ((curves.map (forgetLast.map (RotationSphere.endVertex i))).app (op ⦋0⦌) t.1),
    (Rotation.emptyPart (Canon.Bordism.frameType 1 1)).mem_app (rowBack 1 0 ≫ a) (t.2 i)⟩, ?_⟩
  change (curves.map (rowBack 1 0 ≫ a)).app (op ⦋0⦌) _ = _
  rw [← NatTrans.comp_app_apply, ← curves.map_comp, ← NatTrans.comp_app_apply, ← curves.map_comp,
    e]

end FusionFieldTheory.CircleValue
