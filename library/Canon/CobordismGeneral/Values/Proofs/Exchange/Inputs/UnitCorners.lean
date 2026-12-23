import Canon.CobordismGeneral.Values.Proofs.CapGood.Plane
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.CounitLifts
import Canon.CobordismGeneral.Values.Proofs.Exchange.Inputs.Units
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Objects

/-!
# The units of the exchange from corners in the plane

The plane of a diagram on three directions is the diagram read in its first two.  So a corner
there which carries a unit makes its box carry a unit over its triangle in the plane, and a
1-morphism from the empty word whose value is that box, with pins over that triangle at its end,
has zigzags.  These are the units before the handles of the two members of an exchange.

## Main results

* `CobordismGeneral.Exchange.isUnitSquare_plane_of_isUnitCorner`
* `CobordismGeneral.Exchange.isAdjointable_plane`
* `CobordismGeneral.Exchange.exists_zigzags_of_isUnitCorner`: **corners with units give units.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Exchange

variable {Z : Local.Diagram 3} (hF : Canon.IsInjectivelyFibrant Z)
  (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (hP : IsSymmetricMonoidalComplete (Functor.curry.obj (Slices.appendLast 2 ⋙ Z)))
  {y₀ : (mapSpace (Local.part Local.pairCorner).toDiagram (Slices.appendLast 2 ⋙ Z)) _⦋0⦌}

/-- **A unit in a corner of the plane** is a unit on its box over its triangle. -/
theorem isUnitSquare_plane_of_isUnitCorner (hy : IsUnitCorner y₀ hP)
    {U : ((plane (diagramTriple Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {z : levelPoint (plane (diagramTriple Z)) 2}
    (hU : imageAt (planeIso Z).hom U = cornerBox y₀)
    (hz : mapPoint (planeIso Z).hom z = cornerTop y₀) :
    IsUnitSquare (isSegalSpace_plane_row (isTripleSegal_diagramTriple hZ))
      (isSegalSpace_plane_column (isTripleSegal_diagramTriple hZ)) U z := by
  have h := IsUnitSquare.map hy (planeIso Z).inv
    (isSegalSpace_plane_row (isTripleSegal_diagramTriple hZ))
    (isSegalSpace_plane_column (isTripleSegal_diagramTriple hZ))
  rw [← hU, ← hz] at h
  convert h using 1
  · exact (congrArg (fun s => imageAt s U) (planeIso Z).hom_inv_id).symm
  · exact (congrArg (fun s => mapPoint s z) (planeIso Z).hom_inv_id).symm

/-- **The plane is adjointable** when the diagram read in its first two directions is. -/
theorem isAdjointable_plane
    (hA : ∀ e, IsAdjointable (diagramCells (Slices.appendLast 2 ⋙ Z)) e)
    (e : levelPoint (plane (diagramTriple Z)) 1) : IsAdjointable (plane (diagramTriple Z)) e :=
  have he : mapPoint (planeIso Z).inv (mapPoint (planeIso Z).hom e) = e :=
    congrArg (fun s => mapPoint s e) (planeIso Z).hom_inv_id
  he ▸ (hA (mapPoint (planeIso Z).hom e)).map (planeIso Z).inv

include hZ in
/-- The levels of the plane are complete in its second direction. -/
theorem isCompleteSegalSpace_plane (k : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((plane (diagramTriple Z)).obj k) :=
  IsCompleteSegalSpace.of_iso ((planeIso Z).app k).symm
    (CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_cells_row
      (isSymmetricMonoidalComplete_curry_appendLast hZ) (1 : ℕ) k)

include hF hZ in
/-- Over a point of the first direction the plane restricts by trivial fibrations. -/
theorem rlp_plane_map_zero (i : Fin 2) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((plane (diagramTriple Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) :=
  rlp_tripleCells_outer hF hZ _ (Function.injective_of_subsingleton (α := Fin 1) _) (op ⦋0⦌)

include hF hZ in
/-- **Corners with units give units.** A 1-morphism from the empty word to a word of two letters,
over the box of a corner of the plane with a unit, whose end pin is the composite of pins over
the triangle of that corner, has zigzags with some 1-morphism back. -/
theorem exists_zigzags_of_isUnitCorner
    (hA : ∀ e, IsAdjointable (diagramCells (Slices.appendLast 2 ⋙ Z)) e)
    {mark : Bool → Objects (diagramTriple Z)} (T : WordPoints (diagramTriple Z) mark)
    {x y : Bool} (hf : IsAlternating x y 1) (hh : IsAlternating y x 1)
    {e : levelPoint ((chainFibre (diagramTriple Z)).obj (edgeShape (mark x) (mark x))) 1}
    {t : levelPoint ((chainFibre (diagramTriple Z)).obj
      (pairShape (isTripleSegal_diagramTriple hZ) (mark x) (mark y) (mark x)).shape) 0}
    (hy : IsUnitCorner y₀ hP)
    (hbox : imageAt (planeIso Z).hom (mapPoint (chainForget (edgeShape (mark x) (mark x))) e) =
      cornerBox y₀)
    (htop : mapPoint (planeIso Z).hom (mapPoint (chainForget
      (pairShape (isTripleSegal_diagramTriple hZ) (mark x) (mark y) (mark x)).shape) t) =
        cornerTop y₀)
    (u : (T.wordSystem (isTripleSegal_diagramTriple hZ)).empty x ⟶
      (T.wordSystem (isTripleSegal_diagramTriple hZ)).loop hf hh)
    (c : levelPoint (pinned ((chainFibre (diagramTriple Z)).obj
      (pairShape (isTripleSegal_diagramTriple hZ) (mark x) (mark y) (mark x)).shape)) 0)
    (hue : mapPoint (pinnedι _) u.edge = e) (hct : mapPoint (pinnedι _) c = t)
    (hm : markOf (pinnedMark _) c = ((T.wordSystem (isTripleSegal_diagramTriple hZ)).pair hf hh
      (rfl : 1 + 1 = 2)).pair.mark)
    (hend : levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) u.edge =
      mapPoint (pinnedMap ((chainFibre (diagramTriple Z)).map
        (pairShape (isTripleSegal_diagramTriple hZ) (mark x) (mark y) (mark x)).compMap)) c) :
    ∃ v₀, Nonempty ((T.wordSystem (isTripleSegal_diagramTriple hZ)).Zigzags hf hh u v₀) :=
  T.exists_zigzags_of_isUnitSquare (isTripleSegal_diagramTriple hZ) hf hh
    (rlp_plane_map_zero hF hZ) (isCompleteSegalSpace_plane hZ _) (isCompleteSegalSpace_plane hZ _)
    c hm hend.symm (isAdjointable_plane hA _)
    (isUnitSquare_plane_of_isUnitCorner hZ hP hy
      ((congrArg (fun s => imageAt (planeIso Z).hom (mapPoint (chainForget _) s)) hue).trans hbox)
      ((congrArg (fun s => Bridge.mapPoint (planeIso Z).hom (Bridge.mapPoint (chainForget _) s))
        hct).trans htop))
    (isCompleteSegalSpace_chainFibre_row (isCompleteSegalSpace_diagramTriple hZ))

end CobordismGeneral.Exchange
