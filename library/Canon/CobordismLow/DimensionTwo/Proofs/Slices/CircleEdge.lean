import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MinimumAttached
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CircleSides
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CornerEdge

/-!
# The right short edge of the coloured circle

Along the right short edge of the sides of the corner the map given by the coloured circle is the
upper elbow with the colours of the cap.

## Main results

* `CobordismLow.Slices.cornerEdge_comp_circleSides`: the equation on the edge.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat Canon.Bordism
open CobordismLow.Local (Index pairIndex vertexMap cornerSides part part_mono)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismLow.Slices

/-- The vertices of the edge under the cut circle are those of its upper half. -/
theorem circleRead_comp_edge :
    circleRead ≫ forgetLast.map
        (clipTop ≫ Local.faceHom edgeVertices (Function.Embedding.refl (Fin 1))) =
      upperEdge ≫ edgeRead := by
  refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun x ↦ ?_))))
  · refine (Semiadditive.valuesEquiv _ _).injective (funext fun β ↦ ?_)
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    show Function.extend (fun i : Fin 1 ↦ i.succ) Fin.succ (fun _ ↦ (0 : Fin 2)) (Fin.succ 0) = _
    exact (Fin.succ_injective 1).extend_apply _ _ 0
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    fin_cases x <;> rfl

/-- **Along the right short edge the sides are the upper elbow.** -/
theorem cornerEdge_comp_circleSides :
    cornerEdge ≫ circleSides = Functor.whiskerLeft forgetLast
      (DimensionOne.dualBase.arrow ≫ capUpperPairing ≫ recolour (partColours upperDirections)) := by
  refine (cancel_epi edgeCorep).1 ?_
  rw [← Category.assoc, edgeCorep_cornerEdge]
  have hr : DimensionOne.dualBase.arrow ≫ capUpperPairing ≫ recolour (partColours upperDirections) =
      elementMap (((recolour (capColour.comp (circlePoint 1))).app _).app _ lineArrowVertex) := by
    have e : DimensionOne.dualBase.arrow ≫ linePairing = elementMap lineArrowVertex :=
      pushout.inl_desc _ _ _
    rw [capUpperPairing, Category.assoc, reassoc_of% e]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ recolour (partColours upperDirections))
        (Local.elementMap_comp lineArrowVertex (recolour upperColour))).trans
          (Local.elementMap_comp _ _))
  rw [hr]
  refine Local.corep_hom_ext ?_
  let f : Index.mk 1 pairIndex ⟶ Index.mk 1 edgeIndex :=
    Local.faceHom edgeVertices (Function.Embedding.refl (Fin 1))
  have hmem : Local.face f ∈ Local.cornerBoundary := by
    have := ((cornerEdgeFace.app (Index.mk 1 edgeIndex)).app (op ⦋0⦌) (𝟙 _)).2
    exact Local.cornerSides_le ((congrArg (fun g ↦ Local.face g ∈ cornerSides)
      (Category.comp_id f)).mp this)
  have hz : (((cornerEdgeFace ≫ circleSides).app (Index.mk 1 edgeIndex)).app (op ⦋0⦌)) (𝟙 _) =
      ((sidesAt circleEdge (plainExtension circleEdge) (map_topTriangle_plainExtension circleEdge)
        map_constEnd_circleEdge).app (Index.mk 1 edgeIndex)).app (op ⦋0⦌) ⟨f, hmem⟩ := by
    change ((sidesAt circleEdge (plainExtension circleEdge)
        (map_topTriangle_plainExtension circleEdge) map_constEnd_circleEdge).app
          (Index.mk 1 edgeIndex)).app (op ⦋0⦌)
      (((Local.Sub.homOfLE (part_mono Local.cornerSides_le)).app (Index.mk 1 edgeIndex)).app
        (op ⦋0⦌)
        ((cornerEdgeFace.app (Index.mk 1 edgeIndex)).app (op ⦋0⦌) (𝟙 _))) =
      _
    exact congrArg _ (Subtype.ext (Category.comp_id f))
  have htop : OnTop f := fun x ↦ by fin_cases x; rfl
  rw [hz]
  refine (sidesAt_app circleEdge (plainExtension circleEdge)
    (map_topTriangle_plainExtension circleEdge) map_constEnd_circleEdge
      (d := Index.mk 1 edgeIndex) (l := op ⦋0⦌) ⟨f, hmem⟩).trans ?_
  unfold sidesValue
  rw [if_pos htop]
  show ((fieldBord (colouredFrameType Directions)).map (forgetLast.map (clipTop ≫ f))).app _
      (((colouredFields Directions).obj (Index.mk 1 cutEdgeIndex)).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op circleEdge) =
    ((elementMap (((recolour (capColour.comp (circlePoint 1))).app _).app _ lineArrowVertex)).app
      (forgetLast.obj (Index.mk 1 edgeIndex))).app (op ⦋0⦌)
        ((edgeCorep.app (Index.mk 1 edgeIndex)).app (op ⦋0⦌) (𝟙 _))
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  refine Eq.trans ?_ (congrArg (((elementMap
      (((recolour (capColour.comp (circlePoint 1))).app _).app _ lineArrowVertex)).app
        (forgetLast.obj (Index.mk 1 edgeIndex))).app (op ⦋0⦌))
    (elementMap_app_id (F := forgetLast ⋙ Local.corep (DimensionOne.Index.mk 1 1))
      (d := Index.mk 1 edgeIndex) edgeRead)).symm
  show _ = ((fieldBord (colouredFrameType Directions)).map edgeRead).app _
    (((fieldBord (colouredFrameType Directions)).obj (DimensionOne.Index.mk 1 1)).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _)
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply,
    ← map_circleVertex_upper, circleEdge, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← Functor.map_comp, circleRead_comp_edge]

end CobordismLow.Slices
