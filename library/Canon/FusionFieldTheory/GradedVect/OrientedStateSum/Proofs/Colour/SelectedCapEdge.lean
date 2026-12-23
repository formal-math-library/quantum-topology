/-
The idle value of a theory of the plane joined to the square of its cap.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CapSquares
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.UnitCap

/-!
# The square of the cap of a theory of the plane

A theory of the plane whose cap lies in the component of a map out of the corner over the boundary
of the cap has, after any map of models, its value on the square of the cap joined over the sides
to the image of the square of that map.

## Main results

* `FusionFieldTheory.Colour.squareRim_diagramCellsMap`: **the sides are natural in the model.**
* `FusionFieldTheory.Colour.exists_idleEdge_map`: **the edge to the idle value.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (model part pairCorner)
open CobordismLow.Slices (directionSimplices)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (planeCap)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Colour

set_option backward.isDefEq.respectTransparency false

variable {Z Z' : CobordismLow.Local.Diagram 2} (β : Z ⟶ Z')

/-- **The sides of squares are natural in the model.** -/
theorem squareRim_diagramCellsMap :
    ((diagramCellsMap β).app (op ⦋1⦌)).app (op ⦋1⦌) ≫ squareRim Z' =
      squareRim Z ≫ mapSpace.postcomp _ β := by
  have h : mapSpace.postcomp _ β ≫ (unitValue Z').hom =
      (unitValue Z).hom ≫ ((diagramCellsMap β).app (op ⦋1⦌)).app (op ⦋1⦌) := rfl
  rw [← cancel_epi (unitValue Z).hom, ← reassoc_of% h]
  simp only [squareBoundary, squareRim, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The idle value joined to the square of the cap.** A theory of the plane with the cap in the
component of a corner over the boundary of the cap has, after a map of models, its value at the
square of the cap joined over the sides to the image of the square of the corner. -/
theorem exists_idleEdge_map (hC : IsSymmetricMonoidalComplete C)
    {t : fieldBord (frameType 2 2) ⟶ model C} {s : directionSimplices _⦋0⦌}
    {b : (mapSpace (part CobordismLow.Local.cornerBoundary).toDiagram (model C)) _⦋0⦌}
    {y : (mapSpace (part pairCorner).toDiagram (model C)) _⦋0⦌}
    {ht : (cornerBoundaryMap (model C)).app (op ⦋0⦌)
      ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom t)) = b}
    {hy : (cornerBoundaryMap (model C)).app (op ⦋0⦌) y = b}
    (h : SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) _ ht) =
      SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) y hy))
    (a : model C ⟶ model C') :
    ∃ P : SSet.Edge
        ((((diagramCellsMap a).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (cornerBox y))
        ((idleValue (t ≫ a)).app (op ⦋0⦌) (cornerSquare s)),
      (squareRim (model C')).app (op ⦋1⦌) P.edge = (Rims (model C')).σ 0
        ((squareRim (model C')).app (op ⦋0⦌)
          ((((diagramCellsMap a).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (cornerBox y))) := by
  have hF := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  obtain ⟨e, he⟩ := exists_edge_cornerBox hF h.symm
  obtain ⟨w, c, -, hc, -⟩ := CobordismLow.Local.exists_isPushout_pairCorner
  have himg : (idleValue t).app (op ⦋0⦌) (cornerSquare s) =
      cornerBox ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom t)) := by
    rw [idleValue_app t (c ≫ planeCap s) _ (cornerSquare_val s c hc), Category.assoc,
      ← mapSpace.precomp_ofHom c, ← mapSpace.precomp_ofHom (planeCap s)]
    exact unitValue_precomp hc cornerVertices_zero cornerVertices_one le_rfl _ _
  let A := ((diagramCellsMap a).app (op ⦋1⦌)).app (op ⦋1⦌)
  have hA : idleValue (t ≫ a) = idleValue t ≫ A := rfl
  refine ⟨SSet.Edge.mk (e.map A).edge (e.map A).src_eq ((e.map A).tgt_eq.trans ?_), ?_⟩
  · rw [hA, NatTrans.comp_app_apply, himg]
  · change (A ≫ squareRim (model C')).app (op ⦋1⦌) e.edge =
      (Rims (model C')).σ 0 ((A ≫ squareRim (model C')).app (op ⦋0⦌) (cornerBox y))
    rw [squareRim_diagramCellsMap, NatTrans.comp_app_apply, he, SSet.σ_naturality_apply]
    rfl

end FusionFieldTheory.Colour
