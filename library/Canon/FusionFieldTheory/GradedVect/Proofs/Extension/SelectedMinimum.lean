/-
Two different arrows at the minimum read at a selected square, after a map of targets.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MinimumSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedCorner

/-!
# The minimum at a selected square

Let an oriented theory of surfaces be the point on the bordisms without points and let a pinned
square over the value at the minimum have the columns and the arrow of a selected square with idle
bottom and columns. Read through a map of targets, two different arrows then pass across the
pinned squares in the component of the minimum exactly when they pass from the idle value to the
value at the arc of the cap across the image of the selected square.

* `FusionFieldTheory.Extension.hasSquareTwoCells_iff_of_selected`: **the selected square.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values (planeVertex)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex)
open FusionFieldTheory.CircleValue (curves pointLines emptyLines toPointLines arcCurve)
open FusionFieldTheory.TwoDim
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Local.model C}
  {π : pointDiagram ⟶ Local.model C}
  (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
  {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  (hF : Canon.IsInjectivelyFibrant Z) (ψ : Local.model C ⟶ Z) {φ : forgetLast ⋙ curves ⟶ Z}
  (h : levelInclusion ≫ G ≫ ψ = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)
  {W : joinIndex ⋙ curves ⟶ onLevels shiftLevels ⋙ Z}
  {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  (hW₀ : Functor.whiskerLeft joinIndex q ≫ W₀ = W)
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  {e a : LabelBicat hZ oneLabel}
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _)

include hG hr hW₀ in
/-- **The selected square.** When a pinned square `k'` over the value at the minimum has the
columns and the arrow of a square `k` with idle bottom and columns, two different arrows pass
across a pinned square in the component of the minimum exactly when they pass from the idle value
to the value at the arc of the cap across the image of `k`. -/
theorem hasSquareTwoCells_iff_of_selected (hue : markOf (pinnedMark _) u = e.mark)
    {k k' : ((pinned (diagramCells (Local.model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk' : imageAt (pinnedι _) k' = (G.app _).app (op ⦋0⦌) minimumMember)
    (hcol : (squareColumns (pinned (diagramCells (Local.model C))) (op ⦋1⦌)).app (op ⦋0⦌) k' =
      (squareColumns (pinned (diagramCells (Local.model C))) (op ⦋1⦌)).app (op ⦋0⦌) k)
    (harr : HoArrow.ofEdge (X := pinned (diagramCells (Local.model C)) _⦋1⦌) k' =
      HoArrow.ofEdge (X := pinned (diagramCells (Local.model C)) _⦋1⦌) k)
    (hkcol : (squareColumns (pinned (diagramCells (Local.model C))) (op ⦋1⦌)).app (op ⦋0⦌) k =
      (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))))
    {f g : a ⟶ a}
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      (imageAt (pinnedMap (diagramCellsMap ψ)) k) = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      (imageAt (pinnedMap (diagramCellsMap ψ)) k) = g.edge)
    (hfx : f.edge = levelMap (SimplexCategory.σ (0 : Fin 1))
      (mapPoint (pinnedMap (diagramCellsMap ψ)) (pinPoint (pointCell π 0 0))))
    {P : e ⟶ a} {V : P ≫ g ⟶ P}
    (hV : IsRowValue W₀ u
      ((arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V)
    {z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : SSet.π₀.mk ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
      SSet.π₀.mk minimumMember) :
    (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z e ↔
      HasTwoCells hA hs ht (P ◁ (idleIso f hfx).hom ≫ (ρ_ P).hom)
        (P ◁ (HoPoint.edgeHom (p := f.point) (q := g.point)
          (imageAt (pinnedMap (diagramCellsMap ψ)) k) hf hg : f ⟶ g) ≫ V) := by
  let Ψ := pinnedMap (diagramCellsMap ψ)
  let p := mapPoint Ψ (pinPoint (pointCell π 0 0))
  have hp : imageAt (pinnedι _) p =
      ((π ≫ ψ).app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) HigherCat.pointVertex :=
    (imageAt_pinnedι_pinnedMap _ _).trans
      (congrArg (imageAt (diagramCellsMap ψ)) (mapPoint_pinnedι_pinPoint _))
  have hk : imageAt (pinnedι _) (imageAt Ψ k') =
      ((G ≫ ψ).app _).app (op ⦋0⦌) minimumMember :=
    (imageAt_pinnedι_pinnedMap _ _).trans (congrArg (imageAt (diagramCellsMap ψ)) hk')
  have hcolv : ∀ v : Fin 2, columnAt v (imageAt Ψ k') = idleColumn p := fun v ↦ by
    rw [columnAt_imageAt]
    refine Eq.trans (congrArg (imageAt Ψ) (?_ : columnAt v k' =
      idleColumn (pinPoint (pointCell π 0 0)))) (rowAt_imageAt Ψ _ _).symm
    fin_cases v
    · exact congrArg Prod.fst (hcol.trans hkcol)
    · exact congrArg Prod.snd (hcol.trans hkcol)
  have hmap : HoArrow.ofEdge (X := pinned (diagramCells Z) _⦋1⦌) (imageAt Ψ k') =
      HoArrow.ofEdge (X := pinned (diagramCells Z) _⦋1⦌) (imageAt Ψ k) :=
    (HoArrow.map_ofEdge (Ψ.app (op ⦋1⦌)) k').symm.trans
      ((congrArg (fun c ↦ HoArrow.map (Ψ.app (op ⦋1⦌)) c) harr).trans
        (HoArrow.map_ofEdge (Ψ.app (op ⦋1⦌)) k))
  have hf' : edgeSource (pinned (diagramCells Z) _⦋1⦌) (imageAt Ψ k') = f.edge :=
    (congrArg HoArrow.src hmap).trans hf
  have hg' : edgeTarget (pinned (diagramCells Z) _⦋1⦌) (imageAt Ψ k') = g.edge :=
    (congrArg HoArrow.tgt hmap).trans hg
  have key := hasSquareTwoCells_iff_of_minimum (hA := hA) (G := G ≫ ψ) (π := π ≫ ψ) hF h
    (by rw [← Category.assoc, hG, Category.assoc]) hr hW₀ hW hu hp hs ht hue hk
    (Prod.ext (hcolv 0) (hcolv 1)) hf' hg' hfx hV hz
  rwa [show HoPoint.edgeHom (p := f.point) (q := g.point) (imageAt Ψ k') hf' hg' =
      HoPoint.edgeHom (p := f.point) (q := g.point) (imageAt Ψ k) hf hg from
    HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans
      (hmap.trans (HoPoint.arrow_edgeHom _ _ _).symm))] at key

end FusionFieldTheory.Extension
