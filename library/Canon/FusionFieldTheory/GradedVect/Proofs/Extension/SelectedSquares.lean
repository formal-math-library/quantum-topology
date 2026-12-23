/-
A selected square passes two different arrows across both sides of an oriented boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.BirthExchange
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedMinimum

/-!
# The two sides at a selected square

Let an oriented theory be the point on the bordisms without points, read in a diagram, and let
two different arrows pass from the idle value to the value at the arc of the cap across the image
of a selected square which shares columns and arrow with one over the minimum. If they pass in the
same way across the two saddles and the cyclic permutations hold at both births, then they pass
across all pinned squares over the lower side, and so over the upper side.

* `FusionFieldTheory.Extension.hasSquareTwoCells_sides_of_selected`: **the two sides.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values (planeVertex)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex)
open FusionFieldTheory.CircleValue (curves pointLines emptyLines toPointLines arcCurve)
open FusionFieldTheory.TwoDim
open scoped Bicategory
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  (hd : HasDuals C)
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Local.model C}
  {π : pointDiagram ⟶ Local.model C}
  (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
  {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  (hF : Canon.IsInjectivelyFibrant Z) (ψ : Local.model C ⟶ Z) {φ : forgetLast ⋙ curves ⟶ Z}
  (h : levelInclusion ≫ G ≫ ψ = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)
  {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀)
  (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  {e a : LabelBicat hZ oneLabel}
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _)

include hC hd hG hr in
/-- **The two sides at a selected square.** Two different arrows passing from the idle value to the
value at the arc of the cap across the image of a selected square pass across every pinned square
over the lower side and over the upper side, when they are the same at the two saddles and cyclic
permutations hold at the middle pairs of both births with marks in the components of values. -/
theorem hasSquareTwoCells_sides_of_selected (hue : markOf (pinnedMark _) u = e.mark)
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
    (hsel : HasTwoCells hA hs ht (P ◁ (idleIso f hfx).hom ≫ (ρ_ P).hom)
      (P ◁ (HoPoint.edgeHom (p := f.point) (q := g.point)
        (imageAt (pinnedMap (diagramCellsMap ψ)) k) hf hg : f ⟶ g) ≫ V))
    (hc : ∀ b ∈ ({firstBirth, secondBirth} : Set _), ∀ {x y : LabelBicat hZ oneLabel} (Fa : e ⟶ x)
      (Fb : e ⟶ y) (g₀ : y ⟶ y) (f₁ : x ⟶ x),
      (∃ d, SSet.π₀.mk x.mark =
        SSet.π₀.mk (((G ≫ ψ).app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) d)) →
      (∃ d, SSet.π₀.mk y.mark =
        SSet.π₀.mk (((G ≫ ψ).app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) d)) →
      HasCyclicArrows (hA := hA) hs ht Fa Fb
        (IsMiddlePair ((mapSpace.postcomp _ (G ≫ ψ)).app (op ⦋0⦌) b) hZ g₀ f₁))
    (hsaddle : HaveSameTwoCells (hA := hA) h hW hu hF hs ht
      ((birthOriented.app _).app (op ⦋0⦌) (saddleSide 0))
      ((birthOriented.app _).app (op ⦋0⦌) (saddleSide 1)) e)
    {z z' : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z = lowerMember)
    (hz' : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z' =
      upperMember) :
    (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z e ∧
      (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z' e := by
  have hlow := (hasSquareTwoCells_iff_of_selected (hA := hA) hG hF ψ h hr rfl hW hu hs ht hue hk'
    hcol harr hkcol hf hg hfx hV ((congrArg SSet.π₀.mk hz).trans π₀_mk_lowerMember)).2 hsel
  exact ⟨hlow, (hasSquareTwoCells_lowerMember_iff_upperMember_of_saddle (hA := hA) h hW hu hF hs
    ht hC hd rfl hue hc hsaddle hz hz').1 hlow⟩

end FusionFieldTheory.Extension
