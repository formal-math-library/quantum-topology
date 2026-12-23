/-
The two sides at a selected square, read in a power of the fibrant model by constant families.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ClosesFirst
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CyclicPower
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.HeadMark
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SaddleClosings
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SaddleExchange
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedSquares

/-!
# The two sides at a selected square of constant families

In a power of the fibrant model read by constant families the head of a boundary at the unit and
the values of a theory are constant families. So the cyclic permutations at the births hold when
they hold between constant families on objects of the target, and the two saddles are left to the
closings by the two elbows.

## Main results

* `FusionFieldTheory.Extension.π₀_mk_mark_eq_of_pin`: the mark of a pin is in its component.
* `FusionFieldTheory.Extension.hasSquareTwoCells_sides_of_constPower`: **the two sides.**
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values (planeVertex)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight)
open FusionFieldTheory.CircleValue (curves pointLines emptyLines toPointLines arcCurve unitVertices
  headCell headRestrict tailRestrict pointFrom)
open FusionFieldTheory.TwoDim
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

/-- The mark of a pin is in the component of its image. -/
theorem π₀_mk_mark_eq_of_pin {Z : Local.Diagram 2}
    {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)} {e : LabelBicat hZ oneLabel}
    {u : levelPoint (pinned (diagramCells Z)) 0} (hue : markOf (pinnedMark _) u = e.mark) :
    SSet.π₀.mk e.mark = SSet.π₀.mk (imageAt (pinnedι _) u) :=
  ((π₀_mk_app_eq (((pinnedι _).app (op ⦋0⦌)).app (op ⦋0⦌))
      ((isMarked_label hZ oneLabel).π₀_eq_of_mark_eq
        (hue.trans (markOf_pinPoint e.mark).symm))).trans
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_pinPoint e.mark))).symm

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {K : SSet.{0}}
  {p : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}

variable {hM : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom K))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom K))}
  (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals (D ⋙ truncation 2 1))
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
  {φ : forgetLast ⋙ curves ⟶ model (D ⋙ truncation 2 1) ⋙ ihom K}
  (h : levelInclusion ≫ G ≫ constPower (model (D ⋙ truncation 2 1)) K =
    Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)
  {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ (model (D ⋙ truncation 2 1) ⋙ ihom K)}
  (hh : (Functor.whiskerLeft joinIndex q ≫ W₀) ≫
      headRestrict (model (D ⋙ truncation 2 1) ⋙ ihom K) =
    pointFrom _ ≫ unitVertices (D ⋙ truncation 2 1) p ≫
      constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) K)
  (ht : (Functor.whiskerLeft joinIndex q ≫ W₀) ≫
      tailRestrict (model (D ⋙ truncation 2 1) ⋙ ihom K) =
    Functor.whiskerRight joinRight (fieldBord (frameType 1 1)) ≫ φ)
  {U : ∀ m : SegalGamma, LabelBicat hM m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hM g).obj (U m) = U m')
  {u : ∀ m : ℕ, levelPoint (pinned (labelCells (model (D ⋙ truncation 2 1) ⋙ ihom K) m)) 0}
  (hu : ∀ m : ℕ, imageAt (pinnedι _) (u m) = headValue
    ((unitVertices (D ⋙ truncation 2 1) p ≫
        constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) K).app
          (Local.Index.mk m (cellIndex 0 0)) ≫
      (model (D ⋙ truncation 2 1) ⋙ ihom K).map (headCell m 0 0)) 0)
  (hue : ∀ m : ℕ, markOf (pinnedMark _) (u m) = (U m).mark)
  (huN : ∀ {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m'), labelPin g (u m) = u m')

include hD hd hG hr hh ht hU hue huN in
/-- **The two sides at a selected square of constant families.** Two different arrows passing
across the image of a selected square pass across all pinned squares over the lower side and over
the upper side, when the classes between constant families on objects have fixed morphisms and are
kept by cyclic permutation. -/
theorem hasSquareTwoCells_sides_of_constPower (hF : Canon.IsInjectivelyFibrant
      (model (D ⋙ truncation 2 1) ⋙ ihom K))
    (hcl : ∀ x y : (D.obj oneLabel).Obj,
      HasCyclicClassesAt ((powerTarget K).obj D) (constObj K x) (constObj K y))
    {a : LabelBicat hM oneLabel}
    {k k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk' : imageAt (pinnedι _) k' = (G.app _).app (op ⦋0⦌) minimumMember)
    (hcol : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) k' =
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) k)
    (harr : HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k' =
      HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k)
    (hkcol : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) k =
      (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))))
    {f g : a ⟶ a}
    (hf : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom K)) _⦋1⦌)
      (imageAt (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) K))) k) =
        f.edge)
    (hg : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom K)) _⦋1⦌)
      (imageAt (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) K))) k) =
        g.edge)
    (hfx : f.edge = levelMap (SimplexCategory.σ (0 : Fin 1))
      (mapPoint (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) K)))
        (pinPoint (pointCell π 0 0))))
    {P : U oneLabel ⟶ a} {V : P ≫ g ⟶ P}
    (hV : IsRowValue W₀ (u 1)
      ((arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V)
    (hsel : HasTwoCells hMA (modelPowerHom_comp_eq_id K (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id K (identityArrow_arrowTarget D))
      (Bicategory.whiskerLeft P (g := f) (h := 𝟙 a) (idleIso f hfx).hom ≫
        (Bicategory.rightUnitor P).hom)
      (Bicategory.whiskerLeft P (g := f) (h := g) (HoPoint.edgeHom (p := f.point) (q := g.point)
        (imageAt (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) K))) k)
          hf hg : f ⟶ g) ≫ V))
    {z z' : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z =
      lowerMember)
    (hz' : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z' =
      upperMember) :
    (orientedMembers h 1).HasSquareTwoCells (hA := hMA) (isStrictBoundary_of_eq φ _ _ hh ht 1)
        (hu 1) hF
        (modelPowerHom_comp_eq_id K (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id K (identityArrow_arrowTarget D)) z (U oneLabel) ∧
      (orientedMembers h 1).HasSquareTwoCells (hA := hMA) (isStrictBoundary_of_eq φ _ _ hh ht 1)
        (hu 1) hF
        (modelPowerHom_comp_eq_id K (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id K (identityArrow_arrowTarget D)) z' (U oneLabel) := by
  have hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1) :=
    (fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌
  obtain ⟨q₀, hq₀⟩ := exists_headValue_constPower K (unitVertices (D ⋙ truncation 2 1) p) 1
  refine hasSquareTwoCells_sides_of_selected hC hd hG hF _ h hr
    (isStrictBoundary_of_eq φ _ _ hh ht 1) (hu 1) _ _ (hue 1) hk' hcol harr hkcol hf hg hfx hV hsel
    ?_
    (haveSameTwoCells_saddleSides h (fun m => isStrictBoundary_of_eq φ _ _ hh ht m) hF _ _ hU hu
      hue huN (closesFirst h linearIndependent_saddleFrame hF _ hh ht hU hu hue huN _ _)
      (closesSecond h linearIndependent_saddleFrame hF _ hh ht hU hu hue huN _ _))
    hz hz'
  intro b _ x y Fa Fb g₀ f₁ hxd _
  exact hasCyclicArrows_constPower D K hD hcl G
    ⟨q₀, (π₀_mk_mark_eq_of_pin (hue 1)).trans ((congrArg SSet.π₀.mk (hu 1)).trans hq₀)⟩
    hxd Fa Fb _

end FusionFieldTheory.Extension
