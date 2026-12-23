/-
Edges of families which restrict to constants along loops of parameters.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionRestriction
import Canon.FusionFieldTheory.Proofs.Extension.LabelComposites
import Canon.FusionFieldTheory.Proofs.Powers.CircleConstant
import Canon.FusionFieldTheory.Proofs.Powers.FamilyCells

/-!
# Families which restrict to constants

In the power of the fibrant model over the circle the edge of a family of 1-morphisms whose loop
has the identity as arrow is isomorphic to the edge of the constant family at its base point, and
the edge of a family over parameters restricts along a loop to the edge of the restricted family.

## Main results

* `FusionFieldTheory.Extension.nonempty_iso_constant_family`: **over the circle.**
* `FusionFieldTheory.Extension.mapPoint_pre_labelEdge_family`: **along loops of parameters.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  MonoidalClosed
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory.Extension

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  {x y : (D.obj oneLabel).Obj}
  {hK : IsSymmetricMonoidalComplete ((powerTarget circle).obj D ⋙ truncation 2 1)}
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}

section Circle

variable {a b : LabelBicat hK oneLabel} {a' b' : LabelBicat hMK oneLabel}
  (ha : a.mark = labelMark (D := (powerTarget circle).obj D) (constObj circle x))
  (hb : b.mark = labelMark (D := (powerTarget circle).obj D) (constObj circle y))
  (ha' : (targetMap hK hMK (truncationPowerUnit circle D) oneLabel).obj a = a')
  (hb' : (targetMap hK hMK (truncationPowerUnit circle D) oneLabel).obj b = b')

include hD ha hb ha' hb' in
/-- **Over the circle.** The edge of a family of 1-morphisms whose loop has the identity as arrow
is isomorphic to that of the constant family at its base point. -/
theorem nonempty_iso_constant_family (w : circle ⟶ ((D.obj oneLabel).homSpace x y).core)
    {F G : a' ⟶ b'}
    (hF : F.edge = mapPoint (targetCellsMap (truncationPowerUnit circle D))
      (labelEdge ((powerTarget circle).obj D)
        (objMap (powerHomSpace circle (D.obj oneLabel) x y) (Canon.ihomVertex w))))
    (hG : G.edge = mapPoint (targetCellsMap (truncationPowerUnit circle D))
      (labelEdge ((powerTarget circle).obj D) (objMap (homSpaceMap
        (constPower (D.obj oneLabel) circle) x y) (w.app (op ⦋0⦌) circleBase))))
    (h : (pathArrow (circleProj ≫ w ≫ ((D.obj oneLabel).homSpace x y).map
        (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op)).map
          (constMap ((D.obj oneLabel).homSpace x y).zeroSlice) =
      HoArrow.id (((D.obj oneLabel).homSpace x y).objZero (w.app (op ⦋0⦌) circleBase))) :
    Nonempty (F ≅ G) := by
  have hDK := isSymmetricMonoidalComplete_powerTarget circle hD
  obtain ⟨L, -, hLe, -⟩ := exists_labelFunctor hDK (hC := hK) ha hb
  let Ψ := L ⋙ targetHom (truncationPowerUnit circle D) ha' hb'
  have hobj : ∀ (u) {H : a' ⟶ b'}, H.edge = mapPoint
      (targetCellsMap (truncationPowerUnit circle D)) (labelEdge ((powerTarget circle).obj D) u) →
      Ψ.obj (hoCat.mk u) = H := fun u H hH ↦ MarkedArr.ext'
    (((edge_targetHom _ ha' hb' _).trans (congrArg (mapPoint _) (hLe u))).trans hH.symm)
  obtain ⟨i⟩ := Powers.nonempty_hoCat_iso_constObj
    (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x y)
    ((isCompleteNFoldSegal_homSpace (hDK.2 oneLabel) (constObj circle x) (constObj circle y)).of_iso
      (asIso (powerHomSpace circle (D.obj oneLabel) x y)).symm) w h
  exact ⟨(eqToIso (hobj _ hF)).symm ≪≫
    Ψ.mapIso ((hoCat.map (powerHomSpace circle (D.obj oneLabel) x y)).mapIso i ≪≫
      eqToIso (congrArg hoCat.mk (objMap_powerHomSpace_constObj circle (D.obj oneLabel) x y _))) ≪≫
    eqToIso (hobj _ hG)⟩

end Circle

/-- Families of 1-morphisms between constants restrict to families. -/
theorem objMap_homSpaceMapOfEq_powerHomSpace_ihomVertex {n : ℕ}
    {Y : NUpleSimplicialSpace.{0} (n + 1)} {S K : SSet.{0}} (r : K ⟶ S) {x y : Y.Obj}
    (φ : powerSpace S Y ⟶ powerSpace K Y) (hφ : φ = Functor.whiskerLeft Y (pre r))
    (hx : objMap φ (constObj S x) = constObj K x) (hy : objMap φ (constObj S y) = constObj K y)
    (w : S ⟶ (Y.homSpace x y).core) :
    objMap (homSpaceMapOfEq φ hx hy) (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w)) =
      objMap (powerHomSpace K Y x y) (Canon.ihomVertex (r ≫ w)) := by
  subst hφ
  have e₁ : objMap (powerHomSpace S Y x y ≫ homSpaceMapOfEq _ hx hy) (Canon.ihomVertex w) =
      objMap (homSpaceMapOfEq _ hx hy) (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w)) :=
    NatTrans.comp_app_apply _ _ _ _
  have e₂ : objMap (Functor.whiskerLeft (Y.homSpace x y) (pre r))
      (Canon.ihomVertex w : (powerSpace S (Y.homSpace x y)).Obj) =
      (Canon.ihomVertex (r ≫ w) : (powerSpace K (Y.homSpace x y)).Obj) :=
    Canon.pre_app_ihomVertex r w
  have e₃ : objMap (Functor.whiskerLeft (Y.homSpace x y) (pre r) ≫ powerHomSpace K Y x y)
      (Canon.ihomVertex w : (powerSpace S (Y.homSpace x y)).Obj) =
      objMap (powerHomSpace K Y x y) (objMap (Functor.whiskerLeft (Y.homSpace x y) (pre r))
        (Canon.ihomVertex w : (powerSpace S (Y.homSpace x y)).Obj)) :=
    NatTrans.comp_app_apply _ _ _ _
  rw [← e₁, ← e₂, ← e₃, powerHomSpace_pre r Y x y hx hy]

/-- **Along loops of parameters.** The edge of a family over parameters restricts along a map of
the circle to the edge of the restricted family. -/
theorem mapPoint_pre_labelEdge_family {S : SSet.{0}} (r : circle ⟶ S)
    (w : S ⟶ ((D.obj oneLabel).homSpace x y).core) :
    mapPoint (targetCellsMap (Functor.curry.map
        (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre r))))
      (mapPoint (targetCellsMap (truncationPowerUnit S D))
        (labelEdge ((powerTarget S).obj D)
          (objMap (powerHomSpace S (D.obj oneLabel) x y) (Canon.ihomVertex w)))) =
      mapPoint (targetCellsMap (truncationPowerUnit circle D))
        (labelEdge ((powerTarget circle).obj D)
          (objMap (powerHomSpace circle (D.obj oneLabel) x y) (Canon.ihomVertex (r ≫ w)))) := by
  have hx : ∀ z : (D.obj oneLabel).Obj,
      objMap ((powerTargetPre r D).app oneLabel) (constObj S z) = constObj circle z := fun z ↦
    congrArg (fun φ ↦ objMap φ z) (constPower_whiskerLeft_pre (D.obj oneLabel) r)
  have hu := objMap_homSpaceMapOfEq_powerHomSpace_ihomVertex r
    ((powerTargetPre r D).app oneLabel) rfl (hx x) (hx y) w
  refine Eq.trans ?_ (congrArg (mapPoint _)
    (mapPoint_labelEdge_map (powerTargetPre r D) (hx x) (hx y) hu))
  rw [← mapPoint_pinnedMap_cellsMap_comp, ← mapPoint_pinnedMap_cellsMap_comp]
  exact congrArg (fun t ↦ mapPoint (pinnedMap (cellsMap 1 t)) _)
    (congrArg (fun t ↦ t.app oneLabel) (truncationPowerUnit_pre r D))

end FusionFieldTheory.Extension
