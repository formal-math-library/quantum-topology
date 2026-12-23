/-
The moved counit over the upper side is selected with the value on the arc.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedFrames
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideSelections

/-!
# Selections in the frame of a selected boundary

Let two different arrows pass across the squares over the two sides read in a diagram. If the cell
`γ` to the long edge of the selected boundary keeps the values on the middle row, a cell giving
the value on the arc, read before along the image of `γ`, has two different arrows with the image
of the upper side in the frame.

## Main results

* `FusionFieldTheory.Extension.comp_eq_of_whiskerLeft_rightUnitor`: selections of one value.
* `FusionFieldTheory.Extension.hasTwoCells_upper_of_selected`: **the upper side is selected.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values (planeVertex)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap curves pointLines emptyLines toPointLines arcCurve)
open FusionFieldTheory.TwoDim
open SimplexCategory (const σ)
open scoped Bicategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FusionFieldTheory.Extension

universe w₁ v₁ u₁

/-- Selections of one value at an invertible boundary are equal. -/
theorem comp_eq_of_whiskerLeft_rightUnitor {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B}
    {P : a ⟶ b} (hP : IsInvertible P) {f g : b ⟶ b} {x : f ⟶ g} {y : g ⟶ 𝟙 b} {z : f ⟶ 𝟙 b}
    {V : P ≫ f ⟶ P} (h₁ : P ◁ x ≫ P ◁ y ≫ (ρ_ P).hom = V) (h₂ : P ◁ z ≫ (ρ_ P).hom = V) :
    x ≫ y = z := by
  obtain ⟨P', ⟨d₁⟩, ⟨d₂⟩⟩ := hP
  refine ((Bicategory.precompEquivalenceOfIso d₁ d₂ b).fullyFaithfulFunctor.map_bijective
    _ _).1 ?_
  change P ◁ (x ≫ y) = P ◁ z
  rw [← cancel_mono (ρ_ P).hom, Bicategory.whiskerLeft_comp, Category.assoc, h₁, h₂]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  (hF : Canon.IsInjectivelyFibrant Z) (ψ : model C ⟶ Z)
  {v : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ model C} {π : pointDiagram ⟶ model C}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ strictHom v)
  (hψ : levelInclusion ≫ G ≫ ψ =
    Functor.whiskerLeft forgetLast orientedSlice ≫ strictHom v ≫ ψ)
  (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
  {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)
  {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary (strictHom v ≫ ψ) (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀)
  (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _)
  {a : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}

include hG hr in
/-- **The upper side is selected.** Where two different arrows pass across the squares over the
sides, the value on the arc after the image of a cell that keeps the middle values has two
different arrows with the image of the upper side closed to the idle row. -/
theorem hasTwoCells_upper_of_selected
    {zl zu zk : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hzl : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl = lowerMember)
    (hzu : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu = upperMember)
    (hzk : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk =
      minimumMember)
    (hlv : ∀ j : Fin 2,
      columnAt j ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) =
        idleColumn (pinPoint (pointCell π 0 0)))
    (huv : ∀ j : Fin 2,
      columnAt j ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) =
        idleColumn (pinPoint (pointCell π 0 0)))
    {Fr g g₀ : a ⟶ a}
    (hfl : edgeSource (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) = Fr.edge)
    (hgl : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) = g.edge)
    (hgu : edgeSource (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) = g.edge)
    (hfu : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) = Fr.edge)
    (hfx : Fr.edge = levelMap (σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)))
    (hg₀ : startOf g₀.edge = pinPoint (pointCell π 0 0))
    {e : LabelBicat hZ oneLabel} (hue : markOf (pinnedMark _) u = e.mark)
    (hl : ∀ z, (pullback.snd _ _ : (orientedMembers hψ 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z =
      lowerMember → (orientedMembers hψ 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z e)
    (hb : ∀ z, (pullback.snd _ _ : (orientedMembers hψ 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z =
      upperMember → (orientedMembers hψ 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z e)
    (γ : g ≅ g₀)
    (hγ : ∀ {P : e ⟶ (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
        (Functor.curry.map ψ) oneLabel).obj a},
      IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
        (targetPin ψ (pinPoint (pointCell π 0 0))) P.edge →
      ∀ (V : P ≫ (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
          (Functor.curry.map ψ) oneLabel).map g ⟶ P) (V' : P ≫ (targetMap
          (Local.isSymmetricMonoidalComplete_curry_model hC) hZ (Functor.curry.map ψ) oneLabel).map
          g₀ ⟶ P),
        IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
          (orientedMembers h 1).curve 1).app (op ⦋0⦌) zl)) V →
        IsRowValue W₀ u
          ((arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V' →
        P ◁ (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ (Functor.curry.map ψ)
            oneLabel).map₂ γ.hom ≫ V' = V)
    {w : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ (Functor.curry.map ψ)
        oneLabel).map g₀ ⟶ 𝟙 ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
        (Functor.curry.map ψ) oneLabel).obj a)} {Q : e ⟶ (targetMap
        (Local.isSymmetricMonoidalComplete_curry_model hC) hZ (Functor.curry.map ψ) oneLabel).obj a}
    (hQ : IsInvertible Q)
    (hw : IsRowValue W₀ u
      ((arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex)))
      (Bicategory.whiskerLeft (c := (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
          (Functor.curry.map ψ) oneLabel).obj a) Q w ≫ (ρ_ Q).hom)) :
    HasTwoCells hA hs ht ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
        (Functor.curry.map ψ) oneLabel).map₂ γ.hom ≫ w)
      ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ (Functor.curry.map ψ)
          oneLabel).map₂ ((HoPoint.edgeHom (p := g.point) (q := Fr.point) _ hgu hfu : g ⟶ Fr) ≫
        (idleIso Fr hfx).hom) ≫ ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
            (Functor.curry.map ψ) oneLabel).mapId a).hom) := by
  let Φ := pinnedMap (diagramCellsMap ψ)
  let x := pinPoint (pointCell π 0 0)
  have hval : ∀ z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌,
      imageAt (pinnedι _) (imageAt Φ ((pullback.fst _ _ :
        (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) =
      ((G ≫ ψ).app _).app (op ⦋0⦌) ((pullback.snd _ _ :
        (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) := fun z ↦
    (imageAt_pinnedι_pinnedMap _ _).trans
      (congrArg (imageAt (diagramCellsMap ψ)) ((orientedMembers h 1).imageAt_fst_eq_value z))
  obtain ⟨Zl, hZl, hZlm⟩ := (orientedMembers hψ 1).exists_pins (hval zl)
  obtain ⟨Zu, hZu, hZum⟩ := (orientedMembers hψ 1).exists_pins (hval zu)
  have hcols : ∀ {K : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
      (_ : ∀ j : Fin 2, columnAt j K = idleColumn x) (j : Fin 2),
      columnAt j (imageAt Φ K) = idleColumn (targetPin ψ x) := fun hK j ↦ by
    rw [columnAt_imageAt, hK j]
    exact (rowAt_imageAt Φ _ _).symm
  have hQb : IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
      (targetPin ψ x) Q.edge := by
    have e₀ := hw.isBoundary.1
    rw [show startOf ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
        (Functor.curry.map ψ) oneLabel).map g₀).edge = targetPin ψ x from
        (levelMap_mapPoint _ _ g₀.edge).trans (congrArg (mapPoint Φ) hg₀),
      ← imageCurve_upperRow_minimumMember h hzk, cutsAt_imageCurve,
      imageCurve_cutsAt_row_of_mem h hr
        (fun j ↦ (hzk.trans minimumMember_eq_idleMember).symm ▸
          idleMember_column_mem j (cornerSquare planeVertex))] at e₀
    exact e₀
  have hrow : ∀ {K : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
      {K' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌} {R : a ⟶ a} (j : Fin 2),
      K' = imageAt Φ K → rowAt (const ⦋0⦌ ⦋1⦌ j) K = R.edge →
      rowAt (const ⦋0⦌ ⦋1⦌ j) K' = ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
          (Functor.curry.map ψ) oneLabel).map R).edge := fun {K K' R} j hK hR ↦ by
    rw [hK, rowAt_imageAt]
    exact congrArg (mapPoint Φ) hR
  have hfx' : ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
      (Functor.curry.map ψ) oneLabel).map Fr).edge = levelMap (σ (0 : Fin 1)) (targetPin ψ x) :=
    (congrArg (mapPoint Φ) hfx).trans (levelMap_mapPoint Φ _ x).symm
  have hp : imageAt (pinnedι _) (targetPin ψ x) =
      ((π ≫ ψ).app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) HigherCat.pointVertex :=
    (imageAt_pinnedι_pinnedMap _ _).trans
      (congrArg (imageAt (diagramCellsMap ψ)) (mapPoint_pinnedι_pinPoint _))
  have hGψ : orientedEmpty.ι ≫ G ≫ ψ = toPoint orientedEmpty.toDiagram ≫ π ≫ ψ := by
    rw [← Category.assoc, hG, Category.assoc]
  obtain ⟨V, n, hV, hn, -, hnu⟩ := exists_selection_of_sides hF hψ hGψ hr hW hu hp hs ht hue
    (hl Zl (hZlm.trans hzl)) (hb Zu (hZum.trans hzu)) (fun j ↦ hZl ▸ hcols hlv j)
    (fun j ↦ hZu ▸ hcols huv j) (hZlm.trans hzl) (hZum.trans hzu)
    (f := (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ (Functor.curry.map ψ)
        oneLabel).map Fr) (g := (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
        (Functor.curry.map ψ) oneLabel).map g) (hrow 0 hZl hfl) (hrow 1 hZl hgl) (hrow 0 hZu hgu)
    (hrow 1 hZu hfu) hfx' hQ hQb
  have hV' : IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
      (orientedMembers h 1).curve 1).app (op ⦋0⦌) zl)) V := by
    convert hV using 2
    change (rowCurves 1 1).app (op ⦋0⦌) _ = (rowCurves 1 1).app (op ⦋0⦌) _
    exact congrArg ((rowCurves 1 1).app (op ⦋0⦌))
      (((orientedMembers h 1).snd_pinMap_app _ _ zl).trans
        ((congrArg _ (hzl.trans (hZlm.trans hzl).symm)).trans
          ((orientedMembers hψ 1).snd_pinMap_app _ _ Zl).symm))
  have hnw : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ (Functor.curry.map ψ)
      oneLabel).map₂ γ.hom ≫ w = n ≫ (idleIso ((targetMap
      (Local.isSymmetricMonoidalComplete_curry_model hC) hZ (Functor.curry.map ψ) oneLabel).map Fr)
      hfx').hom :=
    comp_eq_of_whiskerLeft_rightUnitor hQ (hγ hQb V _ hV' hw) hn
  have hKu : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ (Functor.curry.map ψ)
      oneLabel).map₂ (HoPoint.edgeHom (p := g.point) (q := Fr.point) _ hgu hfu : g ⟶ Fr) =
      HoPoint.edgeHom (p := ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
          (Functor.curry.map ψ) oneLabel).map g).point) (q := ((targetMap
          (Local.isSymmetricMonoidalComplete_curry_model hC) hZ (Functor.curry.map ψ) oneLabel).map
          Fr).point)
        ((pullback.fst _ _ : (orientedMembers hψ 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) Zu)
          (hrow 0 hZu hgu) (hrow 1 hZu hfu) :=
    HoPoint.arrow_injective ((cellArrowOf_targetHom
        (hC := Local.isSymmetricMonoidalComplete_curry_model hC) (hC' := hZ)
        (Functor.curry.map ψ) rfl rfl
        (HoPoint.edgeHom (p := g.point) (q := Fr.point) _ hgu hfu : g ⟶ Fr)).trans
      ((congrArg (HoArrow.map _) (HoPoint.arrow_edgeHom _ hgu hfu)).trans
        ((HoArrow.map_ofEdge (Φ.app (op ⦋1⦌)) _).trans
          ((congrArg HoArrow.ofEdge hZu.symm).trans (HoPoint.arrow_edgeHom _ _ _).symm))))
  have hidle : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
      (Functor.curry.map ψ) oneLabel).map₂ (idleIso Fr hfx).hom ≫ ((targetMap
      (Local.isSymmetricMonoidalComplete_curry_model hC) hZ (Functor.curry.map ψ) oneLabel).mapId
      a).hom =
      (idleIso ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
          (Functor.curry.map ψ) oneLabel).map Fr) hfx').hom :=
    map₂_idleIso (targetMarkMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ
      (Functor.curry.map ψ) oneLabel) hfx
  rw [PrelaxFunctor.map₂_comp, Category.assoc, hidle, hnw, hKu]
  exact (hasTwoCells_comp_right_iff hs ht _ _ _).2 hnu

end FusionFieldTheory.Extension
