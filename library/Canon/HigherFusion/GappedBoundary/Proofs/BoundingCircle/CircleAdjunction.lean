import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.TensorCat.TC.Presentation

/-!
# Adjoint classes of an adjunction cell

An adjunction cell of the 1- and 2-cells of a complete fold Segal space whose edge `23` lies over
an arrow `e` gives a class left adjoint to that of `e` whose composite with it is the class of an
arrow over the edge `13` of the cell.

## Main definitions

* `HigherFusion.Arm.arrowPoint`: the 1-cell of a point of the space of all arrows.

## Main results

* `HigherFusion.Arm.exists_isAdjointPair_of_isAdjunctionCell`
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart BraidedDualizability.Reading
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.Arm

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}

/-- The 1-cell of a point of the space of all arrows. -/
def arrowPoint (X : NUpleSimplicialSpace.{v} (n + 2)) (q : (X.curry _⦋1⦌).Obj) :
    levelPoint (X.cells 1) 1 :=
  ((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.curry _⦋1⦌).objZero q)

/-- Arrows in one component have 1-cells in one component. -/
theorem π₀_mk_arrowPoint_congr {q q' : (X.curry _⦋1⦌).Obj}
    (h : SSet.π₀.mk q = SSet.π₀.mk q') :
    SSet.π₀.mk (arrowPoint X q) = SSet.π₀.mk (arrowPoint X q') :=
  π₀_mk_app_eq ((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌))
    (π₀_mk_app_eq ((X.curry _⦋1⦌).map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) h)

/-- The 1-morphism of an arrow lies over the 1-cell of that arrow. -/
theorem mapPoint_pinnedι_markedHom (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (a : (X.homSpace x y).Obj) :
    mapPoint (pinnedι (X.cells 1)) ((markedHom hX x y).obj (hoCat.mk a)).edge =
      arrowPoint X (objMap (homSpaceArrow X x y) a) := by
  rw [edge_markedHom]
  have h : mapPoint (pinnedι (X.cells 1))
      (((pinHom X x y).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.homSpace x y).objZero a)) =
      ((pinHom X x y ≫ (pinnedι (X.cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((X.homSpace x y).objZero a) := rfl
  rw [h]
  have e : pinHom X x y ≫ (pinnedι (X.cells 1)).app (op ⦋1⦌) =
      Functor.whiskerLeft (onePlace n).op (homSpaceArrow X x y) ≫ cellsLevel X (op ⦋1⦌) := by
    refine NatTrans.ext (funext fun b => ?_)
    exact hoPullback.map_fst _ _ _ (congrArg (fun t => t.app b) (ends_comp_endsBack X))
      (congrArg (fun t => t.app b) (objPoints_comp_endsBack X x y))
  rw [e]
  exact congrArg (((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
    (congrArg (fun k => k.app (op ⦋0⦌) a)
      ((homSpaceArrow X x y).naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))

/-- **An adjunction cell over an arrow `e` gives a class left adjoint to that of `e`, whose
composite with it is over the long edge of the middle triangle.** -/
theorem exists_isAdjointPair_of_isAdjunctionCell (hX : IsCompleteNFoldSegal X)
    {z : levelPoint (X.cells 1) 4} (hz : AdmitsAdjoints.IsAdjunctionCell (X.cells 1) z)
    {p u : X.Obj} (e : (X.homSpace p u).Obj)
    (he : SSet.π₀.mk (arrowPoint X (objMap (homSpaceArrow X p u) e)) =
      SSet.π₀.mk (edgeOf (X.cells 1) z 2 3)) :
    ∃ (c : (X.homSpace u p).Obj) (w : (X.homSpace u u).Obj),
      IsAdjointPair hX (hoCat.homMk c) (hoCat.homMk e) ∧
        hoCat.homMk c ≫ hoCat.homMk e = hoCat.homMk w ∧
        SSet.π₀.mk (arrowPoint X (objMap (homSpaceArrow X u u) w)) =
          SSet.π₀.mk (edgeOf (X.cells 1) z 1 3) := by
  let hr := isSegalSpace_oneCells_row hX.1.1
  let hc := isSegalSpace_oneCells_column hX.1.1
  let E := (markedHom hX p u).obj (hoCat.mk e)
  obtain ⟨ω, α, β, _, _, η, ε, hω, hπ, hd⟩ := exists_pinned_adjunction hr hc
    (isCompleteSegalSpace_oneCells_two hX) hz E.edge
    ((congrArg SSet.π₀.mk (mapPoint_pinnedι_markedHom hX e)).trans he)
  obtain ⟨b', a', f, g, hf, hg, ⟨adj⟩⟩ :=
    exists_adjunction (h := isMarked_pinned hr hc) hd
  have eg : SSet.π₀.mk g.edge = SSet.π₀.mk E.edge := hg ▸ hπ
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : a' = (markedObj hX p).mark := g.start_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ eg)).trans E.start_eq)
  obtain rfl : b' = (markedObj hX u).mark := g.end_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ eg)).trans E.end_eq)
  obtain ⟨j⟩ := HoPoint.nonempty_iso_of_π₀_eq
    (hZ := (isMarked_pinned hr hc).isPinned.segal 1) (p := g.point) (q := E.point) eg
  obtain ⟨c, ⟨i⟩⟩ : ∃ c : (X.homSpace u p).Obj,
      Nonempty ((markedHom hX u p).obj (hoCat.mk c) ≅ f) := by
    have := essSurj_markedHom hX u p
    obtain ⟨c, hc'⟩ := hoCat.mk_bijective.2 ((markedHom hX u p).objPreimage f)
    exact ⟨c, ⟨(markedHom hX u p).mapIso (eqToIso hc') ≪≫
      (markedHom hX u p).objObjPreimageIso f⟩⟩
  obtain ⟨w, hw⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice
    (hoCat.homMk c ≫ hoCat.homMk e)
  obtain ⟨k⟩ := nonempty_markedHom_comp_iso hX hw.symm
  refine ⟨c, w, ⟨c, e, rfl, rfl, ⟨(adj.ofIsoLeft i.symm).ofIsoRight (isoOfCell j)⟩⟩, hw.symm, ?_⟩
  let l : compArr f g ≅ (markedHom hX u u).obj (hoCat.mk w) :=
    (Bicategory.whiskerRightIso i.symm g) ≪≫
      Bicategory.whiskerLeftIso _ (isoOfCell j) ≪≫ k
  have h₁ := π₀_mapPoint_eq_of_iso hr hc
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _)
    (asIso (middleBracket (h := isMarked_pinned hr hc) (f := f) (g := g) (ω := ω)
      (eqToIso (congrArg HoPoint.mk hf.symm)) (eqToIso (congrArg HoPoint.mk hg.symm))) ≪≫
        ⟨l.hom, l.inv, l.hom_inv_id, l.inv_hom_id⟩)
  refine (congrArg SSet.π₀.mk (mapPoint_pinnedι_markedHom hX w)).symm.trans (h₁.symm.trans ?_)
  exact congrArg SSet.π₀.mk ((edgeOf_map (pinnedι (X.cells 1)) ω 1 3).symm.trans
    (congrArg (fun t => edgeOf (X.cells 1) t 1 3) hω))

end HigherFusion.Arm

end
