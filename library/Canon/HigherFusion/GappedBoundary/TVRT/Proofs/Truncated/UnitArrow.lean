/-
The unit of an adjunction cell as a 2-morphism of a complete Segal space.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.CircleTheory
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.NamedUnit
import Canon.Lemmas.FurtherTheory.CircleValue.Proofs.Insertion

/-!
# The unit of an adjunction cell as a 2-morphism

An arrow of a complete `n`-fold Segal space in the component of the right adjoint of an adjunction
cell has a left adjoint, and the unit of that adjunction can be taken in the component of the unit
which the cell names.

## Main statements

* `FurtherProofs.TVRT.cellClass_arrowHom_map`: the component of a 2-morphism of the homotopy
  bicategory is that of the arrow between arrows that it comes from.
* `FurtherProofs.TVRT.exists_isUnitArrow_of_unitCounitCellOf`: the unit of an adjunction cell is
  a unit.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  HigherFusion FurtherTheory BraidedDualizability.Reading
open CobordismLow.DimensionTwo.DualPart
open CobordismLurie.DualizablePart (cellClass cellClass_comp_left cellClass_comp_right)
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open BraidedDualizability (toPoints toPoints_map_homMk)

noncomputable section

namespace FurtherProofs.TVRT

/-- The component under the arrow of a class, on the points of the first direction. -/
theorem edgeClass_toPoints_map {m : ℕ} {Y : NUpleSimplicialSpace.{v} (m + 1)}
    (hY : IsCompleteNFoldSegal Y) {f g : Y.Obj} (θ : (Y.homSpace f g).Obj) :
    (HoPoint.arrow ((toPoints hY).map (hoCat.homMk θ))).edgeClass =
      SSet.π₀.mk (objMap (homSpaceArrow Y f g) θ) :=
  (congrArg (fun t => (HoPoint.arrow t).edgeClass) (toPoints_map_homMk hY θ)).trans
    (SSet.mapπ₀_mk _ _)

/-- The component under the 2-morphism of a class of arrows between arrows. -/
theorem cellClass_markedHom_map {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {f g : hoCat (X.homSpace x y)} (φ : f ⟶ g) :
    cellClass (pinnedι (X.cells 1)) ((markedHom hX x y).map φ) =
      SSet.mapπ₀ ((homSpaceArrow X x y).app (op ((consFunctor n).obj (⦋1⦌, zeroIndex n))) ≫
          (cellsLevel X (op ⦋1⦌)).app (op ⦋1⦌))
        (HoPoint.arrow ((toPoints (isCompleteNFoldSegal_homSpace hX x y)).map φ)).edgeClass := by
  have hp : (pinHom X x y).app (op ⦋1⦌) ≫ ((pinnedι (X.cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌) =
      (homSpaceArrow X x y).app (op ((consFunctor n).obj (⦋1⦌, zeroIndex n))) ≫
        (cellsLevel X (op ⦋1⦌)).app (op ⦋1⦌) :=
    hoPullback.map_fst _ _ _ (congrArg (fun t => t.app (op ⦋1⦌)) (ends_comp_endsBack X))
      (congrArg (fun t => t.app (op ⦋1⦌)) (objPoints_comp_endsBack X x y))
  let s := HoPoint.arrow ((toPoints (isCompleteNFoldSegal_homSpace hX x y)).map φ)
  refine (congrArg (fun u : HoArrow ((pinned (X.cells 1)) _⦋1⦌) =>
    (u.map ((pinnedι (X.cells 1)).app (op ⦋1⦌))).edgeClass) (HoPoint.arrow_map (pinHom X x y)
      ((toPoints (isCompleteNFoldSegal_homSpace hX x y)).map φ))).trans ?_
  refine (FusionFieldTheory.edgeClass_map _ _).trans
    ((congrArg (SSet.mapπ₀ _) (FusionFieldTheory.edgeClass_map (pinHom X x y) s)).trans ?_)
  exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans (congrArg (SSet.mapπ₀ · s.edgeClass) hp)

/-- The component under the 2-morphism of an arrow between arrows. -/
theorem cellClass_arrowHom_map {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {f g : hoCat (X.homSpace x y)} (φ : f ⟶ g) :
    cellClass (pinnedι (X.cells 1)) ((arrowHom hX x y).map φ) =
      SSet.mapπ₀ ((homSpaceArrow X x y).app (op ((consFunctor (n + 1)).obj
            (⦋1⦌, zeroIndex (n + 1)))) ≫ (cellsLevel (n := n + 1) X (op ⦋1⦌)).app (op ⦋1⦌))
        (HoPoint.arrow ((toPoints (isCompleteNFoldSegal_homSpace hX x y)).map φ)).edgeClass := by
  refine (@cellClass_markedHom_map (n + 1) X hX x y f g φ).trans ?_
  exact congrArg (fun F : hoCat (X.homSpace x y) ⥤
      HoPoint (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hX x y)).1 =>
    SSet.mapπ₀ _ (HoPoint.arrow (F.map φ)).edgeClass) rfl

/-- Isomorphisms of the adjoints and of the ends keep the component of a unit. -/
theorem cellClass_conj_unit {W W' : SimplicialObject (SimplicialObject SSet.{v})} {S : Type v}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} (φ : W ⟶ W')
    (hc : IsCompleteSegalSpace (W' _⦋1⦌)) {a b : MarkedBicat h} {f f' : a ⟶ b} {g g' : b ⟶ a}
    (adj : Bicategory.Adjunction f g) (i : f ≅ f') (k : g ≅ g') {r s : a ⟶ a} (j : r ≅ 𝟙 a)
    (l : s ≅ f' ≫ g') :
    cellClass φ (j.hom ≫
        (Canon.BicatAdjunction.ofIsoRight (Canon.BicatAdjunction.ofIsoLeft adj i) k).unit ≫
          l.inv) = cellClass φ adj.unit :=
  (cellClass_comp_left φ hc j _).trans ((cellClass_comp_right φ hc _ l.symm).trans
    ((cellClass_comp_right φ hc _ (Bicategory.whiskerLeftIso f' k)).trans
      (cellClass_comp_right φ hc adj.unit (Bicategory.whiskerRightIso i g))))

/-- Over the right adjoint of an adjunction cell is an arrow with a left adjoint and a unit in the
component of the unit of the cell. -/
theorem exists_adjoint_of_unitCounitCellOf {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {z : levelPoint (X.cells 1) 4}
    {η₀ ε₀ : HoArrow ((X.cells 1) _⦋1⦌)} (h : UnitCounitCellOf (X.cells 1) z η₀ ε₀)
    (q : (X.curry _⦋1⦌).Obj)
    (hq : SSet.π₀.mk (Arm.arrowPoint X q) = SSet.π₀.mk (edgeOf (X.cells 1) z 2 3)) :
    ∃ (u p : X.Obj) (c : (X.homSpace u p).Obj) (a : (X.homSpace p u).Obj)
      (adj : Bicategory.Adjunction ((markedHom hX u p).obj (hoCat.mk c))
        ((markedHom hX p u).obj (hoCat.mk a))),
      objMap (homSpaceArrow X p u) a = q ∧
        cellClass (pinnedι (X.cells 1)) adj.unit = η₀.edgeClass := by
  let hr := isSegalSpace_oneCells_row hX.1.1
  let hc := isSegalSpace_oneCells_column hX.1.1
  have h₁ : IsCompleteSegalSpace ((X.cells 1) _⦋1⦌) :=
    CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _
  obtain ⟨p, u, a, rfl⟩ := exists_homSpaceArrow_eq X q
  obtain ⟨f, adj, hadj⟩ := exists_adjunction_of_unitCounitCellOf hr hc h₁
    (isCompleteSegalSpace_oneCells_two hX) ((markedHom hX p u).obj (hoCat.mk a)) h
    ((congrArg SSet.π₀.mk (Arm.mapPoint_pinnedι_markedHom hX a)).trans hq)
  have := essSurj_markedHom hX u p
  obtain ⟨c, hc⟩ := hoCat.mk_bijective.2 ((markedHom hX u p).objPreimage f)
  let i : f ≅ (markedHom hX u p).obj (hoCat.mk c) :=
    ((markedHom hX u p).mapIso (eqToIso hc) ≪≫ (markedHom hX u p).objObjPreimageIso f).symm
  exact ⟨u, p, c, a, Canon.BicatAdjunction.ofIsoLeft adj i, rfl,
    (cellClass_comp_right (pinnedι (X.cells 1)) h₁ adj.unit
      (Bicategory.whiskerRightIso i _)).trans hadj⟩

/-- 2-morphisms with their cells in one component are in one component. -/
theorem π₀_mk_eq_of_cellsLevel {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} {x y : X.Obj}
    {f g : (X.homSpace x y).Obj} (θ : ((X.homSpace x y).homSpace f g).Obj)
    (d : ((X.curry _⦋1⦌).curry _⦋1⦌).Obj)
    (h : SSet.mapπ₀ ((homSpaceArrow X x y).app (op ((consFunctor (n + 1)).obj
            (⦋1⦌, zeroIndex (n + 1)))) ≫ (cellsLevel (n := n + 1) X (op ⦋1⦌)).app (op ⦋1⦌))
        (SSet.π₀.mk (objMap (homSpaceArrow (X.homSpace x y) f g) θ)) =
      SSet.π₀.mk (((cellsLevel (n := n + 1) X (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) d)) :
    SSet.π₀.mk (objMap (homSpaceArrow (X.homSpace x y) f g ≫
      (curryMap (homSpaceArrow X x y)).app (op ⦋1⦌)) θ) = SSet.π₀.mk d := by
  have id' : ∀ z, (((cellsPlace (n := n + 1) X).hom.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
      (((cellsLevel (n := n + 1) X (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z) = z := fun z =>
    congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z) (cellsPlace X).inv_hom_id
  exact (congrArg SSet.π₀.mk (id' _)).symm.trans ((π₀_mk_app_eq
    (((cellsPlace (n := n + 1) X).hom.app (op ⦋1⦌)).app (op ⦋1⦌))
      ((SSet.mapπ₀_mk _ _).symm.trans h)).trans (congrArg SSet.π₀.mk (id' _)))

set_option maxHeartbeats 400000 in
-- elaboration unfolds the levels of the mapping objects
/-- **The unit of an adjunction cell is a unit.** Over the right adjoint of an adjunction cell is
an arrow with a left adjoint and a unit in the component of the unit of the cell. -/
theorem exists_isUnitArrow_of_unitCounitCellOf {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {z : levelPoint (X.cells 1) 4}
    {η₀ ε₀ : HoArrow ((X.cells 1) _⦋1⦌)} (h : UnitCounitCellOf (X.cells 1) z η₀ ε₀)
    (q : (X.curry _⦋1⦌).Obj)
    (hq : SSet.π₀.mk (Arm.arrowPoint (n := n + 1) X q) = SSet.π₀.mk (edgeOf (X.cells 1) z 2 3))
    (d : ((X.curry _⦋1⦌).curry _⦋1⦌).Obj)
    (hd : η₀.edgeClass =
      SSet.π₀.mk (((cellsLevel (n := n + 1) X (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) d)) :
    ∃ (u p : X.Obj) (c : (X.homSpace u p).Obj) (a : (X.homSpace p u).Obj)
      (w : (X.homSpace u u).Obj) (τ : (arrowSpan hX u p u).Point c a w)
      (η : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)),
      IsUnitArrow hX τ η ∧ SSet.π₀.mk (objMap (homSpaceArrow X p u) a) = SSet.π₀.mk q ∧
      SSet.π₀.mk (objMap (homSpaceArrow (X.homSpace u u) (X.idHom u) w ≫
        (curryMap (homSpaceArrow X u u)).app (op ⦋1⦌)) η.as) = SSet.π₀.mk d := by
  obtain ⟨u, p, c₀, a₀, adj, rfl, hadj⟩ :=
    exists_adjoint_of_unitCounitCellOf (n := n + 1) hX h q hq
  let s := arrowSpan hX u p u
  obtain ⟨t, ⟨ic⟩, ⟨ia⟩⟩ := exists_obj_prod _ _ s.isPairSpan.isEquivalence (hoCat.mk c₀)
    (hoCat.mk a₀)
  obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 t
  let τ : s.Point (objMap s.first t) (objMap s.second t) (objMap s.third t) := ⟨t, rfl, rfl, rfl⟩
  have h₁ : IsCompleteSegalSpace ((X.cells 1) _⦋1⦌) :=
    CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _
  let i := ((arrowHom hX u p).mapIso ic).symm
  let k := ((arrowHom hX p u).mapIso ia).symm
  let adj' := Canon.BicatAdjunction.ofIsoRight (Canon.BicatAdjunction.ofIsoLeft adj i) k
  obtain ⟨j⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX u
  let l := (arrowFrame hX u p u).iso τ
  obtain ⟨ψ, hψ⟩ := (arrowHom hX u u).map_surjective (j.hom ≫ adj'.unit ≫ l.inv)
  have e : cellClass (pinnedι (X.cells 1)) ((arrowHom hX u u).map ψ) = η₀.edgeClass := by
    rw [hψ]
    exact (cellClass_conj_unit (pinnedι (X.cells 1)) h₁ adj i k j l).trans hadj
  rw [cellClass_arrowHom_map] at e
  obtain ⟨θ, rfl⟩ := hoCat.exists_homMk_eq
    (isCompleteNFoldSegal_homSpace hX u u).1.isSegalSpace_zeroSlice ψ
  refine ⟨u, p, _, _, _, τ, hoCat.mk θ, ⟨adj', j, hψ⟩, ?_, ?_⟩
  · exact π₀_mk_app_eq ((homSpaceArrow X p u).app (op (zeroIndex (n + 2))))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX p u) _ _).1
        (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hX p u) ia))
  · exact π₀_mk_eq_of_cellsLevel θ d
      ((congrArg (SSet.mapπ₀ _) (edgeClass_toPoints_map _ θ).symm).trans (e.trans hd))

end FurtherProofs.TVRT
