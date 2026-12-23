/-
Arrows in the image of an inclusion of components as edges of the pinned space of cells.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.DualityData
import Canon.FusionFieldTheory.Framed.Proofs.Converse.EdgeClasses
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.Proofs.Converse.PinnedInclusion

/-!
# Arrows in the image of an inclusion of components

Let `f` be levelwise the inclusion of a union of path components of a complete (n+2)-fold Segal
space. An arrow whose class is the image of an arrow, up to isomorphisms, has its two objects and
its underlying point of the cells in the image, and so its edge of the pinned space of cells is
the image of such an edge.

* `FusionFieldTheory.IsImageClass.mem_range`: the objects and the underlying point.
* `FusionFieldTheory.exists_mapPoint_pinnedMap_arrFunctor`: the edge.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge NUpleSimplicialSpace
  CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable

namespace FusionFieldTheory

variable {n : ℕ} {X' X : NUpleSimplicialSpace.{u} (n + 2)} {f : X' ⟶ X}

/-- Isomorphic objects of the homotopy category lie in one component. -/
theorem π₀_eq_of_iso (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (i : (hoCat.mk x : hoCat X) ≅ hoCat.mk y) : SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 i.hom
  have h := π₀_eq_of_isIso_arrow (isCompleteSegalSpace_zeroSlice hX)
    (HoPoint.arrow ((zeroFunctor hX).map i.hom)) ((HoPoint.isIso_iff _).1 inferInstance)
  change SSet.π₀.mk (X.objZero x) = SSet.π₀.mk (X.objZero y) at h
  let g : zeroIndex (n + 2) ⟶ (consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)) :=
    fun v => SimplexCategory.const _ _ 0
  have e : ∀ z : X.Obj, (X.map g.op).app (op ⦋0⦌) (X.objZero z) = z := fun z => by
    have h := congrArg (fun t => (X.map t.op).app (op ⦋0⦌) z)
      (hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _))
    simp only [op_comp, op_id, X.map_comp, X.map_id] at h
    exact h
  have h' := congrArg (SSet.mapπ₀ (X.map g.op)) h
  exact (congrArg SSet.π₀.mk (e x)).symm.trans ((SSet.mapπ₀_mk (X.map g.op) _).symm.trans
    (h'.trans ((SSet.mapπ₀_mk (X.map g.op) _).trans (congrArg SSet.π₀.mk (e y)))))

/-- An arrow whose class is an image up to isomorphisms has its objects and its underlying point
in the image. -/
theorem IsImageClass.mem_range (hX : IsCompleteNFoldSegal X)
    (hf : ∀ K, IsComponentInclusion (f.app K)) {x y : X.Obj} (p : (X.homSpace x y).Obj)
    (h : IsImageClass f (hoCat.homMk p)) :
    x ∈ Set.range (objMap f) ∧ y ∈ Set.range (objMap f) ∧
      mapPoint (pinnedι (X.cells 1)) ((arrFunctor hX x y).obj (hoCat.mk p)).edge ∈
        Set.range (mapPoint (Bridge.cellsMap 1 f)) := by
  obtain ⟨x', y', a, i, j, hi, hj, h⟩ := h
  refine ⟨((hf _).mem_range_of_π₀_eq (π₀_eq_of_iso hX (asIso i))).2 ⟨x', rfl⟩,
    ((hf _).mem_range_of_π₀_eq (π₀_eq_of_iso hX (asIso j))).1 ⟨y', rfl⟩, ?_⟩
  let Φ := zeroFunctor hX
  have hc := isCompleteSegalSpace_zeroSlice hX
  have h₁ : Φ.map (hoCat.homMk p) = Φ.map i ≫ Φ.map ((hoCat.map f).map (hoCat.homMk a)) ≫ Φ.map j :=
    (congrArg Φ.map h).trans ((Φ.map_comp _ _).trans (congrArg (_ ≫ ·) (Φ.map_comp _ _)))
  have e : (zeroArrow p).edgeClass =
      SSet.mapπ₀ ((levelsMap f).app (op ⦋1⦌)) (zeroArrow a).edgeClass := by
    refine (congrArg HoArrow.edgeClass ((arrow_zeroFunctor_map_homMk hX p).symm.trans
      (congrArg HoPoint.arrow h₁))).trans ((edgeClass_comp_left hc (Φ.map i) _).trans
        ((edgeClass_comp_right hc _ (Φ.map j)).trans ?_))
    exact (congrArg (fun t => (HoPoint.arrow (Φ.map t)).edgeClass)
      (hoCat.map_map_homMk f a)).trans
      ((congrArg HoArrow.edgeClass ((arrow_zeroFunctor_map_homMk hX _).trans
        (zeroArrow_objMap f a))).trans (edgeClass_map _ _))
  let E := lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let O := lift (X.objPoint x) (X.objPoint y)
  let k₀ : (Fin (n + 1) → SimplexCategory)ᵒᵖ := (onePlace n).op.obj (op ⦋0⦌)
  let t : (op (zeroIndex (n + 1)) : (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶ k₀ :=
    (toZero k₀.unop).op
  let q := (hoPullback.fst (E.app (op (zeroIndex (n + 1)))) (O.app _)).app (op ⦋0⦌) p
  obtain ⟨c, hc'⟩ : SSet.π₀.mk q ∈ Set.range (SSet.mapπ₀ ((levelsMap f).app (op ⦋1⦌))) :=
    ⟨_, e.symm⟩
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc'
  obtain ⟨w', hw'⟩ := ((hf _).mem_range_of_π₀_eq hc').1 ⟨w, rfl⟩
  have hn : (hoPullback.fst (E.app k₀) (O.app k₀)).app (op ⦋0⦌)
      ((X.homSpace x y).objZero p) = ((X.curry.obj (op ⦋1⦌)).map t).app (op ⦋0⦌) q :=
    congrArg (fun k => k.app (op ⦋0⦌) p) ((hoPullbackFunctor.fst E O).naturality t)
  rw [mapPoint_pinnedι_arrFunctor]
  refine ⟨((cellsPlace X').inv.app (op ⦋1⦌)).app (op ⦋0⦌) |>.app (op ⦋0⦌)
    (((X'.curry.obj (op ⦋1⦌)).map t).app (op ⦋0⦌) w'), ?_⟩
  refine Eq.trans ?_ (congrArg (fun k => ((placeInv X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) k) hn).symm
  rw [← hw']
  have e₁ := congrArg (fun k => k.app (op ⦋0⦌) (((X'.curry.obj (op ⦋1⦌)).map t).app (op ⦋0⦌) w'))
    (f.naturality (cellPlaceIso (n := n) ⦋1⦌ ⦋0⦌).inv.op)
  have e₂ := congrArg (fun k => k.app (op ⦋0⦌) w') (((curryMap f).app (op ⦋1⦌)).naturality t)
  exact e₁.trans (congrArg _ e₂)

/-- The edge of an arrow with its objects and its underlying point in the image is the image of an
edge of the pinned space. -/
theorem exists_mapPoint_pinnedMap_arrFunctor (hX : IsCompleteNFoldSegal X)
    (hf : ∀ K, IsComponentInclusion (f.app K)) {x y : X.Obj} (p : (X.homSpace x y).Obj)
    (h : IsImageClass f (hoCat.homMk p)) :
    ∃ e : levelPoint (pinned (X'.cells 1)) 1, mapPoint (pinnedMap (Bridge.cellsMap 1 f)) e =
      ((arrFunctor hX x y).obj (hoCat.mk p)).edge := by
  obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, hp⟩ := h.mem_range hX hf p
  have hmark : ∀ z : X'.Obj,
      mapPoint (Bridge.cellsMap 1 f) (objMark X' z) = objMark X (objMap f z) := fun z =>
    congrArg (fun k => k.app (op ⦋0⦌) z)
      (f.naturality (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op)
  refine exists_mapPoint_pinnedMap_eq (Bridge.cellsMap 1 f) (fun _ _ => hf _) _ hp fun v => ?_
  have hv := congrFun (marksLeg_pairPins X _ _ (op ⦋0⦌)
    ((zeroFunctor (isCompleteNFoldSegal_homSpace hX _ _)).obj (hoCat.mk p)).point) v
  fin_cases v
  · exact ⟨objMark X' x', (hmark x').trans hv.symm⟩
  · exact ⟨objMark X' y', (hmark y').trans hv.symm⟩

end FusionFieldTheory
