/-
Adjunctions of arrows in the image of a part with adjoints.
-/
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ImageEdges

/-!
# Adjunctions of arrows in the image of a part with adjoints

Let `f` be levelwise the inclusion of a union of path components between complete (n+3)-fold
Segal spaces, whose source admits adjoints for 1-morphisms. An arrow whose class is the image of
an arrow up to isomorphisms has adjoints on both sides in the homotopy bicategory of the cells,
with units that lie over the image.

* `FusionFieldTheory.isAdjointable_of_admitsAdjoints`: with adjoints every arrow is adjointable.
* `FusionFieldTheory.exists_adjunction_arrFunctor`: the two adjunctions.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge NUpleSimplicialSpace
  CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable

open scoped Bicategory

namespace FusionFieldTheory

variable {n : ℕ} {X' X : NUpleSimplicialSpace.{u} (n + 2)}

/-- In a complete fold Segal space with adjoints for 1-morphisms every arrow of the cells is
adjointable. -/
theorem isAdjointable_of_admitsAdjoints (hX : IsCompleteNFoldSegal X) (h : AdmitsAdjoints 1 X)
    (g : levelPoint (X.cells 1) 1) : IsAdjointable (X.cells 1) g := by
  refine ⟨Set.univ, trivial, fun g _ => ?_⟩
  obtain ⟨⟨l, ω, hω, -, e, he, hs, ht⟩, r, ω', hω', ⟨e', he', hs', ht'⟩, -⟩ := h g
  have hc := CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (j := 1)
    (by omega : 1 < n + 2) (hX.2.2 _) (op ⦋1⦌)
  exact ⟨⟨ω', hω', ((congrArg SSet.π₀.mk hs').symm.trans ((π₀_eq_of_isIso_arrow hc e' he').trans
      (congrArg SSet.π₀.mk ht'))).symm, trivial⟩,
    ω, hω, ((congrArg SSet.π₀.mk hs).symm.trans ((π₀_eq_of_isIso_arrow hc e he).trans
      (congrArg SSet.π₀.mk ht))).symm, trivial⟩

/-- A 2-morphism of the homotopy bicategory of the cells of `X` lies over the image of `f`. -/
def IsOverImage (hX : IsCompleteNFoldSegal X) (f : X' ⟶ X)
    {a b : MarkedBicat (isMarked_cells hX)} {g g' : a ⟶ b} (φ : g ⟶ g') : Prop :=
  SSet.mapπ₀ (((pinnedι (X.cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌))
      (HoPoint.arrow (p := MarkedArr.point g) (q := MarkedArr.point g') φ).edgeClass ∈
    Set.range (SSet.mapπ₀ (((Bridge.cellsMap 1 f).app (op ⦋1⦌)).app (op ⦋1⦌)))

/-- Composing with invertible cells does not change whether a cell lies over the image. -/
theorem isOverImage_iff_comp (hX : IsCompleteNFoldSegal X) (f : X' ⟶ X)
    {a b : MarkedBicat (isMarked_cells hX)} {g₀ g g' g₁ : a ⟶ b} (i : g₀ ≅ g) (φ : g ⟶ g')
    (j : g' ≅ g₁) :
    IsOverImage hX f (i.hom ≫ φ ≫ j.hom) ↔ IsOverImage hX f φ := by
  let G := HoPoint.map (hZ := (isMarked_cells hX).isPinned.segal 1)
    (hZ' := hX.1.1.isSegalSpace_cells_row (j := 1) (by omega) (op ⦋1⦌))
    ((pinnedι (X.cells 1)).app (op ⦋1⦌))
  have hc := CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (j := 1)
    (by omega : 1 < n + 2) (hX.2.2 _) (op ⦋1⦌)
  have : IsIso (C := HoPoint ((isMarked_cells hX).isPinned.segal 1)) (X := MarkedArr.point g₀)
      (Y := MarkedArr.point g) i.hom := ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩
  have : IsIso (C := HoPoint ((isMarked_cells hX).isPinned.segal 1)) (X := MarkedArr.point g')
      (Y := MarkedArr.point g₁) j.hom := ⟨j.inv, j.hom_inv_id, j.inv_hom_id⟩
  have e : ∀ {g g' : a ⟶ b} (φ : g ⟶ g'),
      SSet.mapπ₀ (((pinnedι (X.cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌))
        (HoPoint.arrow (p := MarkedArr.point g) (q := MarkedArr.point g') φ).edgeClass =
      (HoPoint.arrow (G.map (X := MarkedArr.point g) (Y := MarkedArr.point g') φ)).edgeClass :=
    fun φ => (edgeClass_map _ _).symm.trans
      (congrArg HoArrow.edgeClass (HoPoint.arrow_map _ _).symm)
  unfold IsOverImage
  rw [e, e]
  refine Iff.of_eq (congrArg (· ∈ _) ?_)
  refine (congrArg (fun t => (HoPoint.arrow t).edgeClass) ((G.map_comp (X := MarkedArr.point g₀)
    (Y := MarkedArr.point g) (Z := MarkedArr.point g₁) i.hom _).trans (congrArg (_ ≫ ·)
      (G.map_comp (X := MarkedArr.point g) (Y := MarkedArr.point g') (Z := MarkedArr.point g₁)
        φ j.hom)))).trans ?_
  exact (edgeClass_comp_left hc _ _).trans (edgeClass_comp_right hc _ _)

/-- An arrow whose class is an image is a right and a left adjoint, with units over the image. -/
theorem exists_adjunction_arrFunctor (hX' : IsCompleteNFoldSegal X') (hX : IsCompleteNFoldSegal X)
    {f : X' ⟶ X} (hf : ∀ K, IsComponentInclusion (f.app K)) (hd : AdmitsAdjoints 1 X')
    {x y : X.Obj} (p : (X.homSpace x y).Obj) (h : IsImageClass f (hoCat.homMk p)) :
    (∃ (g : pt hX y ⟶ pt hX x) (adj : Bicategory.Adjunction g
        ((arrFunctor hX x y).obj (hoCat.mk p))), IsOverImage hX f adj.unit) ∧
      ∃ (g : pt hX y ⟶ pt hX x) (adj : Bicategory.Adjunction
        ((arrFunctor hX x y).obj (hoCat.mk p) : pt hX x ⟶ pt hX y) g),
        IsOverImage hX f adj.unit := by
  obtain ⟨e, he⟩ := exists_mapPoint_pinnedMap_arrFunctor hX hf p h
  have hr := fun a => hX'.1.1.isSegalSpace_cells_row (j := 1) (by omega) a
  have hc := fun b => hX'.1.1.isSegalSpace_cells_column (j := 1) one_pos (by omega) b
  let F := pinnedMarkMap (Bridge.cellsMap 1 f) hr hc
    (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
  let a : MarkedBicat (isMarked_pinned hr hc) := ⟨markOf (pinnedMark (X'.cells 1)) (startOf e)⟩
  let b : MarkedBicat (isMarked_pinned hr hc) := ⟨markOf (pinnedMark (X'.cells 1)) (endOf e)⟩
  let c : a ⟶ b := ⟨e, rfl, rfl⟩
  have hc₂ : IsCompleteSegalSpace ((X'.cells 1) _⦋2⦌) :=
    CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX'.2.2 _) _
  obtain ⟨gl, ⟨al⟩⟩ := exists_leftAdjoint hr hc hc₂ c (isAdjointable_of_admitsAdjoints hX' hd _)
  obtain ⟨gr, ⟨ar⟩⟩ := exists_rightAdjoint hr hc hc₂ c (isAdjointable_of_admitsAdjoints hX' hd _)
  have key : ∀ {a : MarkedBicat (isMarked_pinned hr hc)} {g g' : a ⟶ a} (φ : g ⟶ g'),
      IsOverImage hX f (F.pseudofunctor.map₂ φ) := by
    intro a g g' φ
    refine ⟨SSet.mapπ₀ (((pinnedι (X'.cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌))
      (HoPoint.arrow (p := MarkedArr.point g) (q := MarkedArr.point g') φ).edgeClass, ?_⟩
    refine (((edgeClass_map _ _).trans (congrArg _ (edgeClass_map _ _))).symm.trans ?_).trans
      (edgeClass_map _ _)
    refine congrArg HoArrow.edgeClass ?_
    refine Eq.trans ?_ (congrArg (HoArrow.map _) ((isMarked_pinned hr hc).isPinned.arrow_mapCell
      (isMarked_cells hX).isPinned (pinnedMap (Bridge.cellsMap 1 f))
      (x := g.edge) (y := g'.edge) (hx := rfl) (hy := rfl) φ)).symm
    rw [HoArrow.map_map, HoArrow.map_map]
    exact congrArg (fun t => HoArrow.map t _)
      (congrArg (fun t => t.app (op ⦋1⦌)) (pinnedMap_comp_pinnedι (Bridge.cellsMap 1 f))).symm
  have transfer : ∀ {x y : MarkedBicat (isMarked_cells hX)} (g : x ⟶ y),
      (F.arr c).edge = g.edge →
      (∃ (g' : y ⟶ x) (adj : Bicategory.Adjunction g' g), IsOverImage hX f adj.unit) ∧
        ∃ (g' : y ⟶ x) (adj : Bicategory.Adjunction g g'), IsOverImage hX f adj.unit := by
    rintro ⟨x⟩ ⟨y⟩ ⟨g, hs, ht⟩ rfl
    obtain rfl : x = (F.obj a).mark := hs.symm.trans (F.arr c).start_eq
    obtain rfl : y = (F.obj b).mark := ht.symm.trans (F.arr c).end_eq
    exact ⟨⟨_, F.pseudofunctor.mapAdjunction al, (isOverImage_iff_comp hX f
        (F.pseudofunctor.mapId b).symm _ (F.pseudofunctor.mapComp gl c)).2 (key _)⟩,
      ⟨_, F.pseudofunctor.mapAdjunction ar, (isOverImage_iff_comp hX f
        (F.pseudofunctor.mapId a).symm _ (F.pseudofunctor.mapComp c gr)).2 (key _)⟩⟩
  exact transfer _ he

end FusionFieldTheory
