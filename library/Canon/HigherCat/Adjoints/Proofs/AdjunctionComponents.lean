import Canon.HigherCat.Adjoints.Proofs.HomCells
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjunction cells up to paths

In a bisimplicial Segal space with complete rows a 4-simplex that presents an adjunction is
determined, up to a path, by its left adjoint up to a path, and likewise by its right adjoint. So
the adjunction cells of `(k + 1)`-morphisms of a complete (N+1)-fold Segal space `X`, `0 < k < N`,
are up to paths those beneath the adjunction cells of `k`-morphisms of the spaces of arrows
`X(a, b)`, and the same holds for adjoint pairs.

## Main results

* `HigherCat.AdmitsAdjoints.π₀_eq_of_isAdjunctionCell_left`, `π₀_eq_of_isAdjunctionCell_right`
* `HigherCat.AdmitsAdjoints.isAdjunctionCell_iff_exists_homSpace`
* `HigherCat.AdmitsAdjoints.isAdjointPair_iff_exists_homSpace`
* `HigherCat.AdmitsAdjoints.exists_isAdjointPair_left_homSpace`,
  `exists_isAdjointPair_right_homSpace`: adjoints of a `k`-morphism of `X(a, b)` lie over the
  adjoints of the `(k + 1)`-morphism beneath it.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace HigherCat.AdmitsAdjoints

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} (h : IsMarked σ)

include h in
/-- A 4-simplex of a marked space is determined up to paths by its four short sides up to
paths. -/
theorem π₀_eq_four {ω ω' : levelPoint W 4}
    (e₀ : SSet.π₀.mk (edgeOf W ω 0 1) = SSet.π₀.mk (edgeOf W ω' 0 1))
    (e₁ : SSet.π₀.mk (edgeOf W ω 1 2) = SSet.π₀.mk (edgeOf W ω' 1 2))
    (e₂ : SSet.π₀.mk (edgeOf W ω 2 3) = SSet.π₀.mk (edgeOf W ω' 2 3))
    (e₃ : SSet.π₀.mk (edgeOf W ω 3 4) = SSet.π₀.mk (edgeOf W ω' 3 4)) :
    SSet.π₀.mk ω = SSet.π₀.mk ω' := by
  have := (h.column (op ⦋0⦌)).1 2
  have := (h.column (op ⦋0⦌)).1 0
  have : SSet.KanComplex ((W _⦋0⦌).obj (op ⦋0⦌)) := (h.row _).1 0
  have side : ∀ {i j : Fin 3} {i' j' : Fin 5} (θ : ⦋2⦌ ⟶ ⦋4⦌),
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left ≫ θ =
        SimplexCategory.mkOfLe i' (i' ⊔ j') le_sup_left →
      SSet.π₀.mk (edgeOf W ω i' j') = SSet.π₀.mk (edgeOf W ω' i' j') →
      SSet.π₀.mk (edgeOf W (levelMap θ ω) i j) = SSet.π₀.mk (edgeOf W (levelMap θ ω') i j) :=
    fun θ hθ e => (congrArg SSet.π₀.mk (IsPinned.levelMap_levelMap hθ ω)).trans
      (e.trans (congrArg SSet.π₀.mk (IsPinned.levelMap_levelMap hθ ω')).symm)
  exact π₀_eq_of_discrete (σ.app (op ⦋0⦌)) (h.mark _) ((h.column (op ⦋0⦌)).2 2 2)
    (h.π₀_eq_two (side _ (by decide) e₀) (side _ (by decide) e₁))
    (h.π₀_eq_two (side _ (by decide) e₂) (side _ (by decide) e₃))

variable (hc : IsCompleteSegalSpace (W _⦋1⦌))

include hc in
/-- In a marked space with a complete row of edges, edges joined by an invertible cell are in one
path component. -/
theorem π₀_eq_of_isIso_cell {x y : levelPoint W 1} (c : h.isPinned.Cell x y) [IsIso c] :
    SSet.π₀.mk x = SSet.π₀.mk y :=
  π₀_eq_of_isIso_arrow hc (HoPoint.arrow c) ((HoPoint.isIso_iff c).1 inferInstance)

variable {h}

include hc in
/-- Isomorphic edges between marks are in one path component when the row of edges is complete. -/
theorem π₀_edge_eq_of_iso {a b : MarkedBicat h} {f f' : a ⟶ b} (i : f ≅ f') :
    SSet.π₀.mk (MarkedArr.edge f) = SSet.π₀.mk (MarkedArr.edge f') :=
  have : IsIso (C := HoPoint (h.isPinned.segal 1)) (X := MarkedArr.point f)
    (Y := MarkedArr.point f') i.hom := ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩
  π₀_eq_of_isIso_cell h hc (x := MarkedArr.edge f) (y := MarkedArr.edge f') i.hom

include hc in
/-- Two adjunctions of a marked space on the same right adjoint are in one path component. -/
theorem π₀_eq_of_isTriangleData {a b : MarkedBicat h} (g : b ⟶ a) {ω ω' : levelPoint W 4}
    (hg : SSet.π₀.mk (edgeOf W ω 2 3) = SSet.π₀.mk (MarkedArr.edge g))
    (hg' : SSet.π₀.mk (edgeOf W ω' 2 3) = SSet.π₀.mk (MarkedArr.edge g))
    {α : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)}
    {β : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)} [IsIso α] [IsIso β]
    {η : h.isPinned.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)}
    {ε : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}
    (hd : h.isPinned.IsTriangleData α β η ε)
    {α' : h.isPinned.Cell (edgeOf W ω' 1 2) (edgeOf W ω' 3 4)}
    {β' : h.isPinned.Cell (edgeOf W ω' 0 1) (edgeOf W ω' 2 3)} [IsIso α'] [IsIso β']
    {η' : h.isPinned.Cell (edgeOf W ω' 1 1) (edgeOf W ω' 1 3)}
    {ε' : h.isPinned.Cell (edgeOf W ω' 0 2) (edgeOf W ω' 2 2)}
    (hd' : h.isPinned.IsTriangleData α' β' η' ε') :
    SSet.π₀.mk ω = SSet.π₀.mk ω' := by
  obtain ⟨f, hf, ⟨adj⟩⟩ := CobordismGeneral.Algebras.exists_adjunction_right g hg hd
  obtain ⟨f', hf', ⟨adj'⟩⟩ := CobordismGeneral.Algebras.exists_adjunction_right g hg' hd'
  have e : SSet.π₀.mk (edgeOf W ω 1 2) = SSet.π₀.mk (edgeOf W ω' 1 2) := by
    rw [← hf, ← hf']
    exact π₀_edge_eq_of_iso hc ((Bicategory.conjugateIsoEquiv adj' adj).symm (Iso.refl g))
  have e' := hg.trans hg'.symm
  exact π₀_eq_four h
    ((π₀_eq_of_isIso_cell h hc β).trans (e'.trans (π₀_eq_of_isIso_cell h hc β').symm)) e e'
    ((π₀_eq_of_isIso_cell h hc α).symm.trans (e.trans (π₀_eq_of_isIso_cell h hc α')))

end Marked

section Complete

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}
  (hY : ∀ a, IsCompleteSegalSpace (Y.obj a))
  (hY' : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hY hY'

/-- Adjunction cells with right adjoints in one path component are in one path component. -/
theorem π₀_eq_of_isAdjunctionCell_right {ω ω' : levelPoint Y 4} (hω : IsAdjunctionCell Y ω)
    (hω' : IsAdjunctionCell Y ω')
    (e : SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk (edgeOf Y ω' 2 3)) :
    SSet.π₀.mk ω = SSet.π₀.mk ω' := by
  have hYs := fun a => (hY a).1
  obtain ⟨a, b, c, hc⟩ := CobordismGeneral.Algebras.exists_markedArr_over hYs hY' (edgeOf Y ω 2 3)
  obtain ⟨w, α, β, _, _, η, ε, rfl, hw, hd⟩ := exists_pinned_adjunction hYs hY' (hY _) hω
    (MarkedArr.edge c) (congrArg SSet.π₀.mk hc)
  obtain ⟨w', α', β', _, _, η', ε', rfl, hw', hd'⟩ := exists_pinned_adjunction hYs hY' (hY _) hω'
    (MarkedArr.edge c) ((congrArg SSet.π₀.mk hc).trans e)
  exact π₀_mapPoint_eq (pinnedι Y) (π₀_eq_of_isTriangleData
    (CobordismLurie.RecursiveAdjoints.isCompleteSegalSpace_pinned_row hY _) c hw hw' hd hd')

/-- Adjunction cells with left adjoints in one path component are in one path component. -/
theorem π₀_eq_of_isAdjunctionCell_left {ω ω' : levelPoint Y 4} (hω : IsAdjunctionCell Y ω)
    (hω' : IsAdjunctionCell Y ω')
    (e : SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk (edgeOf Y ω' 1 2)) :
    SSet.π₀.mk ω = SSet.π₀.mk ω' := by
  have hYs := fun a => (hY a).1
  obtain ⟨a, b, c, hc⟩ := CobordismGeneral.Algebras.exists_markedArr_over hYs hY' (edgeOf Y ω 1 2)
  obtain ⟨w, α, β, _, _, η, ε, hw, hr, hd⟩ :=
    CobordismGeneral.Algebras.exists_pinned_adjunction_left hYs hY' (hY _) hω (MarkedArr.edge c)
      (congrArg SSet.π₀.mk hc)
  obtain ⟨w', α', β', _, _, η', ε', hw', hr', hd'⟩ :=
    CobordismGeneral.Algebras.exists_pinned_adjunction_left hYs hY' (hY _) hω' (MarkedArr.edge c)
      ((congrArg SSet.π₀.mk hc).trans e)
  obtain ⟨g, hg, ⟨adj⟩⟩ := CobordismGeneral.Algebras.exists_adjunction_left c hw hd
  obtain ⟨g', hg', ⟨adj'⟩⟩ := CobordismGeneral.Algebras.exists_adjunction_left c hw' hd'
  have i : SSet.π₀.mk (MarkedArr.edge g) = SSet.π₀.mk (MarkedArr.edge g') :=
    π₀_edge_eq_of_iso (CobordismLurie.RecursiveAdjoints.isCompleteSegalSpace_pinned_row hY _)
      (Bicategory.conjugateIsoEquiv adj adj' (Iso.refl c))
  rw [hg, hg'] at i
  exact π₀_eq_of_isAdjunctionCell_right hY hY' hω hω'
    (hr.symm.trans ((π₀_mapPoint_eq (pinnedι Y) i).trans hr'))

omit hY' in
/-- In a space with complete rows two 1-morphisms form an adjoint pair exactly when they are
joined by paths to the two sides of an adjunction cell. -/
theorem isAdjointPair_iff_exists_π₀ {l r : levelPoint Y 1} :
    IsAdjointPair Y l r ↔ ∃ ω : levelPoint Y 4, IsAdjunctionCell Y ω ∧
      SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk l ∧
      SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk r := by
  have : SSet.KanComplex ((Y _⦋1⦌) _⦋0⦌) := (hY (op ⦋1⦌)).1.kanComplex_obj (op ⦋0⦌)
  refine exists_congr fun ω => and_congr_right fun _ => and_congr ?_ ?_ <;>
  · refine ⟨fun ⟨e, he, hs, ht⟩ => ?_, fun e => exists_isIso_of_π₀_eq e.symm⟩
    exact (congrArg SSet.π₀.mk ht).symm.trans
      ((π₀_eq_of_isIso_arrow (hY _) e he).symm.trans (congrArg SSet.π₀.mk hs))

end Complete

/-- The rows of the cells of a complete n-fold Segal space are complete. -/
theorem isCompleteSegalSpace_cells_row {N j : ℕ} {X : NUpleSimplicialSpace.{u} N}
    (hX : IsCompleteNFoldSegal X) (hj : j < N) (a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((X.cells j).obj a) :=
  CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj (hX.2.2 ⟨j, hj⟩) a

section HomSpace

variable {N k : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)} (hX : IsCompleteNFoldSegal X)
  (hk : 0 < k) (hkN : k < N)

include hX hkN

/-- **Adjunction cells of `X` and of its spaces of arrows.** A 4-simplex of `(k + 1)`-morphisms of
`X` presents an adjunction exactly when it is joined by a path to one beneath a 4-simplex of
`k`-morphisms of some space of arrows that presents one. -/
theorem isAdjunctionCell_iff_exists_homSpace {z : levelPoint (X.cells (k + 1)) 4} :
    IsAdjunctionCell (X.cells (k + 1)) z ↔
      ∃ (a b : X.Obj) (w : levelPoint ((X.homSpace a b).cells k) 4),
        IsAdjunctionCell ((X.homSpace a b).cells k) w ∧
          SSet.π₀.mk (mapPoint (arrowCells X a b hk) w) = SSet.π₀.mk z := by
  have hr := isCompleteSegalSpace_cells_row hX (Nat.succ_lt_succ hkN)
  have hc := hX.1.1.isSegalSpace_cells_column k.succ_pos (Nat.succ_lt_succ hkN)
  refine ⟨fun hz => ?_, fun ⟨a, b, w, hw, e⟩ =>
    isAdjunctionCell_of_π₀_eq (fun a b => (hr a).1.kanComplex_obj b) e
      (UnitCounitCell.map (arrowCells X a b hk) hw)⟩
  obtain ⟨a, b, f, hf⟩ := exists_mapPoint_arrowCells_eq hX hk (edgeOf (X.cells (k + 1)) z 1 2)
  have hr' := isCompleteSegalSpace_cells_row
    (CobordismLurie.RecursiveAdjoints.isCompleteNFoldSegal_homSpace hX a b) hkN
  obtain ⟨r, h⟩ := (exists_isAdjointPair_right_homSpace_iff hX hk hkN a b f).2
    ⟨edgeOf (X.cells (k + 1)) z 2 3,
      (isAdjointPair_iff_exists_π₀ hr).2 ⟨z, hz, congrArg SSet.π₀.mk hf.symm, rfl⟩⟩
  obtain ⟨w, hw, e, -⟩ := (isAdjointPair_iff_exists_π₀ hr').1 h
  refine ⟨a, b, w, hw, π₀_eq_of_isAdjunctionCell_left hr hc
    (UnitCounitCell.map (arrowCells X a b hk) hw) hz ?_⟩
  refine (congrArg SSet.π₀.mk (edgeOf_map (arrowCells X a b hk) w 1 2)).trans ?_
  exact (π₀_mapPoint_eq (arrowCells X a b hk) e).trans (congrArg SSet.π₀.mk hf)

/-- A right adjoint of the `(k + 1)`-morphism beneath a `k`-morphism `f` of a space of arrows is
joined by a path to the one beneath a right adjoint of `f`. -/
theorem exists_isAdjointPair_right_homSpace {a b : X.Obj}
    (f : levelPoint ((X.homSpace a b).cells k) 1) {r : levelPoint (X.cells (k + 1)) 1}
    (h : IsAdjointPair (X.cells (k + 1)) (mapPoint (arrowCells X a b hk) f) r) :
    ∃ r', IsAdjointPair ((X.homSpace a b).cells k) f r' ∧
      SSet.π₀.mk (mapPoint (arrowCells X a b hk) r') = SSet.π₀.mk r := by
  have hr := isCompleteSegalSpace_cells_row hX (Nat.succ_lt_succ hkN)
  have hc := hX.1.1.isSegalSpace_cells_column k.succ_pos (Nat.succ_lt_succ hkN)
  obtain ⟨r', h'⟩ := (exists_isAdjointPair_right_homSpace_iff hX hk hkN a b f).2 ⟨r, h⟩
  obtain ⟨w, hw, hl, hr'⟩ := (isAdjointPair_iff_exists_π₀ hr).1
    (CobordismLow.DualLink.isAdjointPair_map (arrowCells X a b hk) h')
  obtain ⟨z, hz, el, er⟩ := (isAdjointPair_iff_exists_π₀ hr).1 h
  exact ⟨r', h', hr'.symm.trans ((IsMarked.π₀_levelMap_eq _
    (π₀_eq_of_isAdjunctionCell_left hr hc hw hz (hl.trans el.symm))).trans er)⟩

/-- A left adjoint of the `(k + 1)`-morphism beneath a `k`-morphism `f` of a space of arrows is
joined by a path to the one beneath a left adjoint of `f`. -/
theorem exists_isAdjointPair_left_homSpace {a b : X.Obj}
    (f : levelPoint ((X.homSpace a b).cells k) 1) {l : levelPoint (X.cells (k + 1)) 1}
    (h : IsAdjointPair (X.cells (k + 1)) l (mapPoint (arrowCells X a b hk) f)) :
    ∃ l', IsAdjointPair ((X.homSpace a b).cells k) l' f ∧
      SSet.π₀.mk (mapPoint (arrowCells X a b hk) l') = SSet.π₀.mk l := by
  have hr := isCompleteSegalSpace_cells_row hX (Nat.succ_lt_succ hkN)
  have hc := hX.1.1.isSegalSpace_cells_column k.succ_pos (Nat.succ_lt_succ hkN)
  obtain ⟨l', h'⟩ := (exists_isAdjointPair_left_homSpace_iff hX hk hkN a b f).2 ⟨l, h⟩
  obtain ⟨w, hw, hl', hr'⟩ := (isAdjointPair_iff_exists_π₀ hr).1
    (CobordismLow.DualLink.isAdjointPair_map (arrowCells X a b hk) h')
  obtain ⟨z, hz, el, er⟩ := (isAdjointPair_iff_exists_π₀ hr).1 h
  exact ⟨l', h', hl'.symm.trans ((IsMarked.π₀_levelMap_eq _
    (π₀_eq_of_isAdjunctionCell_right hr hc hw hz (hr'.trans er.symm))).trans el)⟩

/-- Two `(k + 1)`-morphisms of `X` form an adjoint pair exactly when they are joined by paths to
those beneath an adjoint pair of some space of arrows. -/
theorem isAdjointPair_iff_exists_homSpace {l r : levelPoint (X.cells (k + 1)) 1} :
    IsAdjointPair (X.cells (k + 1)) l r ↔
      ∃ (a b : X.Obj) (l' r' : levelPoint ((X.homSpace a b).cells k) 1),
        IsAdjointPair ((X.homSpace a b).cells k) l' r' ∧
          SSet.π₀.mk (mapPoint (arrowCells X a b hk) l') = SSet.π₀.mk l ∧
          SSet.π₀.mk (mapPoint (arrowCells X a b hk) r') = SSet.π₀.mk r := by
  refine ⟨fun h => ?_, fun ⟨a, b, l', r', h, hl, hr'⟩ => ?_⟩
  · obtain ⟨a, b, f, rfl⟩ := exists_mapPoint_arrowCells_eq hX hk l
    obtain ⟨r', h', hr'⟩ := exists_isAdjointPair_right_homSpace hX hk hkN f h
    exact ⟨a, b, f, r', h', rfl, hr'⟩
  · have hr := isCompleteSegalSpace_cells_row hX (Nat.succ_lt_succ hkN)
    obtain ⟨w, hw, e₁, e₂⟩ := (isAdjointPair_iff_exists_π₀ hr).1
      (CobordismLow.DualLink.isAdjointPair_map (arrowCells X a b hk) h)
    exact (isAdjointPair_iff_exists_π₀ hr).2 ⟨w, hw, e₁.trans hl, e₂.trans hr'⟩

end HomSpace

end HigherCat.AdmitsAdjoints
