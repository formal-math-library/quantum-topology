import Canon.CobordismGeneral.DualPart.Proofs.Completion
import Canon.Lemmas.HigherFusion.GappedBoundary.DualizableDuals
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.DeloopingCells

/-!
# Duals as adjoints for all cells of the bar construction

A symmetric monoidal complete threefold Segal space has duals exactly when the cells of degree
one, two and three of its bar construction have adjoints up to paths.

## Main results

* `HigherFusion.DualizablePart.hasAdjointCells_cellPoint_bar`
* `HigherFusion.DualizablePart.isFullyDualizableCategory_of_bar`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open Canon (MultiSimplex)
open BraidedDualizability (levelOneIndexIso levelOneCellsMap)

namespace HigherFusion.DualizablePart

/-- All points of the cells of a degree have adjoints when all cells of that degree have. -/
theorem admitsAdjointCells_of_cellPoint {k N : ℕ} {X : NUpleSimplicialSpace.{0} N}
    (h : ∀ c, HasAdjointCells (X.cells k) (cellPoint (k := k) (n := N) c)) :
    AdmitsAdjointCells (X.cells k) := fun p => by
  let r : MultiSimplex.cell k N ⟶ (cellIndexFunctor k N).obj (⦋1⦌, ⦋0⦌) :=
    fun i => eqToHom (cell_eq_cellIndex k N i).symm
  have e : cellPoint (X := X) ((X.map r.op).app (op ⦋0⦌) p) = p := by
    refine (map_map_app X r _ p).trans ?_
    rw [show cellMor k N ≫ r = 𝟙 _ from funext fun i => by simp [cellMor, r], op_id, X.map_id]
    rfl
  exact e ▸ h _

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The value at `⟨1⟩` is the level `1` of the first direction of the bar construction. -/
def levelOneBarIso (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    D.obj (1 : ℕ) ≅ (deloopingSpace D).curry _⦋1⦌ :=
  joinFirstCurryObjIso (V := SegalGamma.ofSimplex ⋙ D) ⦋1⦌

/-- The cells of degree `j + 1` of the bar construction have adjoints exactly when those of degree
`j` of the value at `⟨1⟩` have. -/
theorem admitsAdjointCells_bar_succ_iff {j : ℕ} (hj : 0 < j) :
    AdmitsAdjointCells ((deloopingSpace D).cells (j + 1)) ↔
      AdmitsAdjointCells ((D.obj (1 : ℕ)).cells j) := by
  let X := deloopingSpace D
  constructor
  · intro h c
    have hc : HasAdjointCells ((X.curry _⦋1⦌).cells j)
        (mapPoint (Bridge.cellsMap j (levelOneBarIso D).hom) c) :=
      hasAdjointCells_levelOne hj (h _)
    refine (hc.map (Bridge.cellsMap j (levelOneBarIso D).inv)).congr (congrArg SSet.π₀.mk ?_)
    exact congrArg (fun t => t.app (op ⦋0⦌) c)
      (congrArg (fun t => t.app (op ((cellIndexFunctor j 3).obj (⦋1⦌, ⦋0⦌))))
        (levelOneBarIso D).hom_inv_id)
  · intro h c
    let m := (levelOneIndexIso j 3 hj).app (⦋1⦌, ⦋0⦌)
    let c' : levelPoint ((X.curry _⦋1⦌).cells j) 1 := mapPoint (cellsToLevelOne hj X) c
    have hc := (h (mapPoint (Bridge.cellsMap j (levelOneBarIso D).inv) c')).map
      (Bridge.cellsMap j (levelOneBarIso D).hom)
    have back : HasAdjointCells ((X.curry _⦋1⦌).cells j) c' := by
      refine hc.congr (congrArg SSet.π₀.mk ?_)
      exact congrArg (fun t => t.app (op ⦋0⦌) c')
        (congrArg (fun t => t.app (op ((cellIndexFunctor j 3).obj (⦋1⦌, ⦋0⦌))))
          (levelOneBarIso D).inv_hom_id)
    refine (back.map (levelOneCellsMap hj X)).congr (congrArg SSet.π₀.mk ?_)
    refine (map_map_app X m.hom m.inv c).trans ?_
    rw [m.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
    rfl

/-- In a fully dualizable category the cells of degree one to three of the bar construction have
adjoints up to paths. -/
theorem hasAdjointCells_cellPoint_bar (hD : IsFullyDualizableCategory D) {k : ℕ} (hk : 1 ≤ k)
    (hk' : k ≤ 3) (c : ((deloopingSpace D).obj (op (MultiSimplex.cell k 4))) _⦋0⦌) :
    HasAdjointCells ((deloopingSpace D).cells k) (cellPoint c) := by
  have hd := ((isFullyDualizableCategory_iff_complete_and_hasDuals D (by decide)).1 hD).2
  have up : ∀ j, 0 < j → j < 3 → AdmitsAdjointCells ((D.obj (1 : ℕ)).cells j) := fun j hj hj' =>
    CobordismGeneral.DualPart.admitsAdjointCells_of_surjective
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj' ((hD.1.2 (1 : ℕ)).2.2 _) _)
      (𝟙 _) (fun x => ⟨x, SSet.mapπ₀_id_apply x⟩) (hd.2 j hj hj')
  obtain rfl | hk₂ := hk.eq_or_lt
  · exact CobordismGeneral.DualPart.admitsAdjointCells_of_surjective
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega : 1 < 4)
        (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := (0 : Fin 3))
          fun m => (hD.1.2 m).2.2 0) _)
      (𝟙 _) (fun x => ⟨x, SSet.mapπ₀_id_apply x⟩) hd.1 _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (admitsAdjointCells_bar_succ_iff (by omega)).2 (up j (by omega) (by omega)) _

/-- A symmetric monoidal complete threefold Segal space whose bar construction has adjoints up to
paths for cells of degree one to three is a fully dualizable category. -/
theorem isFullyDualizableCategory_of_bar (hD : IsSymmetricMonoidalComplete D)
    (h : ∀ k, 1 ≤ k → k ≤ 3 → AdmitsAdjointCells ((deloopingSpace D).cells k)) :
    IsFullyDualizableCategory D := by
  have hd : HasDualCells D := ⟨h 1 le_rfl (by omega), fun j hj hj' =>
    (admitsAdjointCells_bar_succ_iff hj).1 (h (j + 1) (by omega) (by omega))⟩
  exact (isFullyDualizableCategory_iff_complete_and_hasDuals D (by decide)).2
    ⟨hD, hd.hasDuals fun m K => (hD.2 m).2.1 K.unop⟩

end HigherFusion.DualizablePart
