import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpan
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellBaseChange
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellFibration

/-!
# Cell attachments are pushouts of dg algebras

Let `B → B'` be a map of semifree commutative dg algebras over a `ℚ`-algebra and `B[e]` an
extension of `B` by cells attached along cycles.  The square on `B`, `B[e]`, `B'` and `B'[e]` is a
pushout square in the infinity-category of dg algebras: maps out of it form a strict pullback
square of mapping spaces, and restriction along cells is a Kan fibration.

* `DerivedGeometry.semifreeCells`, `DerivedGeometry.cellsSquare`: the square.
* `DerivedGeometry.isPushoutSquare_cellsSquare`: it is a pushout square.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory CoherentNerve SSet InfinityCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B B' : (semifreeAlgebras k).Obj} {ι : Type u}
  (d : ι → ℕ) (z : ι → B.1.obj.carrier) (hz : ∀ i, z i ∈ B.1.obj.deg ((d i : ℤ) - 1))
  (hdz : ∀ i, B.1.obj.d (z i) = 0) (φ : B.1 ⟶ B'.1)

/-- Cells attached to a semifree algebra, as a semifree algebra. -/
noncomputable abbrev semifreeCells : (semifreeAlgebras k).Obj :=
  ⟨(CellExtension.ofCycles B.1 d z hz hdz).total, CellExtension.isSemifree_total _ B.2⟩

/-- The pushed forward cells, as a semifree algebra. -/
noncomputable abbrev semifreePushedCells : (semifreeAlgebras k).Obj :=
  ⟨(CellExtension.pushedCells d z hz hdz φ).total, CellExtension.isSemifree_total _ B'.2⟩

/-- The square of the two cell extensions commutes in semifree algebras. -/
theorem homOfMap_cells_comm :
    homOfMap (X := B) (Y := semifreeCells d z hz hdz)
          (CellExtension.ofCycles B.1 d z hz hdz).incl ≫
        homOfMap (Y := semifreePushedCells d z hz hdz φ)
          (CellExtension.pushCells d z hz hdz φ) =
      homOfMap φ ≫ homOfMap (Y := semifreePushedCells d z hz hdz φ)
        (CellExtension.pushedCells d z hz hdz φ).incl := by
  rw [← homOfMap_comp, ← homOfMap_comp, CellExtension.incl_pushCells]

/-- The square of a cell attachment. -/
noncomputable def cellsSquare : Fin 2 × Fin 2 ⥤ (semifreeAlgebras k).Obj :=
  squareOf (homOfMap_cells_comm d z hz hdz φ)

/-- **A cell attachment is a pushout square of dg algebras.** -/
theorem isPushoutSquare_cellsSquare :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (strictSquare (cellsSquare d z hz hdz φ)))
      ((unitSquareTriangle 1 0).map (strictSquare (cellsSquare d z hz hdz φ))) := by
  have : ∀ R S : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom R S) := fun R S =>
    kanComplex_mapsUnderForms S.1 R.2
  refine isPushoutSquare_strictSquare (cellsSquare d z hz hdz φ) (fun T => ?_) (fun T => ?_)
  · rw [cellsSquare, squareOf_first, squareOf_second, squareOf_third, squareOf_fourth]
    erw [eHomWhiskerRight_homOfMap, eHomWhiskerRight_homOfMap, eHomWhiskerRight_homOfMap,
      eHomWhiskerRight_homOfMap]
    exact isPullback_mapsPrecomp_pushCells d z hz hdz φ T.1
  · rw [cellsSquare, squareOf_first]
    erw [eHomWhiskerRight_homOfMap]
    exact fibration_mapsPrecomp_ofCycles d z hz hdz T.1

end DerivedGeometry
