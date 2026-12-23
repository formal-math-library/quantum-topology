/-
The cells of a homotopy fibre.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.TerminalRows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.HomotopyFibre

/-!
# The cells of a homotopy fibre

## Main definitions

* `HigherCat.Bridge.cellsFibre`: the cells of a homotopy fibre are the homotopy fibre of the cells.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {N : ℕ}

/-- The cells of a homotopy fibre product are the homotopy fibre product of the cells. -/
noncomputable def cellsHoPullback {Z B A : NUpleSimplicialSpace.{u} N} (i : Z ⟶ A) (g : B ⟶ A)
    (j : ℕ) :
    NUpleSimplicialSpace.cells j (hoPullbackFunctor i g) ≅
      hoPullbackRows (cellsMap j i) (cellsMap j g) :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _)
      fun {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    fun {_ _} _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans
      (Category.id_comp _).symm)

/-- The degenerate image of an object among the cells. -/
abbrev objectCell (A : NUpleSimplicialSpace.{u} N) (x : A.Obj) : levelPoint (A.cells 1) 0 :=
  (A.map (toZero ((cellIndexFunctor 1 N).obj (⦋0⦌, ⦋0⦌))).op).app (op ⦋0⦌) x

/-- The cells of the degenerate images of an object are those of its degenerate image. -/
theorem pointRows_objectCell (A : NUpleSimplicialSpace.{u} N) (x : A.Obj) :
    pointRows (objectCell A x) ≫ 𝟙 _ = cellsMap 1 (pointMap A x) := by
  rw [Category.comp_id]
  refine terminalRows_hom_ext ((mapPoint_pointRows _).trans ?_)
  exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv
    (Category.id_comp _).symm).trans (SSet.yonedaEquiv_comp _ _))

variable {n : ℕ} {Z A : NUpleSimplicialSpace.{u} (n + 2)} (i : Z ⟶ A) (x : A.Obj)

/-- Homotopy fibre products over equal maps are isomorphic, row by row. -/
noncomputable def hoPullbackRowsCongr {X Y B : SimplicialObject (SimplicialObject SSet.{u})}
    (s : Y ⟶ X) {g g' : B ⟶ X} (e : g = g') : hoPullbackRows s g ≅ hoPullbackRows s g' where
  hom := hoPullbackRows.map (𝟙 _) (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (e.trans (Category.id_comp _).symm))
  inv := hoPullbackRows.map (𝟙 _) (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (e.symm.trans (Category.id_comp _).symm))
  hom_inv_id := (hoPullbackRows.map_map _ _ _ _).trans ((hoPullbackRows.map_congr _ _ _ _
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)).trans hoPullbackRows.map_id)
  inv_hom_id := (hoPullbackRows.map_map _ _ _ _).trans ((hoPullbackRows.map_congr _ _ _ _
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)).trans hoPullbackRows.map_id)

/-- The cells of a homotopy fibre of `i` are the homotopy fibre of the cells. -/
noncomputable def cellsFibre :
    NUpleSimplicialSpace.cells 1 (fibre i x) ≅ pairFibre (cellsMap 1 i) (objectCell A x) :=
  cellsHoPullback i (pointMap A x) 1 ≪≫
    hoPullbackRowsCongr (cellsMap 1 i) (pointRows_objectCell A x).symm

end HigherCat.Bridge
