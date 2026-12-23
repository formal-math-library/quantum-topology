/-
Grids subordinate to the intervals of a bordism as boxes in its cutting intervals.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Cubes
import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismPieces

/-!
# Grids as boxes in cutting intervals

When the ends `a` and `b` are those of a grid of intervals over the point, a grid subordinate to
`a` and `b` is a family of boxes in these intervals, and a morphism of grids nests the boxes.

## Main definitions

* `FactorizationHomology.Grid.toCutBoxes`: the functor from grids to families of boxes.

## Main results

* `FactorizationHomology.Grid.box_toCutBoxes`: it preserves the boxes, up to their numbering.
-/

universe w

open CategoryTheory Opposite InfinityCat
open Canon (MultiSimplex)
open Canon.Bordism (IntervalGrid CutBoxes point₀)
open HigherCat.Bridge (overDown)

noncomputable section

namespace FactorizationHomology.Grid

variable {n : ℕ} {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}
  (I : IntervalGrid (fun i ↦ (K i).len) 0)
  (ha : ∀ d j, a d j = (I d).lo j point₀) (hb : ∀ d j, b d j = (I d).hi j point₀)

/-- The grids subordinate to the ends of a grid of intervals as families of boxes in it. -/
def toCutBoxes : Grid.{w} K a b ⥤ CutBoxes (K : MultiSimplex n) I where
  obj g :=
    { index := g.shape
      over := fun d ↦ g.over.hom d
      left := g.lo
      right := g.hi
      left_lt_right := g.lo_lt_hi
      left_mem := fun d l ↦
        ⟨(ha d _).symm.trans_le (g.2.1 d l).1.le, (g.2.1 d l).2.1.trans_eq (hb d _)⟩
      right_mem := fun d l ↦ ⟨(ha d _).symm.trans_lt (g.2.1 d l).2.2.1,
        (g.2.1 d l).2.2.2.1.le.trans_eq (hb d _)⟩
      ordered := fun d _ _ h ↦ (g.hi_lt_lo d h).le }
  map f := ⟨fun d ↦ f.1.left d, funext fun d ↦ congrFun (Over.w f.1) d,
    fun d e γ h ↦ f.2 d e γ ((Iterated.cutIndex_eq_succ_iff_covers _ _ _).2 h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The box of a cell is the box of the tuple of its edges. -/
theorem box_toCutBoxes (g : Grid.{w} K a b) (i : Fin (∏ d, (g.shape d).len)) :
    ((toCutBoxes I ha hb).obj g).box i = g.box (tupleRenumber n g.shape i) := by
  have hc : (DeltaN.cellEquiv g.shape).symm (tupleRenumber n g.shape i) =
      finPiFinEquiv.symm i := Equiv.symm_apply_apply _ _
  ext y
  refine forall_congr' fun d ↦ ?_
  rw [cellLo, cellHi, hc]
  rfl

/-- The cell covering the cell of a tuple is the cell of the covering tuple. -/
theorem cells_map_tupleRenumber {g g' : Grid.{w} K a b} (f : g ⟶ g')
    (i : Fin (∏ d, (g.shape d).len)) :
    Grid.cells.map f (tupleRenumber n g.shape i) =
      ((Canon.SegalGamma.ofSimplicesHom ((toCutBoxes I ha hb).map f).1).toFun i).map
        (tupleRenumber n g'.shape) := by
  have h := congrFun ((ofSimplicesIso.{w} n).hom.naturality
    ((toCutBoxes I ha hb).map f).1.op) i
  exact (Eq.trans rfl h.symm).trans Option.map_eq_bind.symm

end FactorizationHomology.Grid
