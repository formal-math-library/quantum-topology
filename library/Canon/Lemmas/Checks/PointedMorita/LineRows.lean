/-
Rows of intervals of the line with marked points.
-/
import Canon.FactorizationHomology.OpenFamilies
import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.DeltaCut
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rows of intervals of the line with marked points

The line carries the marked points `0, …, N - 1`, which cut it into `N + 1` pieces.  A row of
intervals is a finite sequence of bounded open intervals side by side, in increasing order.  The gap
below the first interval, the gaps between them and the gap above the last one are sent to the pieces
in which they lie, so that a row with `a` intervals lies over a monotone map from `[a]` to `[N]`, and
the interval of a step contains the marked points that the step crosses.

## Main definitions

* `FactorizationHomology.LineRow N`: the category of rows of intervals.
* `FactorizationHomology.LineRow.toOver`: the monotone map to `[N]` of a row.
* `FactorizationHomology.LineRow.toFam`: the family of the intervals of a row.
-/

open CategoryTheory Opposite Simplicial TopologicalSpace InfinityCat

namespace FactorizationHomology

/-- The open subset `U` of the line is a *part for a step from `i` to `j`*, for `i ≤ j` in
`{0, …, N}`: it is a bounded open interval that contains the marked points `k` with `i ≤ k < j`; the
smaller marked points lie below it and the larger ones above it. -/
def LineRow.IsPart {N : ℕ} (i j : Fin (N + 1)) (U : Opens ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ (U : Set ℝ) = Set.Ioo a b ∧ ∀ k : Fin N,
    (k.castSucc < i → (k : ℝ) ≤ a) ∧
      (i ≤ k.castSucc → k.castSucc < j → a < (k : ℝ) ∧ (k : ℝ) < b) ∧ (j ≤ k.castSucc → b ≤ (k : ℝ))

/-- A *row of intervals* of the line with the marked points `0, …, N - 1`: a monotone map from `[a]`
to `[N]`, with a part for each of the `a` steps of `[a]`, so that the parts are in increasing order
along the line. -/
structure LineRow (N : ℕ) : Type where
  /-- The monotone map to `[N]`. -/
  cells : Over (DeltaN.of.{0} fun _ : Fin 1 => ⦋N⦌)
  /-- The interval of a step. -/
  part : DeltaN.Cell cells.left.shape → Opens ℝ
  isPart : ∀ c, LineRow.IsPart ((cells.hom 0).toOrderHom (c 0).castSucc)
    ((cells.hom 0).toOrderHom (c 0).succ) (part c)
  lt : ∀ c c', c 0 < c' 0 → ∀ x ∈ part c, ∀ y ∈ part c', x < y

namespace LineRow

variable {N : ℕ}

theorem disjoint_part (r : LineRow N) {c c' : DeltaN.Cell r.cells.left.shape} (h : c ≠ c') :
    Disjoint (r.part c : Set ℝ) (r.part c') := by
  have h0 : c 0 ≠ c' 0 := fun h0 => h (funext fun k => by rw [Subsingleton.elim k 0, h0])
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  rcases lt_or_gt_of_ne h0 with hlt | hlt
  · exact lt_irrefl x (r.lt c c' hlt x hx x hx')
  · exact lt_irrefl x (r.lt c' c hlt x hx' x hx)

/-- A morphism from a row `r` over `[a]` to a row `s` over `[b]`: a monotone map from `[b]` to `[a]`
over `[N]` such that each interval of `r` lies in the interval of `s` for the step that covers it, if
there is one. -/
def Hom (r s : LineRow N) : Type :=
  {f : s.cells ⟶ r.cells // ∀ c d, DeltaN.cutCell f.left c = some d → r.part c ≤ s.part d}

/-- The category of rows of intervals of the line with `N` marked points. -/
instance category : Category.{0} (LineRow N) where
  Hom := Hom
  id r := ⟨𝟙 _, fun c d h => by
    obtain rfl : c = d := Option.some.inj ((DeltaN.cutCell_id _ c).symm.trans h)
    exact le_rfl⟩
  comp {r s w} f g := ⟨g.1 ≫ f.1, fun c d h => by
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1
      ((DeltaN.cutCell_comp g.1.left f.1.left c).symm.trans h)
    exact (f.2 c e he).trans (g.2 e d hd)⟩
  id_comp _ := Subtype.ext (Category.comp_id _)
  comp_id _ := Subtype.ext (Category.id_comp _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _).symm

/-- The functor from rows to monotone maps to `[N]` that forgets the intervals. -/
def toOver : LineRow N ⥤ (Over (DeltaN.of.{0} fun _ : Fin 1 => ⦋N⦌))ᵒᵖ where
  obj r := op r.cells
  map f := f.1.op

/-- The functor from rows to families of open subsets of the line that sends a row to the family of
its intervals, and a morphism to the inclusions of the intervals in those that cover them. -/
def toFam : LineRow N ⥤ OpenFam ℝ where
  obj r := ⟨DeltaN.numCells r.cells.left.shape,
    fun i => r.part ((DeltaN.cellEquiv r.cells.left.shape).symm i)⟩
  map {r s} f := ⟨(DeltaN.cut 1).map f.1.left.op, fun i j h => by
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
      have := f.2 _ d hd
      rwa [← (DeltaN.cellEquiv s.cells.left.shape).symm_apply_apply d] at this,
    fun i i' _ _ _ hne =>
      r.disjoint_part fun h => hne ((DeltaN.cellEquiv r.cells.left.shape).symm.injective h)⟩
  map_id r := Subtype.ext ((DeltaN.cut 1).map_id (op r.cells.left))
  map_comp f g := Subtype.ext ((DeltaN.cut 1).map_comp f.1.left.op g.1.left.op)

end LineRow

end FactorizationHomology
