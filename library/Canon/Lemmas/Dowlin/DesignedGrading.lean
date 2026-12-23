/-
The grading of the family of the designed grid of a braid word.
-/
import Canon.Lemmas.Dowlin.DesignedCrossingless
import Canon.Lemmas.Dowlin.GradingUnique
import Canon.Lemmas.Dowlin.VertexDegree

/-!
# The degrees of the choices of the designed grid

At the choice `c` at the blocks the marks are those of the diagram whose blocks show
`sgn w t ^^ c t`; their degrees are `Grid.BraidGrid.choiceDegree`, and half of `Grid.markGrading`
of these degrees is `Grid.BraidGrid.familyGrading`.  For a knot the grading at the choice of the
crossings is `M - A` up to a constant.

## Main results

* `Grid.BraidGrid.choiceDegree_block`: the degrees at the cells of a block.
* `Grid.BraidGrid.exists_familyGrading_sgn_eq`: `M - A` up to a constant.
-/

open Finset Function

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The degrees of the marks at a choice at the blocks. -/
def choiceDegree (c : Fin w.length → Bool) : Fin (size w) × Fin (size w) → ℕ :=
  (diagram w fun t => sgn w t ^^ c t).markDegree

/-- The grading of the family at a choice at the blocks. -/
def familyGrading (c : Fin w.length → Bool) (x : Equiv.Perm (Fin (size w))) : ℤ :=
  markGrading (choiceDegree w c) x / 2

/-- The parity of `markGrading` does not depend on the state. -/
theorem markGrading_mod_two (c : Fin w.length → Bool) (x y : Equiv.Perm (Fin (size w))) :
    markGrading (choiceDegree w c) x % 2 = markGrading (choiceDegree w c) y % 2 :=
  eq_of_forall_emptyRect (fun z => markGrading (choiceDegree w c) z % 2) (fun r => by
    have h := markGrading_tgt (choiceDegree w c) (Diagram.sum_markDegree_row _)
      (Diagram.sum_markDegree_col _) r
    show _ % 2 = _ % 2
    omega) x y

/-- The degree of a cell of a block. -/
theorem choiceDegree_block (c : Fin w.length → Bool) (t : Fin w.length) (e u : Bool) :
    choiceDegree w c (colIdx w (.exit t e), rowIdx w (.block t u)) =
      if u = (c t ^^ e) then 1 else 0 := by
  simp only [choiceDegree, Diagram.markDegree, diagram_O, diagram_X, rowO, rowX,
    EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, if_false, zero_add, Row.block.injEq, true_and]
  cases sgn w t <;> cases c t <;> cases e <;> cases u <;> rfl

variable {w}

/-- **For a knot the grading at the crossings is `M - A`** up to a constant. -/
theorem exists_familyGrading_sgn_eq
    (hG : ∀ i j, (diagram w (crossings w)).comp i = (diagram w (crossings w)).comp j) :
    ∃ C : ℤ, ∀ x, familyGrading w (sgn w) x =
      (diagram w (crossings w)).maslov x - (diagram w (crossings w)).totalAlexander x + C := by
  obtain ⟨C, hC⟩ := Diagram.exists_markGrading_markDegree_eq hG
  refine ⟨C / 2, fun x => ?_⟩
  have hd : choiceDegree w (sgn w) = (diagram w (crossings w)).markDegree := by
    simp only [choiceDegree, bne_self_eq_false]
  rw [familyGrading, hd, hC]
  omega

end BraidGrid

end Grid
