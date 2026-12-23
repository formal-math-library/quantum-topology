/-
The model surface with the marks of the pairing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.ClosingCurves
import Canon.Homfly.GraphBasis.Proofs.Pairing.SheetMarks

/-!
# The surface of the pairing

The marks of the pairing lie on the upper sheet over the middle of the first axis, with the
vector `(0, -1)`, in the order of the row.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.markSite`: the point under a mark.
* `SkeinStructure.GraphBasis.Pairing.pairingSurface`: the surface with the marks of a row.
-/

open Set Function DGGPR

noncomputable section

universe u

namespace SkeinStructure.GraphBasis.Pairing

variable (G n : ℕ)

/-- The middle of the first axis is flat. -/
theorem mk_zero_mem_flat {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    (x, 0) ∈ Model.flat G := by
  rw [mem_flat_iff]
  have hG := Nat.cast_nonneg (α := ℝ) G
  refine ⟨by nlinarith [hx.1, hx.2], fun j _ => ?_⟩
  have := three_le_centre j
  nlinarith [hx.1, hx.2]

/-- The point under a mark. -/
def markSite (i : Fin n) : {q : ℝ × ℝ // q ∈ Model.flat G} :=
  ⟨(markPlace n i, 0), mk_zero_mem_flat G (markPlace_mem n i)⟩

/-- The places of the marks are different. -/
theorem injective_markSite : Function.Injective (markSite G n) := fun _ _ h =>
  (strictMono_markPlace n).injective (congrArg (fun q => q.1.1) h)

/-- The vector of the marks. -/
def markVector : {v : ℝ × ℝ // v ≠ 0} := ⟨(0, -1), by simp⟩

variable {C : Type u}

/-- **The surface of the pairing.** -/
abbrev pairingSurface (l : Model.Lagrangian G) (row : List (C × Bool)) : DecoratedSurface C :=
  Model.markedSurface G l (markSite G row.length) (injective_markSite G row.length) markVector
    row.get

end SkeinStructure.GraphBasis.Pairing

end
