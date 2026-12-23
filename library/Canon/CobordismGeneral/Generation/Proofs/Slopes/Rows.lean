import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic

/-!
# The rows of a step

In a bordism of dimension `n + 1` the step of index `k` times `k` negative directions by lower
times: the label `i < k` by the direction `n + i - k`, so that the last label is timed by the last
lower time.  At `k = n + 1` the first label has no time.

## Main definitions

* `CobordismGeneral.Generation.rowDir i`: the direction of the time of the label `i`.
-/

namespace CobordismGeneral.Generation

variable {n k : ℕ}

/-- The direction of the time of the label `i` at a step of index `k`. It is meant where
`k ≤ n + i`, which excludes only the first label at `k = n + 1`. -/
def rowDir (i : Fin k) : Fin (n + 1) :=
  ⟨n + i - k, by have := i.isLt; omega⟩

/-- The index of the direction of a row. -/
theorem val_rowDir (i : Fin k) : ((rowDir i : Fin (n + 1)) : ℕ) = n + i - k :=
  rfl

/-- A row comes before the last time. -/
theorem rowDir_lt_last {i : Fin k} (h : k ≤ n + i) : (rowDir i : Fin (n + 1)) < Fin.last n := by
  have := i.isLt
  simp only [Fin.lt_def, val_rowDir, Fin.val_last]
  omega

/-- A row is not the last time. -/
theorem rowDir_ne_last {i : Fin k} (h : k ≤ n + i) : (rowDir i : Fin (n + 1)) ≠ Fin.last n :=
  (rowDir_lt_last h).ne

/-- Above dimension one no row is the last time. -/
theorem rowDir_ne_last_of_pos (hn : 0 < n) (i : Fin k) :
    (rowDir i : Fin (n + 1)) ≠ Fin.last n := fun e ↦ by
  have := congrArg Fin.val e
  have := i.isLt
  simp only [val_rowDir, Fin.val_last] at *
  omega

/-- Different labels have different rows. -/
theorem rowDir_inj {i i' : Fin k} (h : k ≤ n + i) (h' : k ≤ n + i') :
    (rowDir i : Fin (n + 1)) = rowDir i' ↔ i = i' := by
  refine ⟨fun e ↦ Fin.ext ?_, congrArg _⟩
  have := congrArg Fin.val e
  simp only [val_rowDir] at this
  omega

/-- The last label is timed by the last lower time. -/
theorem val_rowDir_last (j : ℕ) : ((rowDir (Fin.last j) : Fin (n + 1)) : ℕ) = n - 1 := by
  simp only [val_rowDir, Fin.val_last]
  omega

end CobordismGeneral.Generation
