/-
The parameters of a product of factors as items of a sorting.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign

/-!
# The parameters of a product of factors

The parameters of a product, each with its degree and keyed by the position of its variable, and
their total degree.

* `BVBFV.parameterItems`: the items; `BVBFV.degreeTotal_parameterItems`: their total degree.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {W : GradedSpace} {l : List W.Point}

/-- The parameter of a factor with its key, the position of its variable. -/
def parameterItem (f : Factor n k m l.length) : List (ℤ × ℕ) :=
  (f.2.map fun a => (parameterDegree l (some a), a.1)).toList

/-- The parameters of a product. -/
def parameterItems (fs : List (Factor n k m l.length)) : List (ℤ × ℕ) :=
  fs.filterMap fun f => f.2.map fun a => (parameterDegree l (some a), a.1)

/-- The parameters of a product with a first factor. -/
theorem parameterItems_cons (f : Factor n k m l.length) (fs : List (Factor n k m l.length)) :
    parameterItems (f :: fs) = parameterItem f ++ parameterItems fs := by
  unfold parameterItems parameterItem
  rw [List.filterMap_cons]
  cases h : f.2 <;> simp

/-- The sum of the parameters. -/
theorem degreeTotal_parameterItems (fs : List (Factor n k m l.length)) :
    degreeTotal (parameterItems fs) = (fs.map fun g => parameterDegree l g.2).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [parameterItems_cons]
    simp only [degreeTotal, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases h : f.2 <;> simp [parameterItem, h, parameterDegree]

end BVBFV
