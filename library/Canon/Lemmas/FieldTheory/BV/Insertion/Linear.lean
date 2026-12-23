/-
Linear vector fields on the space of fields.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Affine

/-!
# Linear vector fields

An operator on fields is a linear vector field on the space of fields.  The composite of two such
vector fields is that of the operators.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace BVTheory

variable {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {A : FieldOp E}

theorem linearInsertion_neg (A : FieldOp E) (s : Kernel E k) :
    linearInsertion (-A) k s = -linearInsertion A k s := by
  rcases k with _ | _ | k
  exacts [neg_zero.symm, rfl, neg_zero.symm]

/-- **A linear vector field after another one.** -/
theorem compositeFamily_linearInsertion_linearInsertion (hA : A 0 = 0) (B : FieldOp E)
    (s : Kernel E k) :
    compositeFamily (linearInsertion A) (linearInsertion B) k s = linearInsertion (A ∘ B) k s := by
  have h : linearInsertion A = affineField 0 A := by
    refine ((congrArg (· + linearInsertion A) (funext fun k => ?_)).trans (zero_add _)).symm
    rcases k with _ | k
    · exact funext fun v => funext fun z => funext fun c => mul_zero _
    · rfl
  rw [h, compositeFamily_affineField]
  rcases k with _ | _ | k
  exacts [hA, rfl, hA]

end BVTheory
