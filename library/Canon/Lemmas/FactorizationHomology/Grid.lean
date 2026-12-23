import Canon.FactorizationHomology.Grid

/-!
# Grids with one cell

The grid over the object `([0], …, [0])` with one cell, whose box is a cube `(lo, hi)^n`: the
simplest grid on which a map on grids can be evaluated.

## Main definitions

* `FactorizationHomology.Grid.single a b lo hi h`: the grid with the one box `(lo, hi)^n`.
-/

universe w

open CategoryTheory Opposite InfinityCat Simplicial

noncomputable section

namespace FactorizationHomology

namespace Grid

variable {n : ℕ}

/-- The grid with one cell over the object `([0], …, [0])`: its shape is `([1], …, [1])` and
its box is the cube `(lo, hi)^n`, for `lo < hi` between the end points of the intervals. -/
def single (a b : Fin n → Fin ((⦋0⦌ : SimplexCategory).len + 1) → ℝ) (lo hi : ℝ)
    (h : ∀ d, a d 0 < lo ∧ lo < hi ∧ hi < b d 0) :
    Grid.{w} (fun _ : Fin n => ⦋0⦌) a b :=
  ⟨⟨Over.mk (show DeltaN.of.{w} (fun _ : Fin n => ⦋1⦌) ⟶ DeltaN.of (fun _ => ⦋0⦌) from
      fun _ => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0), (fun _ _ => lo, fun _ _ => hi)⟩,
    fun d l => ⟨(h d).1, (h d).2.1.trans (h d).2.2, (h d).1.trans (h d).2.1, (h d).2.2,
      (h d).2.1⟩,
    fun _ (l l' : Fin 1) hl => absurd hl (by
      rw [Subsingleton.elim l l']
      exact lt_irrefl _)⟩

/-- The grid `single a b lo hi h` has one cell. -/
theorem numCells_single (a b : Fin n → Fin ((⦋0⦌ : SimplexCategory).len + 1) → ℝ)
    (lo hi : ℝ) (h : ∀ d, a d 0 < lo ∧ lo < hi ∧ hi < b d 0) :
    DeltaN.numCells (single.{w} a b lo hi h).shape = 1 := by
  change ∏ k : Fin n, (⦋1⦌ : SimplexCategory).len = 1
  simp

/-- The box of the one cell of the grid `single a b lo hi h` is the open cube of the points whose
coordinates all lie strictly between `lo` and `hi`. -/
theorem box_single (a b : Fin n → Fin ((⦋0⦌ : SimplexCategory).len + 1) → ℝ)
    (lo hi : ℝ) (h : ∀ d, a d 0 < lo ∧ lo < hi ∧ hi < b d 0)
    (i : Fin (DeltaN.numCells (single.{w} a b lo hi h).shape)) :
    (single.{w} a b lo hi h).box i = {y | ∀ d, lo < y d ∧ y d < hi} := rfl

end Grid

end FactorizationHomology
