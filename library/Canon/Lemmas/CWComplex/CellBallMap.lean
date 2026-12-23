/-
The characteristic maps of the cells of a CW complex as continuous maps on the closed balls.
-/
import Canon.AlgebraicTopology.CellularChain
import Canon.Lemmas.CWComplex.SkeletonGluing

/-!
# The characteristic maps on the closed balls

Mathlib's characteristic map of an `n`-cell of a CW complex is a partial equivalence defined on
all of `Fin n → ℝ`, continuous on the closed unit ball.  `Topology.RelCWComplex.cellBallMap` is
its restriction to the closed ball, as a bundled continuous map: the form in which a cell has a
cellular chain (`Topology.RelCWComplex.cellClass`).  It takes the ball into the skeleton of the
cells of dimension at most `n`, and the unit sphere into the skeleton of the cells of dimension
less than `n`.
-/

open Set Metric

universe u

namespace Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- The characteristic map of an `n`-cell of a CW complex, as a continuous map on the closed unit
ball. -/
noncomputable def cellBallMap (n : ℕ) (i : cell C n) :
    C(closedBall (0 : Fin n → ℝ) 1, X) :=
  ⟨fun x => map n i x, continuousOn_iff_continuous_domRestrict.1 (continuousOn n i)⟩

/-- The value of the characteristic map on the closed ball. -/
theorem cellBallMap_apply (n : ℕ) (i : cell C n) (x : closedBall (0 : Fin n → ℝ) 1) :
    cellBallMap n i x = map n i x := rfl

variable [T2Space X]

/-- The characteristic map of an `n`-cell takes the closed ball into the skeleton of the cells
of dimension at most `n`. -/
theorem cellBallMap_mem_liftedSkeletonLT_succ (n : ℕ) (i : cell C n)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    cellBallMap n i x ∈ liftedSkeletonLT (id : X → X) C (n + 1) := by
  have h : map n i x ∈ (skeletonLT C ((n : ℕ∞) + 1) : Set X) :=
    closedCell_subset_skeletonLT n i (mem_image_of_mem _ x.2)
  have hc : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := Nat.cast_succ n
  change map n i x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)
  rw [hc]
  exact h

/-- The characteristic map of an `n`-cell takes the unit sphere into the skeleton of the cells
of dimension less than `n`. -/
theorem cellBallMap_mem_liftedSkeletonLT (n : ℕ) (i : cell C n)
    (x : closedBall (0 : Fin n → ℝ) 1) (hx : ‖(x : Fin n → ℝ)‖ = 1) :
    cellBallMap n i x ∈ liftedSkeletonLT (id : X → X) C n :=
  (map_mem_skeletonLT_iff i x.2).2 (mem_sphere_zero_iff_norm.2 hx)

end Topology.RelCWComplex
