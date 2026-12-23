/-
The bound of Υ by the slice genus: proof.
-/
import Canon.KnotFloer.Upsilon.Proofs.Agreement
import Canon.KnotFloer.Upsilon.Proofs.SliceBound
import Canon.KnotFloer.Upsilon.Statements

/-!
# Υ bounds the slice genus: proof

By `KnotFloer.isUpsilon_agreement`, the bound is proved for the least weights of classes on grid
diagrams.

## Main results

* `KnotFloer.abs_isUpsilon_le_mul_fourBallGenus_proved`: `Υ` bounds the slice genus.
-/

open scoped Manifold
open Metric

namespace KnotFloer

/-- The proof of `KnotFloer.abs_isUpsilon_le_mul_fourBallGenus`.

Route: `Υ` is read off from a grid diagram by `KnotFloer.isUpsilon_agreement`. Ozsváth, Stipsicz and
Szabó compare `Υ` with `ν⁻`, cite the bound of `ν⁻` by the slice genus, and get the other sign from
the mirror image. Departure: the bound needs neither `ν⁻` nor the mirror image; the grid maps of a
movie of a slice surface give both signs, `Grid.hasLevelClass_fourBallGenus` and
`Grid.neg_fourBallGenus_le_of_hasLevelClass`. The value of the right-handed trefoil is
`Grid.isLeast_hasLevelClass_rightTrefoil`, computed on a grid of size five in place of the formula
for alternating knots. -/
theorem abs_isUpsilon_le_mul_fourBallGenus_proved :
    (∀ K, (∃ f, IsUpsilon K f) ∧
        ∀ f, IsUpsilon K f → ∀ t : Set.Icc (0 : ℝ) 2,
          |f t| ≤ (t : ℝ) * (Knot.fourBallGenus K : ℝ)) ∧
      ∀ f, IsUpsilon Knot.rightTrefoil.toSphere f →
        ∀ t : Set.Icc (0 : ℝ) 2, (t : ℝ) ≤ 1 → f t = -(t : ℝ) :=
  abs_isUpsilon_le_mul_fourBallGenus_of_agreement isUpsilon_agreement

end KnotFloer
