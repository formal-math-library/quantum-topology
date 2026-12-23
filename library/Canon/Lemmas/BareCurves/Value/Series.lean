/-
Lemmas only: values of curves that are Laurent series.
-/
import Canon.Lemmas.BareCurves.Value.Local
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.LaurentSeries

/-!
# Values that are Laurent series

Curves with a small Euler characteristic have values of a high order in `z`.  So a function with
values in the Laurent series has a value, although there are infinitely many curves.

## Main definitions

* `BareCurves.seriesTail m`: the series of order at least `m`.
* `BareCurves.IsSeriesValueIn`: the value of a function of curves, as a series.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

/-- The series of order at least `m`. -/
def seriesTail (m : ℤ) : Submodule ℚ ℚ⸨X⸩ where
  carrier := {x | ∀ j < m, x.coeff j = 0}
  add_mem' hx hy j hj := by rw [HahnSeries.coeff_add, hx j hj, hy j hj, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c x hx j hj := by rw [HahnSeries.coeff_smul, hx j hj, smul_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  (closes : C(Circle, OrientedFrameBundle o) → Prop)

/-- The series `x` is **the value** of the function `F` for the curves of area `a` in the open set
`U`, up to series of any order. -/
def IsSeriesValueIn (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) (i : M → X) (U : Set X)
    (a : ℝ) (F : BareMap (range i) → ℚ⸨X⸩) (x : ℚ⸨X⸩) : Prop :=
  ∀ m : ℤ, ∀ᶠ n in atBot, IsValueIn closes σ J i U a n (fun u => (seriesTail m).mkQ (F u))
    ((seriesTail m).mkQ x)

end BareCurves
