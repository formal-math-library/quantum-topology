/-
Shared bookkeeping for the domains of classes of Whitney disks.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Passages, jumps and paths along closed curves

* `FloerAnalysis.crossCount`: the net number of passages of the angles `θ + 2πℤ` along a path of
  angles from `s` to `t`, when neither end is one of them.
* `FloerAnalysis.crossCount_self`: a path that returns passes nothing.
* `FloerAnalysis.sidePoint`: the point at signed distance `ε` to the left of the closed curve `c` at
  the angle `θ`, in the chart at that point of the curve.
* `FloerAnalysis.HasJump`: just left of the closed curve `c` at the angle `θ` the function `f`
  exceeds its value just right of it by `n`.
* `FloerAnalysis.HasJump.unique`: a jump is unique.
* `FloerAnalysis.curvePath`: the path along the closed curve `c` from the angle `s` to the angle
  `t`.
-/

open Set Filter Metric Topology HeegaardFloer
open scoped Manifold ComplexConjugate Real

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-! ### Counting passages -/

/-- The net number of passages of the angles `θ + 2πℤ` along a path of angles from `s` to `t`,
when neither end is one of them. -/
def crossCount (θ s t : ℝ) : ℤ :=
  ⌊(t - θ) / (2 * π)⌋ - ⌊(s - θ) / (2 * π)⌋

/-- A path that returns passes nothing. -/
theorem crossCount_self (θ s : ℝ) : crossCount θ s s = 0 :=
  sub_self _

/-! ### Jumps across a curve -/

section Jump

variable [ChartedSpace ℂ S]

/-- The point at signed distance `ε` to the left of the closed curve `c` at the angle `θ`, in the
chart at that point of the curve. -/
def sidePoint (c : Circle → S) (θ ε : ℝ) : S :=
  (chartAt ℂ (c (Circle.exp θ))).symm
    (chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp θ)) +
      (ε : ℂ) * (Complex.I * velocity c (Circle.exp θ)))

/-- Just left of the closed curve `c` at the angle `θ` the function `f` exceeds its value just
right of it by `n`. -/
def HasJump (f : S → ℤ) (c : Circle → S) (θ : ℝ) (n : ℤ) : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] 0, f (sidePoint c θ ε) - f (sidePoint c θ (-ε)) = n

variable {f g : S → ℤ} {c : Circle → S} {θ : ℝ} {n m : ℤ}

/-- A jump is unique. -/
theorem HasJump.unique (hn : HasJump f c θ n) (hm : HasJump f c θ m) : n = m := by
  obtain ⟨ε, h₁, h₂⟩ := (hn.and hm).exists
  exact h₁.symm.trans h₂

end Jump

/-! ### Paths along a curve -/

/-- The path along the closed curve `c` from the angle `s` to the angle `t`. -/
def curvePath (c : Circle → S) (hc : Continuous c) (s t : ℝ) :
    Path (c (Circle.exp s)) (c (Circle.exp t)) where
  toFun r := c (Circle.exp ((1 - (r : ℝ)) * s + r * t))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

end FloerAnalysis
