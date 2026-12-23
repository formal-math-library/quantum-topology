/-
Parallel curves of a closed plane curve and the parallel push-offs of a framed knot: definitions
and first lemmas.
-/
import Canon.Diagram.Plane
import Canon.Knot.Framed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Parallel curves and parallel push-offs

The parallel curve of a plane curve `γ` at the level `s` is the curve
`t ↦ γ t + s • (quarter turn of γ' t)`: every point is moved to its left by `s` times the length
of the velocity.  For a closed curve in general position and small levels, two parallel curves meet
only near the double points of `γ`, exactly once near each of them: the parallels of the two
branches through a double point form a grid.  This file fixes the vocabulary for this statement.

## Main definitions

* `Diagram.quarter`: the counterclockwise quarter turn of the plane.
* `Diagram.parallel`: the parallel curve at a given level.
* `Diagram.IsDoubleParam`: two parameters of a double point of a closed curve of period `2π`.
* `Diagram.IsParallelGrid γ z ε δ`: for levels of absolute value at most `ε` the parallels of `γ`
  meet only in the windows of radius `δ` around the parameters of the double points of `γ`,
  exactly once in each window, transversally, with the sign of the double point, at parameters
  that are monotone in the levels; and the height function `z` orders the two branches in each
  window as at the double point.
* `Knot.FramedLink.IsPushoffCable K ε C`: the link `C` consists of the push-offs of the framed
  knot `K` at the levels `ε, 2ε, …, kε` along its field.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- The counterclockwise quarter turn of the plane: `(x, y) ↦ (-y, x)`. -/
def quarter (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-(v 1), v 0]

@[simp] theorem quarter_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : quarter v 0 = -(v 1) := rfl

@[simp] theorem quarter_apply_one (v : EuclideanSpace ℝ (Fin 2)) : quarter v 1 = v 0 := rfl

/-- The quarter turn of a sum. -/
theorem quarter_add (v w : EuclideanSpace ℝ (Fin 2)) : quarter (v + w) = quarter v + quarter w := by
  ext i
  fin_cases i
  · simp [quarter]
    ring
  · simp [quarter]

/-- The parallel curve of the plane curve `γ` at the level `s`: the point of parameter `t` is
moved by `s` times the quarter turn of the velocity, to the left of the curve when `s > 0`. -/
noncomputable def parallel (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  γ t + s • quarter (deriv γ t)

/-- The parallel curve at the level `0` is the curve. -/
@[simp] theorem parallel_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : parallel γ 0 t = γ t := by
  simp [parallel]

/-- The parallel curves of a translate of the parameter are the translates of the parallel
curves. -/
theorem parallel_comp_add_const (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a s x : ℝ) :
    parallel (fun y => γ (a + y)) s x = parallel γ s (a + x) := by
  have h : deriv (fun y => γ (a + y)) x = deriv γ (a + x) := deriv_comp_const_add γ a x
  rw [parallel, parallel, h]

/-- The parallel curves of a curve of period `2π` have period `2π`. -/
theorem parallel_periodic {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : Function.Periodic γ (2 * Real.pi)) (s : ℝ) :
    Function.Periodic (parallel γ s) (2 * Real.pi) := by
  intro t
  have h1 : (fun x => γ (x + 2 * Real.pi)) = γ := funext h
  have h2 : deriv (fun x => γ (x + 2 * Real.pi)) t = deriv γ (t + 2 * Real.pi) :=
    deriv_comp_add_const _ _ _
  rw [h1] at h2
  rw [parallel, parallel, h t, ← h2]

/-- The parallel curves of a smooth curve are smooth, jointly in the level and the parameter. -/
theorem contDiff_parallel {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => parallel γ p.1 p.2 := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 h).2
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => quarter (deriv γ p.2) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact ((contDiff_euclidean.1 hd 1).comp contDiff_snd).neg
    · exact (contDiff_euclidean.1 hd 0).comp contDiff_snd
  exact (h.comp contDiff_snd).add (contDiff_fst.smul hq)

/-- Each parallel curve of a smooth curve is smooth. -/
theorem contDiff_parallel_right {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : ContDiff ℝ ∞ γ) (s : ℝ) :
    ContDiff ℝ ∞ (parallel γ s) :=
  (contDiff_parallel h).comp (contDiff_const.prodMk contDiff_id)

/-- The parameters `a` and `b` of a closed plane curve of period `2π` are the two parameters of
a double point: they have the same image and do not differ by a multiple of the period. -/
def IsDoubleParam (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : Prop :=
  γ a = γ b ∧ ¬ ∃ m : ℤ, a - b = m * (2 * Real.pi)

/-- The two parameters of a double point may be exchanged. -/
theorem IsDoubleParam.symm {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (h : IsDoubleParam γ a b) : IsDoubleParam γ b a := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨m, hm⟩
  exact h.2 ⟨-m, by push_cast; linarith⟩

/-- The parameters of the double points of a knot diagram. -/
theorem isDoubleParam_iff (D : PlaneDiagram 1) (a b : ℝ) :
    IsDoubleParam (D 0) a b ↔ D 0 a = D 0 b ∧ ¬ SameParam (0 : Fin 1) 0 a b := by
  unfold IsDoubleParam SameParam
  simp

/-- **The grid of the parallels of a closed plane curve.**  For the closed curve `γ` of period
`2π`, the height function `z`, the bound `ε` for the levels and the radius `δ` of the windows:

* the parameters of the double points of `γ` are at least `3δ` apart;
* the parallels at the levels `|s| ≤ ε` are immersed;
* for the two parameters `a`, `b` of a double point and two levels, the parallel of the first
  level, at a parameter within `δ` of `a`, meets the parallel of the second level, at a parameter
  within `δ` of `b`, exactly once;
* two parallels have no other common points, and a parallel has no other double points;
* the two parallels cross there with the sign of the double point of `γ`;
* on a parallel, the crossings near `a` with the parallels of the other branch come in the order
  of their levels, reversed when `γ' b` points to the left of `γ' a`;
* in the windows of a double point the height function orders the branches as at the double
  point. -/
structure IsParallelGrid (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → ℝ) (ε δ : ℝ) : Prop where
  ε_pos : 0 < ε
  δ_pos : 0 < δ
  separated : ∀ a b a' b', IsDoubleParam γ a b → IsDoubleParam γ a' b' → a ≠ a' →
    3 * δ ≤ |a - a'|
  deriv_ne_zero : ∀ s t, |s| ≤ ε → deriv (parallel γ s) t ≠ 0
  existsUnique : ∀ a b, IsDoubleParam γ a b → ∀ s s', |s| ≤ ε → |s'| ≤ ε →
    ∃! q : ℝ × ℝ, |q.1 - a| < δ ∧ |q.2 - b| < δ ∧ parallel γ s q.1 = parallel γ s' q.2
  complete : ∀ s s' t t', |s| ≤ ε → |s'| ≤ ε → parallel γ s t = parallel γ s' t' →
    (s = s' ∧ ∃ m : ℤ, t - t' = m * (2 * Real.pi)) ∨
      ∃ a b, IsDoubleParam γ a b ∧ |t - a| < δ ∧ |t' - b| < δ
  planeDet_pos : ∀ a b, IsDoubleParam γ a b → ∀ s s' t t', |s| ≤ ε → |s'| ≤ ε → |t - a| < δ →
    |t' - b| < δ →
    0 < planeDet (deriv (parallel γ s) t) (deriv (parallel γ s') t') *
      planeDet (deriv γ a) (deriv γ b)
  monotone : ∀ a b, IsDoubleParam γ a b → ∀ s s₁ s₂ t₁ t₁' t₂ t₂', |s| ≤ ε → |s₁| ≤ ε →
    |s₂| ≤ ε → |t₁ - a| < δ → |t₁' - b| < δ → |t₂ - a| < δ → |t₂' - b| < δ →
    parallel γ s t₁ = parallel γ s₁ t₁' → parallel γ s t₂ = parallel γ s₂ t₂' → s₁ < s₂ →
    0 < (t₁ - t₂) * planeDet (deriv γ a) (deriv γ b)
  height : ∀ a b, IsDoubleParam γ a b → ∀ t t', |t - a| < δ → |t' - b| < δ →
    (z t < z t' ↔ z a < z b)

end Diagram

namespace Knot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The link `C` with `k` components consists of the push-offs of the framed knot `K` along its
field at the levels `ε, 2ε, …, kε`: its `j`-th component is the curve
`t ↦ K t + ((j + 1) ε) • (field of K at t)`. -/
def FramedLink.IsPushoffCable (K : FramedLink F 1) (ε : ℝ) {k : ℕ} (C : Link 𝓘(ℝ, F) F k) : Prop :=
  ∀ (j : Fin k) (t : ℝ), C j t = K.toFun 0 t + (ε * ((j : ℝ) + 1)) • K.framing 0 t

end Knot
