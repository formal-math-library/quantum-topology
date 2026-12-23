import Canon.Bridge.Proofs.Waldhausen.DiscSystem

/-!
# Returns of a curve to a rim

A curve of a surface that crosses the rims of a disc system transversely returns to a rim when it
leaves that rim and comes back from the same side, meeting no rim in between.

* `WaldhausenSphere.Band.curve`: the core by the angle.
* `WaldhausenSphere.DiscSystem.heightAlong`: the height in a chart along the core.
* `WaldhausenSphere.DiscSystem.IsTransverse`, `WaldhausenSphere.DiscSystem.Return`.
* `WaldhausenSphere.IsNullPair A γ β`: the closed curve of two paths bounds a disc in `A`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k : N → ℝ}

/-- The core of a band parametrised by the angle. -/
def Band.curve (a : Band k) (t : ℝ) : N := a.toFun (Complex.exp (t * Complex.I))

/-- The core curve is continuous. -/
theorem Band.continuous_curve (a : Band k) : Continuous a.curve :=
  a.contMDiffOn.continuousOn.comp_continuous (by fun_prop) fun t =>
    Band.norm_mem (Complex.norm_exp_ofReal_mul_I t)

/-- The core curve runs in the core. -/
theorem Band.curve_mem_core (a : Band k) (t : ℝ) : a.curve t ∈ a.core :=
  mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I t))

/-- The core curve lies in the surface. -/
theorem Band.curve_eq_zero (a : Band k) (t : ℝ) : k (a.curve t) = 0 :=
  a.core_subset (a.curve_mem_core t)

/-- The core curve has period `2π`. -/
theorem Band.curve_add_two_pi (a : Band k) (t : ℝ) : a.curve (t + 2 * π) = a.curve t := by
  rw [curve, curve]
  congr 1
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

namespace DiscSystem

/-- The height in the chart of the `j`th disc along a core. -/
def heightAlong (D : DiscSystem h) (a : Band k) (j : Fin D.card) (t : ℝ) : ℝ :=
  ((D.chart j).symm (a.curve t)).2

/-- The core meets the rims at finitely many angles of a period, and at each the height has a
derivative other than zero. -/
structure IsTransverse (D : DiscSystem h) (a : Band k) : Prop where
  finite : {t : ℝ | t ∈ Icc 0 (2 * π) ∧ a.curve t ∈ D.rims}.Finite
  exists_deriv : ∀ t : ℝ, ∀ j, a.curve t ∈ D.rim j → ∃ d ≠ 0, HasDerivAt (D.heightAlong a j) d t

/-- An arc of a core from a rim back to the same rim on the same side, off the rims in between. -/
structure Return (D : DiscSystem h) (a : Band k) where
  /-- The rim. -/
  index : Fin D.card
  /-- The angle at which the arc starts. -/
  first : ℝ
  /-- The angle at which the arc ends. -/
  last : ℝ
  /-- The side on which the arc runs. -/
  side : ℝ
  first_lt_last : first < last
  last_lt : last < first + 2 * π
  side_ne_zero : side ≠ 0
  first_mem : a.curve first ∈ D.rim index
  last_mem : a.curve last ∈ D.rim index
  notMem_rims : ∀ t ∈ Ioo first last, a.curve t ∉ D.rims
  eventually_first : ∀ᶠ t in 𝓝[>] first, 0 < side * D.heightAlong a index t
  eventually_last : ∀ᶠ t in 𝓝[<] last, 0 < side * D.heightAlong a index t

/-- The arc of a return, parametrised by the unit interval. -/
def Return.path {D : DiscSystem h} {a : Band k} (R : D.Return a) (s : ℝ) : N :=
  a.curve (R.first + s * (R.last - R.first))

end DiscSystem

/-- Two paths, the second from the end of the first to its start, make a closed curve that bounds
a singular disc in `A`. -/
def IsNullPair (A : Set N) (γ β : ℝ → N) : Prop :=
  ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) A ∧
    ∀ s ∈ Icc (0 : ℝ) 1, F (Complex.exp (((s * π : ℝ) : ℂ) * Complex.I)) = γ s ∧
      F (Complex.exp (((π + s * π : ℝ) : ℂ) * Complex.I)) = β s

end WaldhausenSphere
