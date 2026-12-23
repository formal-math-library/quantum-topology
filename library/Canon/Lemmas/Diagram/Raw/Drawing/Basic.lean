/-
Drawings of an oriented code by closed curves in the complex plane, and the winding sum of a flow.
-/
import Canon.Lemmas.Diagram.Raw.Basic
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Analysis.LogIntegral
import Canon.Lemmas.Analysis.ComplexCurveLocal
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.IntermediateValue

/-!
# Drawings of a code in the complex plane

A drawing of an oriented code `(P, o)` consists of finitely many closed curves in the complex plane
and of a parameter point for every dart, such that the four darts of a crossing sit at one point
through which two transversal branches pass, the darts leave this point counterclockwise in their
order, and the curve runs from each dart along which it leaves a crossing to the other end of the
arc without meeting another point of the curves.

This file sets up drawings and the winding sum of an integer function on the darts.

## Main definitions and results

* `Diagram.RawPD.ComplexDrawing P o k`: drawings of `(P, o)` by `k` closed curves.
* `Diagram.RawPD.ComplexDrawing.windingSum`: for `z : P.Dart → ℤ`, the sum over the arcs, each with
  the weight `z` of the dart at which it starts, of the integrals of `dw / (w - q)`.
* `Diagram.RawPD.ComplexDrawing.exists_int_windingSum`: if `z` is a flow, the winding sum at a point
  off the curves is an integer multiple of `2πi`.
* `Diagram.RawPD.ComplexDrawing.windingSum_eq_of_isPreconnected`: the winding sum of a flow is
  constant on every preconnected set that does not meet the curves.
-/

open Set ComplexCurve

open scoped Topology

namespace Diagram

namespace RawPD

/-- The sign of a dart of an oriented code: `1` if the strand leaves the crossing at the dart and
`-1` if it arrives there. -/
def Orientation.sgn {P : RawPD} (o : P.Orientation) (d : P.Dart) : ℝ :=
  if o.out d = true then 1 else -1

theorem Orientation.sgn_of_out {P : RawPD} (o : P.Orientation) {d : P.Dart} (h : o.out d = true) :
    o.sgn d = 1 := if_pos h

theorem Orientation.sgn_of_not_out {P : RawPD} (o : P.Orientation) {d : P.Dart}
    (h : ¬ o.out d = true) : o.sgn d = -1 := if_neg h

theorem Orientation.sgn_eq_or {P : RawPD} (o : P.Orientation) (d : P.Dart) :
    o.sgn d = 1 ∨ o.sgn d = -1 := by
  unfold Orientation.sgn
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem Orientation.sgn_mul_self {P : RawPD} (o : P.Orientation) (d : P.Dart) :
    o.sgn d * o.sgn d = 1 := by
  rcases o.sgn_eq_or d with h | h <;> rw [h] <;> norm_num

theorem Orientation.abs_sgn {P : RawPD} (o : P.Orientation) (d : P.Dart) : |o.sgn d| = 1 := by
  rcases o.sgn_eq_or d with h | h <;> rw [h] <;> norm_num

theorem Orientation.sgn_edge {P : RawPD} (o : P.Orientation) (d : P.Dart) :
    o.sgn (P.edge d) = -o.sgn d := by
  unfold Orientation.sgn
  rw [o.out_edge]
  cases o.out d <;> simp

theorem Orientation.sgn_opp {P : RawPD} (o : P.Orientation) (d : P.Dart) :
    o.sgn (P.opp d) = -o.sgn d := by
  unfold Orientation.sgn
  rw [o.out_opp]
  cases o.out d <;> simp

/-- A drawing of the oriented code `(P, o)` by `k` closed curves in the complex plane.  The curves
`curve i` have period `2π` and nowhere vanishing continuous derivative `velocity i`.  The dart `d`
sits at the parameter `par d` of the curve `comp d`.  The two darts of a strand through a crossing
sit at the same parameter point; a dart and the next one counterclockwise sit at two different
parameter points with the same image, the only ones with this image, and the directions in which
they leave this point (along the velocity for a dart with `o.out`, against it otherwise) form a
positive pair.  Finally, from a dart `d` with `o.out d` the curve reaches the other end of the arc
of `d` after the parameter has grown by `step d`, and in between it passes through no point of the
plane through which the curves pass another time; different such darts sit at different parameter
points. -/
structure ComplexDrawing (P : RawPD) (o : P.Orientation) (k : ℕ) where
  /-- The closed curves. -/
  curve : Fin k → ℝ → ℂ
  /-- The derivatives of the curves. -/
  velocity : Fin k → ℝ → ℂ
  /-- The curve on which a dart sits. -/
  comp : P.Dart → Fin k
  /-- The parameter at which a dart sits. -/
  par : P.Dart → ℝ
  /-- The length of the parameter interval of the arc that starts at a dart. -/
  step : P.Dart → ℝ
  hasDerivAt : ∀ i t, HasDerivAt (curve i) (velocity i t) t
  continuous_velocity : ∀ i, Continuous (velocity i)
  velocity_ne_zero : ∀ i t, velocity i t ≠ 0
  periodic : ∀ i, Function.Periodic (curve i) (2 * Real.pi)
  periodic_velocity : ∀ i, Function.Periodic (velocity i) (2 * Real.pi)
  comp_opp : ∀ d, comp (P.opp d) = comp d
  par_opp : ∀ d, par (P.opp d) = par d
  curve_rot : ∀ d, curve (comp (P.rot d)) (par (P.rot d)) = curve (comp d) (par d)
  sameParam_of_curve_eq : ∀ d i s, curve i s = curve (comp d) (par d) →
    SameParam i (comp d) s (par d) ∨ SameParam i (comp (P.rot d)) s (par (P.rot d))
  not_sameParam_rot : ∀ d, ¬ SameParam (comp d) (comp (P.rot d)) (par d) (par (P.rot d))
  cross_pos : ∀ d, 0 < cross (o.sgn d * velocity (comp d) (par d))
    (o.sgn (P.rot d) * velocity (comp (P.rot d)) (par (P.rot d)))
  step_pos : ∀ d, o.out d = true → 0 < step d
  sameParam_edge : ∀ d, o.out d = true →
    SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + step d)
  simple_of_mem : ∀ d, o.out d = true → ∀ θ ∈ Ioo 0 (step d), ∀ i s,
    curve i s = curve (comp d) (par d + θ) → SameParam i (comp d) s (par d + θ)
  eq_of_sameParam : ∀ d d', o.out d = true → o.out d' = true →
    SameParam (comp d) (comp d') (par d) (par d') → d = d'

namespace ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

theorem continuous_curve (i : Fin k) : Continuous (A.curve i) :=
  continuous_iff_continuousAt.2 fun t => (A.hasDerivAt i t).continuousAt

/-- The curves depend only on the point of the circles. -/
theorem curve_eq_of_sameParam {i j : Fin k} {s t : ℝ} (h : SameParam i j s t) :
    A.curve i s = A.curve j t := by
  obtain ⟨rfl, m, hm⟩ := h
  have hs : s = t + m * (2 * Real.pi) := by linarith
  rw [hs]
  exact (A.periodic i).int_mul m t

/-- The velocities depend only on the point of the circles. -/
theorem velocity_eq_of_sameParam {i j : Fin k} {s t : ℝ} (h : SameParam i j s t) :
    A.velocity i s = A.velocity j t := by
  obtain ⟨rfl, m, hm⟩ := h
  have hs : s = t + m * (2 * Real.pi) := by linarith
  rw [hs]
  exact (A.periodic_velocity i).int_mul m t

/-- The set of the points of the plane that lie on the curves. -/
def support : Set ℂ := {p | ∃ i t, A.curve i t = p}

theorem curve_mem_support (i : Fin k) (t : ℝ) : A.curve i t ∈ A.support := ⟨i, t, rfl⟩

/-- A parameter point is simple when no other parameter point has the same image. -/
def IsSimple (i : Fin k) (t : ℝ) : Prop := ∀ j s, A.curve j s = A.curve i t → SameParam j i s t

variable {A}

theorem IsSimple.of_sameParam {i j : Fin k} {s t : ℝ} (h : A.IsSimple i t)
    (hs : SameParam j i s t) : A.IsSimple j s := fun l u hu =>
  (h l u (hu.trans (A.curve_eq_of_sameParam hs))).trans hs.symm

variable (A)

/-- The parameter point of a dart is not simple. -/
theorem not_isSimple_par (d : P.Dart) : ¬ A.IsSimple (A.comp d) (A.par d) := fun h =>
  A.not_sameParam_rot d (h _ _ (A.curve_rot d)).symm

/-- The parameter points strictly inside an arc are simple. -/
theorem isSimple_of_mem {d : P.Dart} (hd : o.out d = true) {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.step d)) :
    A.IsSimple (A.comp d) (A.par d + θ) := A.simple_of_mem d hd θ hθ

/-- The point of the plane at which a dart sits. -/
def point (d : P.Dart) : ℂ := A.curve (A.comp d) (A.par d)

theorem point_mem_support (d : P.Dart) : A.point d ∈ A.support := A.curve_mem_support _ _

theorem point_rot (d : P.Dart) : A.point (P.rot d) = A.point d := A.curve_rot d

/-- The four darts of a crossing sit at the same point. -/
theorem point_eq (c : P.Crossing) (i : ZMod 4) : A.point (c, i) = A.point (c, 0) := by
  have h1 : A.point (c, 1) = A.point (c, 0) := A.point_rot (c, 0)
  have h2 : A.point (c, 2) = A.point (c, 1) := A.point_rot (c, 1)
  have h3 : A.point (c, 3) = A.point (c, 2) := A.point_rot (c, 2)
  fin_cases i
  · rfl
  · exact h1
  · exact h2.trans h1
  · exact h3.trans (h2.trans h1)

/-- The arc that starts at a dart ends at the point of the other dart of the arc. -/
theorem curve_add_step {d : P.Dart} (hd : o.out d = true) :
    A.curve (A.comp d) (A.par d + A.step d) = A.point (P.edge d) :=
  (A.curve_eq_of_sameParam (A.sameParam_edge d hd)).symm

/-- The direction in which a dart leaves its crossing. -/
def dir (d : P.Dart) : ℂ := o.sgn d * A.velocity (A.comp d) (A.par d)

theorem cross_dir_pos (d : P.Dart) : 0 < cross (A.dir d) (A.dir (P.rot d)) := A.cross_pos d

/-- The integral of `dw / (w - q)` along the arc that starts at the dart `d`. -/
noncomputable def arcIntegral (d : P.Dart) (q : ℂ) : ℂ :=
  ∫ t in A.par d..A.par d + A.step d, A.velocity (A.comp d) t / (A.curve (A.comp d) t - q)

/-- The winding sum of an integer function `z` on the darts about the point `q`: the sum over
the arcs, each with the weight `z d` of the dart `d` at which it starts, of the integrals of
`dw / (w - q)`. -/
noncomputable def windingSum (z : P.Dart → ℤ) (q : ℂ) : ℂ :=
  ∑ d, if o.out d = true then (z d : ℂ) * A.arcIntegral d q else 0

theorem continuousOn_arcIntegral (d : P.Dart) : ContinuousOn (A.arcIntegral d) A.supportᶜ := by
  refine (LogIntegral.continuousOn_integral (A.continuous_curve (A.comp d))
    (A.continuous_velocity (A.comp d)) (A.par d) (A.par d + A.step d)).mono ?_
  rintro q hq ⟨t, -, rfl⟩
  exact hq (A.curve_mem_support _ _)

theorem continuousOn_windingSum (z : P.Dart → ℤ) : ContinuousOn (A.windingSum z) A.supportᶜ := by
  unfold windingSum
  refine continuousOn_finsetSum _ fun d _ => ?_
  split_ifs
  · exact continuousOn_const.mul (A.continuousOn_arcIntegral d)
  · exact continuousOn_const

/-- The exponential of the integral along an arc is the quotient of its endpoints seen from
`q`. -/
theorem exp_arcIntegral {d : P.Dart} (hd : o.out d = true) {q : ℂ} (hq : q ∉ A.support) :
    Complex.exp (A.arcIntegral d q) * (A.point d - q) = A.point (P.edge d) - q := by
  rw [← A.curve_add_step hd]
  exact LogIntegral.exp_integral_mul (A.hasDerivAt (A.comp d)) (A.continuous_velocity (A.comp d))
    fun t _ h => hq (h ▸ A.curve_mem_support _ _)

/-- **The winding sum of a flow is an integer multiple of `2πi`** at every point off the
curves. -/
theorem exists_int_windingSum (z : P.Dart → ℤ) (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {q : ℂ} (hq : q ∉ A.support) :
    ∃ n : ℤ, A.windingSum z q = n * (2 * Real.pi * Complex.I) := by
  classical
  -- logarithms of the crossing points seen from `q`
  set L : P.Dart → ℂ := fun d => Complex.log (A.point d - q) with hL
  have hne : ∀ d, A.point d - q ≠ 0 := fun d =>
    sub_ne_zero.2 fun h => hq (h ▸ A.point_mem_support d)
  have hexp : ∀ d, Complex.exp (L d) = A.point d - q := fun d => Complex.exp_log (hne d)
  have hLc : ∀ (c : P.Crossing) (i : ZMod 4), L (c, i) = L (c, 0) := fun c i => by
    simp only [hL, A.point_eq c i]
  -- each arc integral is a difference of logarithms up to a multiple of `2πi`
  have hstep : ∀ d, ∃ n : ℤ, o.out d = true →
      A.arcIntegral d q = L (P.edge d) - L d + n * (2 * Real.pi * Complex.I) := by
    intro d
    by_cases hd : o.out d = true
    · have h1 := A.exp_arcIntegral hd hq
      rw [← hexp d, ← hexp (P.edge d), ← Complex.exp_add] at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨n, fun _ => by linear_combination hn⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose n hn using hstep
  -- the differences of logarithms cancel
  have hsum0 : ∑ d, (if o.out d = true then (z d : ℂ) * (L (P.edge d) - L d) else 0) = 0 := by
    have h1 : ∑ d, (if o.out d = true then (z d : ℂ) * L (P.edge d) else 0) =
        ∑ d, (if o.out d = true then 0 else -((z d : ℂ) * L d)) := by
      rw [← Equiv.sum_comp P.edgePerm]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (if o.out (P.edge d) = true then (z (P.edge d) : ℂ) * L (P.edge (P.edge d)) else 0) = _
      rw [o.out_edge, P.edge_edge, hz]
      cases o.out d <;> simp
    have h2 : ∑ d, (if o.out d = true then (z d : ℂ) * (L (P.edge d) - L d) else 0) =
        ∑ d, (if o.out d = true then (z d : ℂ) * L (P.edge d) else 0) -
          ∑ d, (if o.out d = true then (z d : ℂ) * L d else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    rw [h2, h1, ← Finset.sum_sub_distrib]
    have h3 : ∀ d, ((if o.out d = true then (0 : ℂ) else -((z d : ℂ) * L d)) -
        (if o.out d = true then (z d : ℂ) * L d else 0)) = -((z d : ℂ) * L d) := by
      intro d
      split_ifs <;> ring
    simp only [h3]
    rw [Finset.sum_neg_distrib, neg_eq_zero, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => ?_
    have h4 : ∑ i : ZMod 4, (z (c, i) : ℂ) * L (c, i) =
        (∑ i : ZMod 4, (z (c, i) : ℂ)) * L (c, 0) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [hLc c i]
    rw [h4, ← Int.cast_sum, hc c, Int.cast_zero, zero_mul]
  refine ⟨∑ d, if o.out d = true then z d * n d else 0, ?_⟩
  have h5 : A.windingSum z q =
      ∑ d, ((if o.out d = true then (z d : ℂ) * (L (P.edge d) - L d) else 0) +
      ((if o.out d = true then z d * n d else 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    unfold windingSum
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : o.out d = true
    · simp only [hd, if_true]
      rw [hn d hd]
      push_cast
      ring
    · simp [hd]
  rw [h5, Finset.sum_add_distrib, hsum0, zero_add, ← Finset.sum_mul]
  push_cast
  rfl

/-- **The winding sum of a flow is constant on preconnected sets off the curves.** -/
theorem windingSum_eq_of_isPreconnected (z : P.Dart → ℤ) (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {S : Set ℂ} (hS : IsPreconnected S)
    (hsub : S ⊆ A.supportᶜ) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    A.windingSum z x = A.windingSum z y := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  set f : ℂ → ℝ := fun q => (A.windingSum z q / (2 * Real.pi * Complex.I)).re with hf
  have hfc : ContinuousOn f S :=
    Complex.continuous_re.comp_continuousOn (((A.continuousOn_windingSum z).mono hsub).div_const _)
  have hfint : ∀ q ∈ S, ∃ n : ℤ, A.windingSum z q = n * (2 * Real.pi * Complex.I) ∧ f q = n := by
    intro q hq
    obtain ⟨n, hn⟩ := A.exists_int_windingSum z hz hc (hsub hq)
    refine ⟨n, hn, ?_⟩
    simp only [hf, hn]
    rw [mul_div_assoc, div_self hpi, mul_one]
    exact Complex.intCast_re n
  have himg : IsPreconnected (f '' S) := hS.image f hfc
  have key : ∀ x y : ℂ, x ∈ S → y ∈ S → ∀ n m : ℤ, f x = n → f y = m → ¬ n < m := by
    intro x y hx hy n m hfn hfm hlt
    have hsub' := himg.Icc_subset ⟨x, hx, hfn⟩ ⟨y, hy, hfm⟩
    have hmem : (n : ℝ) + 1 / 2 ∈ Icc (n : ℝ) m := by
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      exact ⟨by linarith, by linarith⟩
    obtain ⟨q, hq, hfq⟩ := hsub' hmem
    obtain ⟨l, -, hfl⟩ := hfint q hq
    rw [hfl] at hfq
    have h1 : (2 * l : ℝ) = 2 * n + 1 := by linarith
    have h2 : (2 * l : ℤ) = 2 * n + 1 := by exact_mod_cast h1
    omega
  obtain ⟨n, hn, hfn⟩ := hfint x hx
  obtain ⟨m, hm, hfm⟩ := hfint y hy
  have hnm : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · exact absurd h (key x y hx hy n m hfn hfm)
    · exact h
    · exact absurd h (key y x hy hx m n hfm hfn)
  rw [hn, hm, hnm]

end ComplexDrawing

end RawPD

end Diagram
