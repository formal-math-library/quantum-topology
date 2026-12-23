/-
A window about an event of a family of closed plane curves in which nearby curves are graphs.
-/
import Canon.Lemmas.Diagram.DiscArcs
import Canon.Diagram.PlaneMoves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A window in which nearby curves are graphs

Near a point of a system of closed plane curves through which finitely many branches pass, none
of them with vertical velocity, every system of curves which is close to the given one, together
with its velocities, looks the same in a small window: it meets the window in one arc for each
branch, and along each arc the first coordinate is strictly monotone, so that the arc is the
graph of a function of the first coordinate.

## Main results

* `Diagram.exists_window_graphs`: the window, the parameter boxes of the branches and the bound
  on the distance for which nearby systems meet the window in monotone arcs only.
* `Diagram.exists_graph_of_deriv_ne_zero`: an arc along which the first coordinate is strictly
  monotone, and which runs across a range of the first coordinate, is the graph of a smooth
  function over this range.
-/

open Set Filter Topology
open scoped ContDiff

namespace Diagram

variable {n : ℕ}

/-- The absolute value of a coordinate of a vector of the plane is at most its norm. -/
theorem abs_apply_le_norm (z : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) : |z k| ≤ ‖z‖ := by
  have h := PiLp.norm_apply_le z k
  rwa [Real.norm_eq_abs] at h

/-- The norm of a vector of the plane is at most the sum of the absolute values of its
coordinates. -/
theorem norm_le_abs_add_abs (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ≤ |z 0| + |z 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]

/-- The coordinates of a differentiable plane curve are differentiable, with the coordinates of
the velocity as derivatives. -/
theorem hasDerivAt_apply {Q : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : DifferentiableAt ℝ Q t) (k : Fin 2) : HasDerivAt (fun s => Q s k) (deriv Q t k) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt

/-- **Nearby curves are graphs in a small window.**  Let `γ` be a system of closed plane curves
of class `C¹` and let the parameter points `(κ β, τ β)`, for `β` in a finite set, be the only
ones with image `x`, none of them with vertical velocity.  Then there are a parameter half-width
`w`, a window `|z 0 - x 0| ≤ r₁`, `|z 1 - x 1| ≤ r₂` about `x`, all as small as we please, and a
bound `ε > 0` such that for every system `Q` of differentiable curves which is `ε`-close to `γ`
together with its velocities: a parameter point that `Q` maps into the window lies in one of the
boxes of half-width `w` about the `τ β`; and on each box the first coordinate of `Q` is strictly
monotone, in the direction `ς β` of the first coordinate of the velocity of `γ`, it runs from
one side of the window to the other, and wherever it is in the range of the window the second
coordinate is strictly inside the range of the window. -/
theorem exists_window_graphs {B : Type*} [Finite B] {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ l, ContDiff ℝ 1 (γ l)) (hper : ∀ l, Function.Periodic (γ l) (2 * Real.pi))
    {x : EuclideanSpace ℝ (Fin 2)} {κ : B → Fin n} {τ : B → ℝ} (hτ : ∀ β, γ (κ β) (τ β) = x)
    (hx : ∀ l t, γ l t = x → ∃ β, SameParam (κ β) l (τ β) t)
    (hv : ∀ β, deriv (γ (κ β)) (τ β) 0 ≠ 0) {w₀ r₀ : ℝ} (hw₀ : 0 < w₀) (hr₀ : 0 < r₀) :
    ∃ (ς : B → ℝ) (w r₁ r₂ ε : ℝ), (∀ β, ς β = 1 ∨ ς β = -1) ∧
      (∀ β, 0 < ς β * deriv (γ (κ β)) (τ β) 0) ∧ 0 < w ∧ w ≤ w₀ ∧ 0 < r₁ ∧ r₁ ≤ r₀ ∧
      0 < r₂ ∧ r₂ ≤ r₀ ∧ 0 < ε ∧
      ∀ Q : Fin n → ℝ → EuclideanSpace ℝ (Fin 2), (∀ l, Differentiable ℝ (Q l)) →
        (∀ l t, dist (Q l t) (γ l t) ≤ ε ∧ dist (deriv (Q l) t) (deriv (γ l) t) ≤ ε) →
        (∀ l u, |Q l u 0 - x 0| ≤ r₁ → |Q l u 1 - x 1| ≤ r₂ →
          ∃ β, PlaneDiagram.OnArc (κ β) (τ β - w) (τ β + w) l u) ∧
        ∀ β, (∀ t ∈ Icc (τ β - w) (τ β + w), 0 < ς β * deriv (Q (κ β)) t 0) ∧
          ς β * (Q (κ β) (τ β - w) 0 - x 0) < -r₁ ∧ r₁ < ς β * (Q (κ β) (τ β + w) 0 - x 0) ∧
          ∀ t ∈ Icc (τ β - w) (τ β + w), |Q (κ β) t 0 - x 0| ≤ r₁ → |Q (κ β) t 1 - x 1| < r₂ := by
  classical
  have hcont : ∀ l, Continuous (γ l) := fun l => (hγ l).continuous
  have hcont' : ∀ l, Continuous (deriv (γ l)) := fun l => (hγ l).continuous_deriv_one
  -- finitely many positive numbers have a positive lower bound, finitely many numbers a bound
  have hmin : ∀ f : B → ℝ, (∀ β, 0 < f β) → ∃ m > 0, ∀ β, m ≤ f β := by
    intro f hf
    rcases isEmpty_or_nonempty B with h | h
    · exact ⟨1, one_pos, fun β => isEmptyElim β⟩
    · obtain ⟨β₀, hβ₀⟩ := Finite.exists_min f
      exact ⟨f β₀, hf β₀, hβ₀⟩
  have hmax : ∀ f : B → ℝ, ∃ M, 0 ≤ M ∧ ∀ β, f β ≤ M := by
    intro f
    rcases isEmpty_or_nonempty B with h | h
    · exact ⟨0, le_rfl, fun β => isEmptyElim β⟩
    · obtain ⟨β₀, hβ₀⟩ := Finite.exists_max f
      exact ⟨max (f β₀) 0, le_max_right _ _, fun β => (hβ₀ β).trans (le_max_left _ _)⟩
  -- the signs and the sizes of the horizontal velocities
  set a : B → ℝ := fun β => deriv (γ (κ β)) (τ β) 0 with ha
  set ς : B → ℝ := fun β => if 0 < a β then 1 else -1 with hς
  have hς1 : ∀ β, ς β = 1 ∨ ς β = -1 := fun β => by
    by_cases h : 0 < a β <;> simp [hς, h]
  have hςa : ∀ β, ς β * a β = |a β| := by
    intro β
    by_cases h : 0 < a β
    · simp [hς, h, abs_of_pos h]
    · have h' : a β < 0 := lt_of_le_of_ne (not_lt.1 h) (hv β)
      simp [hς, h, abs_of_neg h']
  have hςabs : ∀ β (y : ℝ), |ς β * y| = |y| := fun β y => by
    rcases hς1 β with h | h <;> rw [h] <;> simp
  obtain ⟨m, hm, hma⟩ := hmin (fun β => |a β| / 2) fun β => by
    have := abs_pos.2 (hv β)
    positivity
  -- boxes on which the horizontal velocities keep their signs
  have hbox : ∀ β, ∃ w > 0, ∀ t, |t - τ β| ≤ w → m ≤ ς β * deriv (γ (κ β)) t 0 := by
    intro β
    have hc0 : Continuous fun t => deriv (γ (κ β)) t 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (hcont' (κ β))
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1 (hc0.continuousAt (x := τ β)) (|a β| / 2)
      (by have := abs_pos.2 (hv β); positivity)
    refine ⟨ν / 2, by positivity, fun t ht => ?_⟩
    have h1 := hν' (x := t) (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at h1
    have h2 : ς β * deriv (γ (κ β)) t 0 = |a β| + ς β * (deriv (γ (κ β)) t 0 - a β) := by
      rw [← hςa β]
      ring
    have h3 := neg_abs_le (ς β * (deriv (γ (κ β)) t 0 - a β))
    rw [hςabs] at h3
    have h4 : |a β| / 2 ≥ m := hma β
    linarith
  choose wβ hwβ hwβ' using hbox
  obtain ⟨w₁, hw₁, hw₁le⟩ := hmin wβ hwβ
  set w := min w₀ w₁ with hw
  have hwpos : 0 < w := lt_min hw₀ hw₁
  have hvel : ∀ β t, |t - τ β| ≤ w → m ≤ ς β * deriv (γ (κ β)) t 0 := fun β t ht =>
    hwβ' β t (ht.trans ((min_le_right _ _).trans (hw₁le β)))
  -- a bound for the velocities on the boxes
  have hbd : ∀ β, ∃ S, ∀ t ∈ Icc (τ β - w) (τ β + w), ‖deriv (γ (κ β)) t‖ ≤ S := fun β =>
    isCompact_Icc.exists_bound_of_continuousOn (hcont' (κ β)).continuousOn
  choose Sβ hSβ using hbd
  obtain ⟨S, hS0, hS⟩ := hmax Sβ
  have hS1 : 0 < S + 1 := by linarith
  -- the radius within which only the boxes are seen
  obtain ⟨R₁, hR₁, hloc⟩ := exists_pos_forall_mem_closedBall_near hcont hper x κ τ hx hwpos
  set r₂ := min r₀ (R₁ / 3) with hr₂
  have hr₂pos : 0 < r₂ := lt_min hr₀ (by positivity)
  set c := r₂ * m / (8 * (S + 1)) with hc
  have hcpos : 0 < c := by positivity
  set r₁ := min (min r₀ (R₁ / 3)) (min (m * w / 8) c) with hr₁
  have hr₁pos : 0 < r₁ := lt_min (lt_min hr₀ (by positivity)) (lt_min (by positivity) hcpos)
  set ε := min (min (m / 2) (m * w / 4)) (min (min (R₁ / 3) 1) (min c (r₂ / 4))) with hε
  have hεpos : 0 < ε := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) one_pos) (lt_min hcpos (by positivity)))
  have e1 : ε ≤ m / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ m * w / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ R₁ / 3 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have e4 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have e5 : ε ≤ c := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e6 : ε ≤ r₂ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have f1 : r₁ ≤ R₁ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have f2 : r₁ ≤ m * w / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have f3 : r₁ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have g1 : r₂ ≤ R₁ / 3 := min_le_right _ _
  refine ⟨ς, w, r₁, r₂, ε, hς1, fun β => ?_, hwpos, min_le_left _ _, hr₁pos,
    (min_le_left _ _).trans (min_le_left _ _), hr₂pos, min_le_left _ _, hεpos,
    fun Q hQ hclose => ⟨?_, fun β => ?_⟩⟩
  · have h1 := hςa β
    simp only [ha] at h1
    rw [h1]
    exact abs_pos.2 (hv β)
  · -- only the boxes are mapped into the window
    intro l u h0 h1
    have h2 : dist (Q l u) x ≤ r₁ + r₂ := by
      rw [dist_eq_norm]
      refine (norm_le_abs_add_abs _).trans ?_
      simp only [PiLp.sub_apply]
      linarith
    have h3 : γ l u ∈ Metric.closedBall x R₁ := by
      rw [Metric.mem_closedBall]
      have h4 := (hclose l u).1
      rw [dist_comm] at h4
      have h5 : dist (γ l u) x ≤ dist (γ l u) (Q l u) + dist (Q l u) x := dist_triangle _ _ _
      linarith
    obtain ⟨β, hβ, k, hk⟩ := hloc l u h3
    refine ⟨β, hβ.symm, k, ?_⟩
    rw [abs_lt] at hk
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  · -- the branch `β`
    set P := Q (κ β) with hP
    have hPd : Differentiable ℝ P := hQ (κ β)
    have hcl := hclose (κ β)
    have hspeed : ∀ t ∈ Icc (τ β - w) (τ β + w), m / 2 ≤ ς β * deriv P t 0 := by
      intro t ht
      have h1 := hvel β t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
      have h2 : |deriv P t 0 - deriv (γ (κ β)) t 0| ≤ ε := by
        have h := abs_apply_le_norm (deriv P t - deriv (γ (κ β)) t) 0
        rw [← dist_eq_norm, PiLp.sub_apply] at h
        exact h.trans (hcl t).2
      have h3 : ς β * deriv P t 0 = ς β * deriv (γ (κ β)) t 0 +
          ς β * (deriv P t 0 - deriv (γ (κ β)) t 0) := by ring
      have h4 := neg_abs_le (ς β * (deriv P t 0 - deriv (γ (κ β)) t 0))
      rw [hςabs] at h4
      linarith
    -- the first coordinate, in the direction of the branch
    set φ : ℝ → ℝ := fun t => ς β * (P t 0 - x 0) with hφ
    have hφd : ∀ t, HasDerivAt φ (ς β * deriv P t 0) t := fun t =>
      ((hasDerivAt_apply (hPd t) 0).sub_const (x 0)).const_mul (ς β)
    have hφabs : ∀ t, |φ t| = |P t 0 - x 0| := fun t => hςabs β _
    have hPτ : dist (P (τ β)) x ≤ ε := by
      have h := (hcl (τ β)).1
      rwa [hτ β] at h
    have hφ0 : |φ (τ β)| ≤ ε := by
      rw [hφabs]
      have h := abs_apply_le_norm (P (τ β) - x) 0
      rw [← dist_eq_norm, PiLp.sub_apply] at h
      exact h.trans hPτ
    have hmono : ∀ s t, s ∈ Icc (τ β - w) (τ β + w) → t ∈ Icc (τ β - w) (τ β + w) → s ≤ t →
        m / 2 * (t - s) ≤ φ t - φ s := by
      intro s t hs ht hst
      refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (τ β - w) (τ β + w))
        (fun u _ => (hφd u).continuousAt.continuousWithinAt)
        (fun u _ => (hφd u).differentiableAt.differentiableWithinAt) (fun u hu => ?_) s hs t ht
        hst
      rw [(hφd u).deriv]
      exact hspeed u (interior_subset hu)
    have hτmem : τ β ∈ Icc (τ β - w) (τ β + w) := ⟨by linarith, by linarith⟩
    have hlmem : τ β - w ∈ Icc (τ β - w) (τ β + w) := ⟨le_rfl, by linarith⟩
    have hrmem : τ β + w ∈ Icc (τ β - w) (τ β + w) := ⟨by linarith, le_rfl⟩
    have hmw : 0 < m * w := by positivity
    refine ⟨fun t ht => lt_of_lt_of_le (by positivity) (hspeed t ht), ?_, ?_, fun t ht h0 => ?_⟩
    · have h1 := hmono (τ β - w) (τ β) hlmem hτmem (by linarith)
      have h2 := (abs_le.1 hφ0).2
      change φ (τ β - w) < -r₁
      nlinarith
    · have h1 := hmono (τ β) (τ β + w) hτmem hrmem (by linarith)
      have h2 := (abs_le.1 hφ0).1
      change r₁ < φ (τ β + w)
      nlinarith
    · -- inside the range of the window the second coordinate is small
      have h1 : |φ t| ≤ r₁ := by rw [hφabs]; exact h0
      have h2 : m / 2 * |t - τ β| ≤ r₁ + ε := by
        rcases le_total t (τ β) with h | h
        · have h3 := hmono t (τ β) ht hτmem h
          rw [abs_of_nonpos (by linarith)]
          have a1 := (abs_le.1 h1).1
          have a2 := (abs_le.1 hφ0).2
          linarith
        · have h3 := hmono (τ β) t hτmem ht h
          rw [abs_of_nonneg (by linarith)]
          have a1 := (abs_le.1 h1).2
          have a2 := (abs_le.1 hφ0).1
          linarith
      have h3 : ‖P t - P (τ β)‖ ≤ (S + 1) * ‖t - τ β‖ := by
        refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (τ β - w) (τ β + w))
          (fun u _ => hPd u) (fun u hu => ?_) (convex_Icc _ _) hτmem ht
        have b1 := (hcl u).2
        rw [dist_eq_norm] at b1
        have b2 : ‖deriv P u‖ ≤ ‖deriv (γ (κ β)) u‖ + ‖deriv P u - deriv (γ (κ β)) u‖ := by
          have := norm_add_le (deriv (γ (κ β)) u) (deriv P u - deriv (γ (κ β)) u)
          rwa [add_sub_cancel] at this
        have b3 := hSβ β u hu
        have b4 := hS β
        linarith
      rw [Real.norm_eq_abs] at h3
      have h4 : |P t 1 - x 1| ≤ ‖P t - P (τ β)‖ + ε := by
        have c1 := abs_apply_le_norm (P t - P (τ β)) 1
        have c2 := abs_apply_le_norm (P (τ β) - x) 1
        rw [← dist_eq_norm] at c2
        rw [PiLp.sub_apply] at c1 c2
        have c3 : P t 1 - x 1 = (P t 1 - P (τ β) 1) + (P (τ β) 1 - x 1) := by ring
        rw [c3]
        exact (abs_add_le _ _).trans (add_le_add c1 (c2.trans hPτ))
      have h5 : (S + 1) * |t - τ β| ≤ r₂ / 2 := by
        have h6 : m / 2 * |t - τ β| ≤ 2 * c := by linarith
        have h7 : |t - τ β| ≤ r₂ / (2 * (S + 1)) := by
          rw [le_div_iff₀ (by positivity)]
          have h8 : c * (8 * (S + 1)) = r₂ * m := by
            rw [hc]
            field_simp
          have h9 : m * (|t - τ β| * (2 * (S + 1))) ≤ m * r₂ := by nlinarith
          exact le_of_mul_le_mul_left h9 hm
        calc (S + 1) * |t - τ β| ≤ (S + 1) * (r₂ / (2 * (S + 1))) :=
              mul_le_mul_of_nonneg_left h7 hS1.le
          _ = r₂ / 2 := by field_simp
      linarith

/-- **A branch with nowhere vertical velocity is a graph.**  Let `P` be a smooth plane curve
whose first coordinate is strictly monotone on `[a, b]`, in the direction `ς`, with nowhere
vanishing derivative, and runs from the left of `x₀ - r₁` to the right of `x₀ + r₁` (from the
right to the left if `ς = -1`).  Then there are a smooth function `f` on the line and `r' > r₁`
such that the points of the arc whose first coordinate is within `r'` of `x₀` lie on the graph
of `f`, and every first coordinate within `r₁` of `x₀` is taken at a parameter strictly between
`a` and `b`. -/
theorem exists_graph_of_deriv_ne_zero {P : ℝ → EuclideanSpace ℝ (Fin 2)} (hP : ContDiff ℝ ∞ P)
    {a b ς x₀ r₁ : ℝ} (hab : a < b) (hς : ς = 1 ∨ ς = -1)
    (hder : ∀ t ∈ Icc a b, 0 < ς * deriv P t 0)
    (hleft : ς * (P a 0 - x₀) < -r₁) (hright : r₁ < ς * (P b 0 - x₀)) :
    ∃ (f : ℝ → ℝ) (r' : ℝ), ContDiff ℝ ∞ f ∧ r₁ < r' ∧
      (∀ t ∈ Icc a b, |P t 0 - x₀| < r' → P t 1 = f (P t 0)) ∧
      ∀ ξ, |ξ - x₀| ≤ r₁ → ∃ t ∈ Ioo a b, P t 0 = ξ := by
  have hς0 : ς ≠ 0 := by rcases hς with h | h <;> rw [h] <;> norm_num
  have hςabs : ∀ y : ℝ, |ς * y| = |y| := fun y => by
    rcases hς with h | h <;> rw [h] <;> simp
  have hPd : Differentiable ℝ P := hP.differentiable (by simp)
  -- the first coordinate in the direction of the arc
  set ψ : ℝ → ℝ := fun t => ς * (P t 0 - x₀) with hψ
  have hψc : ContDiff ℝ ∞ ψ :=
    contDiff_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hP).sub contDiff_const)
  have hψd : ∀ t, HasDerivAt ψ (ς * deriv P t 0) t := fun t =>
    ((hasDerivAt_apply (hPd t) 0).sub_const x₀).const_mul ς
  have hmono : StrictMonoOn ψ (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hψc.continuous.continuousOn fun t ht => by
      rw [(hψd t).deriv]
      exact hder t (interior_subset ht)
  have hinj : InjOn ψ (Icc a b) := hmono.injOn
  have hamem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbmem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  -- the inverse on the arc
  set Θ : ℝ → ℝ := Function.invFunOn ψ (Icc a b) with hΘ
  have hΘl : ∀ t ∈ Icc a b, Θ (ψ t) = t := fun t ht => hinj.leftInvOn_invFunOn ht
  have hΘmem : ∀ η, (∃ t ∈ Icc a b, ψ t = η) → Θ η ∈ Icc a b ∧ ψ (Θ η) = η := fun η h =>
    ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hivt : ∀ η ∈ Icc (ψ a) (ψ b), ∃ t ∈ Icc a b, ψ t = η := fun η hη =>
    intermediate_value_Icc hab.le hψc.continuous.continuousOn hη
  have hΘsm : ∀ η ∈ Ioo (ψ a) (ψ b), ContDiffAt ℝ ∞ Θ η := by
    intro η hη
    obtain ⟨ht₀, hψt₀⟩ := hΘmem η (hivt η ⟨hη.1.le, hη.2.le⟩)
    set t₀ := Θ η with ht₀def
    have ht₀' : t₀ ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne ht₀.1 fun h => ?_, lt_of_le_of_ne ht₀.2 fun h => ?_⟩
      · rw [← h] at hψt₀
        exact hη.1.ne hψt₀
      · rw [h] at hψt₀
        exact hη.2.ne' hψt₀
    have hd' : ς * deriv P t₀ 0 ≠ 0 := (hder t₀ ht₀).ne'
    have hf : ContDiffAt ℝ ∞ ψ t₀ := hψc.contDiffAt
    have hf' : HasFDerivAt ψ
        ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (ς * deriv P t₀ 0) hd') : ℝ ≃L[ℝ] ℝ) :
          ℝ →L[ℝ] ℝ) t₀ := (hψd t₀).hasFDerivAt_equiv hd'
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have h1 : ContDiffAt ℝ ∞ (ContDiffAt.localInverse hf hf' hn) (ψ t₀) :=
      ContDiffAt.to_localInverse hf hf' hn
    have h2 : ∀ᶠ y in 𝓝 (ψ t₀), ψ (ContDiffAt.localInverse hf hf' hn y) = y :=
      (ContDiffAt.hasStrictFDerivAt' hf hf' hn).eventually_right_inverse
    have h3 : ∀ᶠ y in 𝓝 (ψ t₀), ContDiffAt.localInverse hf hf' hn y ∈ Ioo a b := by
      refine h1.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
      rw [ContDiffAt.localInverse_apply_image hf hf' hn]
      exact ht₀'
    rw [hψt₀] at h1 h2 h3
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [h2, h3] with y hy hy'
    have hy'' : ContDiffAt.localInverse hf hf' hn y ∈ Icc a b := ⟨hy'.1.le, hy'.2.le⟩
    obtain ⟨h4, h5⟩ := hΘmem y ⟨_, hy'', hy⟩
    exact hinj h4 hy'' (h5.trans hy.symm)
  -- the cut-off
  set R₀ : ℝ := min (-ψ a) (ψ b) with hR₀
  have hR₀r : r₁ < R₀ := lt_min (by linarith) hright
  set r' : ℝ := (r₁ + R₀) / 2 with hr'
  set R : ℝ := (r' + R₀) / 2 with hR
  have hr'R : r' < R := by rw [hR, hr']; linarith
  have hRR₀ : R < R₀ := by rw [hR, hr']; linarith
  have hRa : ψ a < -R := by linarith [min_le_left (-ψ a) (ψ b)]
  have hRb : R < ψ b := lt_of_lt_of_le hRR₀ (min_le_right _ _)
  set χ : ℝ → ℝ := fun η =>
    Real.smoothTransition ((η + R) / (R - r')) * Real.smoothTransition ((R - η) / (R - r'))
    with hχ
  have hχc : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hχ1 : ∀ η, |η| ≤ r' → χ η = 1 := by
    intro η hη
    have h1 := abs_le.1 hη
    have hpos : 0 < R - r' := by linarith
    simp only [hχ]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
    · rw [le_div_iff₀ hpos]
      linarith [h1.2]
    · rw [le_div_iff₀ hpos]
      linarith [h1.1]
  have hχ0 : ∀ η, (η ≤ -R ∨ R ≤ η) → χ η = 0 := by
    intro η hη
    have hpos : 0 < R - r' := by linarith
    simp only [hχ]
    rcases hη with h | h
    · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    · rw [Real.smoothTransition.zero_of_nonpos (x := (R - η) / (R - r')), mul_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  set F : ℝ → ℝ := fun η => χ η * P (Θ η) 1 with hF
  have hFc : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro η
    by_cases hη : η ∈ Ioo (ψ a) (ψ b)
    · have h1 : ContDiffAt ℝ ∞ (fun η => P (Θ η) 1) η :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hP).contDiffAt.comp η
          (hΘsm η hη)
      exact hχc.contDiffAt.mul h1
    · have h0 : F =ᶠ[𝓝 η] fun _ => 0 := by
        rcases lt_or_ge (ψ a) η with h | h
        · have h' : ψ b ≤ η := by
            by_contra hlt
            exact hη ⟨h, not_le.1 hlt⟩
          filter_upwards [lt_mem_nhds (lt_of_lt_of_le hRb h')] with y hy
          simp only [hF]
          rw [hχ0 y (Or.inr hy.le), zero_mul]
        · filter_upwards [gt_mem_nhds (lt_of_le_of_lt h hRa)] with y hy
          simp only [hF]
          rw [hχ0 y (Or.inl hy.le), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  refine ⟨fun ξ => F (ς * (ξ - x₀)), r', hFc.comp (by fun_prop), by rw [hr']; linarith,
    fun t ht h0 => ?_, fun ξ hξ => ?_⟩
  · have h1 : |ψ t| ≤ r' := by
      simp only [hψ]
      rw [hςabs]
      exact h0.le
    change P t 1 = χ (ψ t) * P (Θ (ψ t)) 1
    rw [hχ1 _ h1, hΘl t ht, one_mul]
  · have h1 : |ς * (ξ - x₀)| ≤ r₁ := by rw [hςabs]; exact hξ
    have h2 := abs_le.1 h1
    have h3 : ψ a < ς * (ξ - x₀) := by
      change ς * (P a 0 - x₀) < ς * (ξ - x₀)
      linarith [h2.1]
    have h4 : ς * (ξ - x₀) < ψ b := by
      change ς * (ξ - x₀) < ς * (P b 0 - x₀)
      linarith [h2.2]
    obtain ⟨t, ht, hψt⟩ := hivt _ ⟨h3.le, h4.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩, ?_⟩
    · rw [← h] at hψt
      exact h3.ne hψt
    · rw [h] at hψt
      exact h4.ne' hψt
    · have h5 : ς * (P t 0 - x₀) = ς * (ξ - x₀) := hψt
      have h6 := mul_left_cancel₀ hς0 h5
      linarith

end Diagram
