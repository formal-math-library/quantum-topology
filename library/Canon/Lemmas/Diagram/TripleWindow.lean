/-
The picture of a family of closed plane curves in a window about a triple point.
-/
import Canon.Lemmas.Diagram.TangencyWindow

/-!
# The window picture at a triple point

Let a jointly smooth family of systems of closed plane curves have, at one time `c`, three
branches through one point, with pairwise different slopes, none of them vertical.  In a small
window about the point every system which is close to that of the time `c`, together with its
velocities, is the union of three graphs over the first coordinate, whose slopes are ordered as
the slopes of the three branches and which cross pairwise exactly once, near the middle of the
window.  This holds for the systems of the times near `c` and for the hybrid systems which are
read at one time away from the point and at another time near it.

## Main definitions

* `Diagram.IsGraphWindow`: a system of plane curves meets a window in graphs of functions of the
  first coordinate, one for each of finitely many parameter boxes.

## Main results

* `Diagram.exists_window_graphs_slope`: near a point through which finitely many branches pass,
  none of them vertical, nearby systems meet a small window in graphs whose slopes are close to
  the slopes of the branches.
* `Diagram.exists_triple_window`: the window picture of three branches with different slopes, for
  the systems of nearby times and the hybrid systems.
-/

open Set Filter Topology
open scoped ContDiff

namespace Diagram

variable {n : ℕ}

/-- The system `Z` of plane curves meets the window `|z 0 - x 0| ≤ ℓ`, `|z 1 - x 1| ≤ h` about
the point `x` in **graphs**: only parameter points of the boxes of half-width `w` about the
parameters `τ β` of the curves `κ β` are mapped into the window; along each box the first
coordinate is strictly monotone, in the direction of the sign `ς β`; the points of a box whose
first coordinate is in the range of the window lie on the graph of the smooth function `f β`,
whose slope there is the slope of the velocity; every first coordinate of the window is taken
at a parameter strictly inside each box; and the graphs over the window lie strictly inside its
range of heights. -/
structure IsGraphWindow {B : Type*} (Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (κ : B → Fin n) (τ : B → ℝ) (w ℓ h : ℝ) (ς : B → ℝ)
    (f : B → ℝ → ℝ) : Prop where
  /-- Only the boxes are mapped into the window. -/
  only : ∀ l t, |Z l t 0 - x 0| ≤ ℓ → |Z l t 1 - x 1| ≤ h →
    ∃ β, PlaneDiagram.OnArc (κ β) (τ β - w) (τ β + w) l t
  /-- The first coordinate is strictly monotone along each box. -/
  deriv_pos : ∀ β, ∀ t ∈ Icc (τ β - w) (τ β + w), 0 < ς β * deriv (Z (κ β)) t 0
  /-- The functions are smooth. -/
  contDiff : ∀ β, ContDiff ℝ ∞ (f β)
  /-- Over the window each box is mapped to the graph of its function. -/
  eq_graph : ∀ β, ∀ t ∈ Icc (τ β - w) (τ β + w), |Z (κ β) t 0 - x 0| ≤ ℓ →
    Z (κ β) t 1 = f β (Z (κ β) t 0)
  /-- The slope of the graph is the slope of the velocity. -/
  deriv_eq : ∀ β, ∀ t ∈ Icc (τ β - w) (τ β + w), |Z (κ β) t 0 - x 0| ≤ ℓ →
    deriv (Z (κ β)) t 1 = deriv (f β) (Z (κ β) t 0) * deriv (Z (κ β)) t 0
  /-- Every first coordinate of the window is taken strictly inside each box. -/
  exists_eq : ∀ β ξ, |ξ - x 0| ≤ ℓ → ∃ t ∈ Ioo (τ β - w) (τ β + w), Z (κ β) t 0 = ξ
  /-- The graphs over the window lie strictly inside its range of heights. -/
  abs_lt : ∀ β ξ, |ξ - x 0| ≤ ℓ → |f β ξ - x 1| < h

/-- **Nearby curves are graphs with nearby slopes in a small window.**  Let `γ` be a system of
closed plane curves of class `C¹` and let the parameter points `(κ β, τ β)`, for `β` in a finite
set, be the only ones with image `x`, none of them with vertical velocity.  For every `μ > 0`
there are a parameter half-width `w`, a window `|z 0 - x 0| ≤ r₁`, `|z 1 - x 1| ≤ r₂` about `x`,
all as small as we please, and a bound `ε > 0` such that every system `Q` of smooth curves which
is `ε`-close to `γ` together with its velocities meets the window in graphs of functions `f β`,
one for each box of half-width `w` about a `τ β`; the slopes of the graph of `f β` over the
window are within `μ` of the slope of the velocity of `γ` at `τ β`, and over the first
coordinate of `x` the graph is within `μ * r₁` of `x`. -/
theorem exists_window_graphs_slope {B : Type*} [Finite B]
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ l, ContDiff ℝ 1 (γ l)) (hper : ∀ l, Function.Periodic (γ l) (2 * Real.pi))
    {x : EuclideanSpace ℝ (Fin 2)} {κ : B → Fin n} {τ : B → ℝ} (hτ : ∀ β, γ (κ β) (τ β) = x)
    (hx : ∀ l t, γ l t = x → ∃ β, SameParam (κ β) l (τ β) t)
    (hv : ∀ β, deriv (γ (κ β)) (τ β) 0 ≠ 0) {w₀ r₀ μ : ℝ} (hw₀ : 0 < w₀) (hr₀ : 0 < r₀)
    (hμ : 0 < μ) :
    ∃ (ς : B → ℝ) (w r₁ r₂ ε : ℝ), (∀ β, ς β = 1 ∨ ς β = -1) ∧ 0 < w ∧ w ≤ w₀ ∧ 0 < r₁ ∧
      r₁ ≤ r₀ ∧ 0 < r₂ ∧ r₂ ≤ r₀ ∧ 0 < ε ∧
      ∀ Q : Fin n → ℝ → EuclideanSpace ℝ (Fin 2), (∀ l, ContDiff ℝ ∞ (Q l)) →
        (∀ l t, dist (Q l t) (γ l t) ≤ ε ∧ dist (deriv (Q l) t) (deriv (γ l) t) ≤ ε) →
        ∃ f : B → ℝ → ℝ, IsGraphWindow Q x κ τ w r₁ r₂ ς f ∧
          ∀ β, (∀ ξ, |ξ - x 0| ≤ r₁ → |deriv (f β) ξ -
              deriv (γ (κ β)) (τ β) 1 / deriv (γ (κ β)) (τ β) 0| < μ) ∧
            |f β (x 0) - x 1| ≤ μ * r₁ := by
  classical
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
  have hcoord : ∀ (z z' : EuclideanSpace ℝ (Fin 2)) (k : Fin 2), |z k - z' k| ≤ dist z z' := by
    intro z z' k
    rw [dist_eq_norm]
    exact abs_apply_le_norm (z - z') k
  set v : B → EuclideanSpace ℝ (Fin 2) := fun β => deriv (γ (κ β)) (τ β) with hvdef
  set m : B → ℝ := fun β => v β 1 / v β 0 with hmdef
  -- velocities near those of the branches have slopes near those of the branches
  have h1 : ∀ β, ∃ η > 0, ∀ u : EuclideanSpace ℝ (Fin 2), dist u (v β) < η →
      |u 1 / u 0 - m β| < μ := by
    intro β
    have hc : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 2) => u 1 / u 0) (v β) := by
      have h0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u 1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      exact h1.continuousAt.div h0.continuousAt (hv β)
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hc μ hμ
    exact ⟨η, hη, fun u hu => by
      have h2 := hη' hu
      rwa [Real.dist_eq] at h2⟩
  choose η₁ hη₁ hη₁' using h1
  obtain ⟨η, hη, hηle⟩ := hmin (fun β => η₁ β / 2) fun β => by
    have := hη₁ β
    positivity
  -- boxes on which the velocities stay near those of the branches
  have h2 : ∀ β, ∃ w > 0, ∀ t, |t - τ β| ≤ w → dist (deriv (γ (κ β)) t) (v β) < η := by
    intro β
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
      ((hcont' (κ β)).continuousAt (x := τ β)) η hη
    exact ⟨ν / 2, by positivity, fun t ht => hν' (by rw [Real.dist_eq]; linarith)⟩
  choose w₁ hw₁ hw₁' using h2
  obtain ⟨wm, hwm, hwmle⟩ := hmin w₁ hw₁
  obtain ⟨S, hS0, hS⟩ := hmax fun β => |m β|
  -- the window
  obtain ⟨ς, w, r₁, r₂, εW, hς, -, hw, hwle, hr₁, hr₁le, hr₂, hr₂le, hεW, hW⟩ :=
    exists_window_graphs hγ hper hτ hx hv (lt_min hw₀ hwm) hr₀
  have hSμ : 0 < S + μ + 1 := by linarith
  set ε := min (min εW η) (min r₁ (μ * r₁ / (S + μ + 1))) with hεdef
  have hε : 0 < ε := lt_min (lt_min hεW hη) (lt_min hr₁ (by positivity))
  have hεεW : ε ≤ εW := (min_le_left _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hεr₁ : ε ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hεμ : (S + μ + 1) * ε ≤ μ * r₁ := by
    have h3 : ε ≤ μ * r₁ / (S + μ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hSμ] at h3
    linarith
  have hςabs : ∀ β (y : ℝ), |ς β * y| = |y| := fun β y => by
    rcases hς β with h | h <;> rw [h] <;> simp
  refine ⟨ς, w, r₁, r₂, ε, hς, hw, hwle.trans (min_le_left _ _), hr₁, hr₁le, hr₂, hr₂le, hε,
    fun Q hQ hQc => ?_⟩
  have hQd : ∀ l, Differentiable ℝ (Q l) := fun l => (hQ l).differentiable (by simp)
  obtain ⟨honly, hβ⟩ := hW Q hQd fun l t => ⟨(hQc l t).1.trans hεεW, (hQc l t).2.trans hεεW⟩
  -- the graphs
  have hgr : ∀ β, ∃ (f : ℝ → ℝ) (r' : ℝ), ContDiff ℝ ∞ f ∧ r₁ < r' ∧
      (∀ t ∈ Icc (τ β - w) (τ β + w), |Q (κ β) t 0 - x 0| < r' →
        Q (κ β) t 1 = f (Q (κ β) t 0)) ∧
      ∀ ξ, |ξ - x 0| ≤ r₁ → ∃ t ∈ Ioo (τ β - w) (τ β + w), Q (κ β) t 0 = ξ := fun β =>
    exists_graph_of_deriv_ne_zero (hQ (κ β)) (by linarith) (hς β) (hβ β).1 (hβ β).2.1
      (hβ β).2.2.1
  choose f r' hf hr' hfg hfon using hgr
  have hfd : ∀ β, Differentiable ℝ (f β) := fun β => (hf β).differentiable (by simp)
  -- the slope of a graph is the slope of the velocity
  have hder : ∀ β, ∀ t ∈ Icc (τ β - w) (τ β + w), |Q (κ β) t 0 - x 0| ≤ r₁ →
      deriv (Q (κ β)) t 1 = deriv (f β) (Q (κ β) t 0) * deriv (Q (κ β)) t 0 := by
    intro β t ht htx
    have hta : t ≠ τ β - w := by
      rintro rfl
      have h3 := (hβ β).2.1
      have h4 := hςabs β (Q (κ β) (τ β - w) 0 - x 0)
      have h5 := neg_abs_le (ς β * (Q (κ β) (τ β - w) 0 - x 0))
      linarith
    have htb : t ≠ τ β + w := by
      rintro rfl
      have h3 := (hβ β).2.2.1
      have h4 := hςabs β (Q (κ β) (τ β + w) 0 - x 0)
      have h5 := le_abs_self (ς β * (Q (κ β) (τ β + w) 0 - x 0))
      linarith
    have hto : t ∈ Ioo (τ β - w) (τ β + w) :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
    have hc0 : Continuous fun s => |Q (κ β) s 0 - x 0| :=
      continuous_abs.comp ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (hQ (κ β)).continuous)).sub continuous_const)
    have hev : (fun s => Q (κ β) s 1) =ᶠ[𝓝 t] fun s => f β (Q (κ β) s 0) := by
      have h3 : ∀ᶠ s in 𝓝 t, s ∈ Ioo (τ β - w) (τ β + w) := isOpen_Ioo.mem_nhds hto
      have h4 : ∀ᶠ s in 𝓝 t, |Q (κ β) s 0 - x 0| < r' β :=
        hc0.continuousAt.eventually_lt continuousAt_const (htx.trans_lt (hr' β))
      filter_upwards [h3, h4] with s hs1 hs2 using hfg β s (Ioo_subset_Icc_self hs1) hs2
    have hd1 : HasDerivAt (fun s => Q (κ β) s 1) (deriv (Q (κ β)) t 1) t :=
      hasDerivAt_apply (hQd (κ β) t) 1
    have hd0 : HasDerivAt (fun s => Q (κ β) s 0) (deriv (Q (κ β)) t 0) t :=
      hasDerivAt_apply (hQd (κ β) t) 0
    have hcomp : HasDerivAt (fun s => f β (Q (κ β) s 0))
        (deriv (f β) (Q (κ β) t 0) * deriv (Q (κ β)) t 0) t :=
      (hfd β _).hasDerivAt.comp t hd0
    exact hd1.unique (hcomp.congr_of_eventuallyEq hev)
  -- the slopes of the graphs
  have hslope : ∀ β ξ, |ξ - x 0| ≤ r₁ → |deriv (f β) ξ - m β| < μ := by
    intro β ξ hξ
    obtain ⟨t, ht, rfl⟩ := hfon β ξ hξ
    have ht' : t ∈ Icc (τ β - w) (τ β + w) := Ioo_subset_Icc_self ht
    have h3 := hder β t ht' hξ
    have h4 : deriv (Q (κ β)) t 0 ≠ 0 := by
      intro h0
      have h5 := (hβ β).1 t ht'
      rw [h0, mul_zero] at h5
      exact lt_irrefl _ h5
    have h5 : deriv (f β) (Q (κ β) t 0) = deriv (Q (κ β)) t 1 / deriv (Q (κ β)) t 0 := by
      rw [h3, mul_div_cancel_right₀ _ h4]
    rw [h5]
    refine hη₁' β _ ?_
    have h6 : |t - τ β| ≤ w₁ β := by
      have h7 : w ≤ w₁ β := hwle.trans ((min_le_right _ _).trans (hwmle β))
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have h7 := hw₁' β t h6
    have h8 := dist_triangle (deriv (Q (κ β)) t) (deriv (γ (κ β)) t) (v β)
    have h9 := hηle β
    have h10 := (hQc (κ β) t).2
    linarith
  refine ⟨f, ⟨honly, fun β => (hβ β).1, hf, fun β t ht htx => hfg β t ht (htx.trans_lt (hr' β)),
    hder, hfon, fun β ξ hξ => ?_⟩, fun β => ⟨hslope β, ?_⟩⟩
  · obtain ⟨t, ht, rfl⟩ := hfon β ξ hξ
    rw [← hfg β t (Ioo_subset_Icc_self ht) (hξ.trans_lt (hr' β))]
    exact (hβ β).2.2.2 t (Ioo_subset_Icc_self ht) hξ
  · -- the graph over the first coordinate of `x`
    have hτmem : τ β ∈ Icc (τ β - w) (τ β + w) := ⟨by linarith, by linarith⟩
    have h3 : dist (Q (κ β) (τ β)) x ≤ ε := by
      have h4 := (hQc (κ β) (τ β)).1
      rwa [hτ β] at h4
    have h4 : |Q (κ β) (τ β) 0 - x 0| ≤ ε := (hcoord _ _ 0).trans h3
    have h5 : |Q (κ β) (τ β) 1 - x 1| ≤ ε := (hcoord _ _ 1).trans h3
    have h6 : Q (κ β) (τ β) 1 = f β (Q (κ β) (τ β) 0) :=
      hfg β (τ β) hτmem ((h4.trans hεr₁).trans_lt (hr' β))
    have hconv : Convex ℝ (Icc (x 0 - r₁) (x 0 + r₁)) := convex_Icc _ _
    have hmemI : ∀ ξ, ξ ∈ Icc (x 0 - r₁) (x 0 + r₁) ↔ |ξ - x 0| ≤ r₁ := fun ξ => by
      rw [abs_le, mem_Icc]
      constructor <;> rintro ⟨h7, h8⟩ <;> constructor <;> linarith
    have h7 : ‖f β (x 0) - f β (Q (κ β) (τ β) 0)‖ ≤
        (S + μ) * ‖x 0 - Q (κ β) (τ β) 0‖ := by
      refine hconv.norm_image_sub_le_of_norm_deriv_le (fun ξ _ => hfd β ξ) (fun ξ hξ => ?_)
        ((hmemI _).2 (h4.trans hεr₁)) ((hmemI _).2 (by simpa using hr₁.le))
      have h8 := hslope β ξ ((hmemI ξ).1 hξ)
      have h9 := hS β
      rw [Real.norm_eq_abs]
      have h10 : |deriv (f β) ξ| ≤ |deriv (f β) ξ - m β| + |m β| := by
        have h11 : deriv (f β) ξ = (deriv (f β) ξ - m β) + m β := by ring
        conv_lhs => rw [h11]
        exact abs_add_le _ _
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (x 0)] at h7
    have h8 : |f β (x 0) - x 1| ≤ |f β (x 0) - f β (Q (κ β) (τ β) 0)| +
        |Q (κ β) (τ β) 1 - x 1| := by
      have h9 : f β (x 0) - x 1 = (f β (x 0) - f β (Q (κ β) (τ β) 0)) +
          (Q (κ β) (τ β) 1 - x 1) := by
        rw [h6]
        ring
      rw [h9]
      exact abs_add_le _ _
    have h9 : (S + μ) * |Q (κ β) (τ β) 0 - x 0| ≤ (S + μ) * ε :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    linarith

/-- **The window picture of a triple point.**  Let `K` be a jointly smooth family of systems of
closed plane curves such that at the time `c` the three parameter points `(κ β, τ β)` are the
only ones with image `x`, with velocities which are not vertical and whose slopes increase with
`β`.  Then there are parameter boxes of half-width `w` about the `τ β`, pairwise disjoint, a
window about `x` and a radius `ρ`, all as small as we please, such that for every slope
function `σ` which vanishes where the curves of the time `c` are not within `ρ` of `x`, and all
times `a'`, `b'` close enough to `c`: the slope function vanishes outside the three boxes; the
system of the time `a'` and the hybrid system `t ↦ K (a' + (b' - a') σ l t) l t` meet the window
in graphs of functions `f β` and `g β`, the three arcs staying within `r₀` of `x`; on the
boxes the slope function vanishes where the first coordinate is in the outer half of the window,
so that `f β` and `g β` agree there; and for each of the two systems the slopes of the three
graphs increase with `β` over the whole window and two of the graphs cross exactly once, over
the inner half of the window. -/
theorem exists_triple_window {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hK : ∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 l q.2)
    (hper : ∀ u l, Function.Periodic (K u l) (2 * Real.pi))
    {c : ℝ} {κ : Fin 3 → Fin n} {τ : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hτ : ∀ β, K c (κ β) (τ β) = x)
    (hx : ∀ l t, K c l t = x → ∃ β, SameParam (κ β) l (τ β) t)
    (hv : ∀ β, deriv (K c (κ β)) (τ β) 0 ≠ 0)
    (hm : StrictMono fun β => deriv (K c (κ β)) (τ β) 1 / deriv (K c (κ β)) (τ β) 0)
    {w₀ r₀ : ℝ} (hw₀ : 0 < w₀) (hr₀ : 0 < r₀) :
    ∃ (w ℓ h ρ : ℝ) (ς : Fin 3 → ℝ), 0 < w ∧ w ≤ w₀ ∧ 0 < ℓ ∧ ℓ ≤ r₀ ∧ 0 < h ∧ h ≤ r₀ ∧
      0 < ρ ∧ (∀ β, ς β = 1 ∨ ς β = -1) ∧
      (∀ β β', β ≠ β' →
        ¬ (κ β = κ β' ∧ ∃ m : ℤ, |τ β' + m * (2 * Real.pi) - τ β| ≤ 2 * w)) ∧
      ∀ σ : Fin n → ℝ → ℝ, (∀ l, ContDiff ℝ ∞ (σ l)) →
        (∀ l, Function.Periodic (σ l) (2 * Real.pi)) →
        (∀ l t, ρ ≤ dist (K c l t) x → σ l t = 0) →
        ∃ δ > 0, ∀ a' b', |a' - c| < δ → |b' - c| < δ →
          (∀ l t, (∀ β, ¬ PlaneDiagram.OnArc (κ β) (τ β - w) (τ β + w) l t) → σ l t = 0) ∧
          ∃ f g : Fin 3 → ℝ → ℝ,
            IsGraphWindow (K a') x κ τ w ℓ h ς f ∧
            IsGraphWindow (fun l t => K (a' + (b' - a') * σ l t) l t) x κ τ w ℓ h ς g ∧
            (∀ β, ∀ t ∈ Icc (τ β - w) (τ β + w), dist (K a' (κ β) t) x < r₀ ∧
              dist (K (a' + (b' - a') * σ (κ β) t) (κ β) t) x < r₀) ∧
            (∀ β, ∀ t ∈ Icc (τ β - w) (τ β + w),
              ℓ / 2 ≤ |K a' (κ β) t 0 - x 0| ∨
                ℓ / 2 ≤ |K (a' + (b' - a') * σ (κ β) t) (κ β) t 0 - x 0| → σ (κ β) t = 0) ∧
            (∀ β ξ, ℓ / 2 ≤ |ξ - x 0| → |ξ - x 0| ≤ ℓ → f β ξ = g β ξ) ∧
            ∀ F : Fin 3 → ℝ → ℝ, F = f ∨ F = g →
              (∀ β β', β < β' → ∀ ξ, |ξ - x 0| ≤ ℓ → deriv (F β) ξ < deriv (F β') ξ) ∧
              ∀ β β', β < β' → ∃ a, |a - x 0| < ℓ / 2 ∧ F β a = F β' a ∧
                ∀ ξ, |ξ - x 0| ≤ ℓ → ξ ≠ a → 0 < (ξ - a) * (F β' ξ - F β ξ) := by

  classical
  have hKu : ∀ u l, ContDiff ℝ ∞ (K u l) := fun u l =>
    (hK l).comp (contDiff_const.prodMk contDiff_id)
  have hc1 : ∀ l, ContDiff ℝ 1 (K c l) := fun l => (hKu c l).of_le (by norm_cast)
  have hcoord : ∀ (z z' : EuclideanSpace ℝ (Fin 2)) (k : Fin 2), |z k - z' k| ≤ dist z z' := by
    intro z z' k
    rw [dist_eq_norm]
    exact abs_apply_le_norm (z - z') k
  -- the gaps between the slopes
  set m : Fin 3 → ℝ := fun β => deriv (K c (κ β)) (τ β) 1 / deriv (K c (κ β)) (τ β) 0 with hmdef
  have h01 : m 0 < m 1 := hm (by decide)
  have h12 : m 1 < m 2 := hm (by decide)
  set μ : ℝ := min (m 1 - m 0) (m 2 - m 1) / 8 with hμdef
  have hμ : 0 < μ := by
    have := lt_min (sub_pos.2 h01) (sub_pos.2 h12)
    positivity
  have hμ1 : 8 * μ ≤ m 1 - m 0 := by
    have := min_le_left (m 1 - m 0) (m 2 - m 1)
    rw [hμdef]
    linarith
  have hμ2 : 8 * μ ≤ m 2 - m 1 := by
    have := min_le_right (m 1 - m 0) (m 2 - m 1)
    rw [hμdef]
    linarith
  have hgap : ∀ β β' : Fin 3, β < β' → 8 * μ ≤ m β' - m β := by
    intro β β' hlt
    fin_cases β <;> fin_cases β' <;> first
      | exact absurd hlt (by decide)
      | exact hμ1
      | exact hμ2
      | (show 8 * μ ≤ m 2 - m 0; linarith)
  -- the three parameter points are different
  have hne : ∀ β β', β ≠ β' → ¬ SameParam (κ β) (κ β') (τ β) (τ β') := by
    rintro β β' hββ' ⟨hκ, k, hk⟩
    refine hββ' (hm.injective ?_)
    have hd : deriv (K c (κ β)) (τ β) = deriv (K c (κ β')) (τ β') := by
      have hτeq : τ β = τ β' + k * (2 * Real.pi) := by linarith
      rw [hκ, hτeq]
      exact (Reidemeister.periodic_deriv (hper c (κ β'))).int_mul k (τ β')
    show deriv (K c (κ β)) (τ β) 1 / deriv (K c (κ β)) (τ β) 0 =
      deriv (K c (κ β')) (τ β') 1 / deriv (K c (κ β')) (τ β') 0
    rw [hd]
  obtain ⟨d, hd, hdne⟩ : ∃ d > 0, ∀ β β', β ≠ β' → ∀ a b, |a - τ β| ≤ d → |b - τ β'| ≤ d →
      ¬ SameParam (κ β) (κ β') a b := by
    have h3 : ∀ p : Fin 3 × Fin 3, ∃ d > 0, p.1 ≠ p.2 → ∀ a b, |a - τ p.1| ≤ d →
        |b - τ p.2| ≤ d → ¬ SameParam (κ p.1) (κ p.2) a b := by
      intro p
      by_cases hp : p.1 = p.2
      · exact ⟨1, one_pos, fun h => absurd hp h⟩
      · obtain ⟨d, hd, hd'⟩ := exists_pos_forall_not_sameParam (hne p.1 p.2 hp)
        exact ⟨d, hd, fun _ => hd'⟩
    choose d hd hd' using h3
    obtain ⟨p₀, hp₀⟩ := Finite.exists_min d
    exact ⟨d p₀, hd p₀, fun β β' hββ' a b ha hb =>
      hd' (β, β') hββ' a b (ha.trans (hp₀ (β, β'))) (hb.trans (hp₀ (β, β')))⟩
  -- the scale at which the branches stay near `x`
  obtain ⟨w₁, hw₁, hw₁'⟩ : ∃ w₁ > 0, ∀ β t, |t - τ β| ≤ w₁ → dist (K c (κ β) t) x < r₀ / 2 := by
    have h3 : ∀ β, ∃ w > 0, ∀ t, |t - τ β| ≤ w → dist (K c (κ β) t) x < r₀ / 2 := by
      intro β
      obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
        ((hKu c (κ β)).continuous.continuousAt (x := τ β)) (r₀ / 2) (by positivity)
      refine ⟨ν / 2, by positivity, fun t ht => ?_⟩
      have h4 := hν' (x := t) (by rw [Real.dist_eq]; linarith)
      rwa [hτ β] at h4
    choose w hw hw' using h3
    obtain ⟨β₀, hβ₀⟩ := Finite.exists_min w
    exact ⟨w β₀, hw β₀, fun β t ht => hw' β t (ht.trans (hβ₀ β))⟩
  -- the window
  obtain ⟨ς, w, ℓ, h, εA, hς, hw, hwle, hℓ, hℓle, hh, hhle, hεA, hA⟩ :=
    exists_window_graphs_slope (γ := K c) hc1 (hper c) hτ hx hv
      (lt_min (lt_min hw₀ hd) hw₁) hr₀ hμ
  have hww₀ : w ≤ w₀ := hwle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hwd : w ≤ d := hwle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hww₁ : w ≤ w₁ := hwle.trans (min_le_right _ _)
  have habs : ∀ {t t₀ : ℝ}, t ∈ Icc (t₀ - w) (t₀ + w) → |t - t₀| ≤ w := fun {t t₀} ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨w, ℓ, h, min ℓ h / 4, ς, hw, hww₀, hℓ, hℓle, hh, hhle, by positivity, hς, ?_,
    fun σ hσ hσper hσ0 => ?_⟩
  · rintro β β' hββ' ⟨hκ, k, hk⟩
    refine hdne β β' hββ' (τ β + (τ β' + k * (2 * Real.pi) - τ β) / 2)
      (τ β' - (τ β' + k * (2 * Real.pi) - τ β) / 2) ?_ ?_ ⟨hκ, k, by ring⟩
    · rw [add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  set ρ : ℝ := min ℓ h / 4 with hρ
  have hρℓ : ρ ≤ ℓ / 4 := by
    rw [hρ]
    linarith [min_le_left ℓ h]
  have hρh : ρ ≤ h / 4 := by
    rw [hρ]
    linarith [min_le_right ℓ h]
  -- closeness of the curves at nearby times and of the hybrid curves to the curves at `c`
  set ε := min εA (min (ℓ / 4) (r₀ / 2)) with hεdef
  have hε : 0 < ε := lt_min hεA (lt_min (by positivity) (by positivity))
  have hεεA : ε ≤ εA := min_le_left _ _
  have hεℓ : ε ≤ ℓ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεr₀ : ε ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_hybrid_close hK hper hσ hσper c hε)
  refine ⟨δ, hδ, fun a' b' ha' hb' => ?_⟩
  have key : ∀ u₁ u₂, |u₁ - c| < δ → |u₂ - c| < δ → ∀ l t,
      dist (K (u₁ + (u₂ - u₁) * σ l t) l t) (K c l t) < ε ∧
        dist (deriv (fun y => K (u₁ + (u₂ - u₁) * σ l y) l y) t) (deriv (K c l) t) < ε := by
    intro u₁ u₂ hu₁ hu₂
    exact hball (y := (u₁, u₂)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hu₁ hu₂)
  set H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun l t => K (a' + (b' - a') * σ l t) l t with hH
  have hHs : ∀ l, ContDiff ℝ ∞ (H l) := by
    intro l
    have h3 : ContDiff ℝ ∞ fun t : ℝ => (a' + (b' - a') * σ l t, t) :=
      (contDiff_const.add (contDiff_const.mul (hσ l))).prodMk contDiff_id
    exact (hK l).comp h3
  have hPc : ∀ l t, dist (K a' l t) (K c l t) < ε ∧
      dist (deriv (K a' l) t) (deriv (K c l) t) < ε := by
    intro l t
    have h3 := key a' a' ha' ha' l t
    simp only [sub_self, zero_mul, add_zero] at h3
    exact h3
  have hHc : ∀ l t, dist (H l t) (K c l t) < ε ∧
      dist (deriv (H l) t) (deriv (K c l) t) < ε := fun l t => key a' b' ha' hb' l t
  -- the time `c` itself in the window
  obtain ⟨fc, hWc, -⟩ := hA (K c) (hKu c) fun l t => by
    rw [dist_self, dist_self]
    exact ⟨hεA.le, hεA.le⟩
  -- the facts about a system which is close to the time `c`
  have hfacts : ∀ Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2), (∀ l, ContDiff ℝ ∞ (Z l)) →
      (∀ l t, dist (Z l t) (K c l t) < ε ∧ dist (deriv (Z l) t) (deriv (K c l) t) < ε) →
      ∃ F : Fin 3 → ℝ → ℝ, IsGraphWindow Z x κ τ w ℓ h ς F ∧
        (∀ β, ∀ t ∈ Icc (τ β - w) (τ β + w), dist (Z (κ β) t) x < r₀) ∧
        (∀ l t, ℓ / 2 ≤ |Z l t 0 - x 0| → σ l t = 0) ∧
        (∀ β β', β < β' → ∀ ξ, |ξ - x 0| ≤ ℓ → deriv (F β) ξ < deriv (F β') ξ) ∧
        ∀ β β', β < β' → ∃ a, |a - x 0| < ℓ / 2 ∧ F β a = F β' a ∧
          ∀ ξ, |ξ - x 0| ≤ ℓ → ξ ≠ a → 0 < (ξ - a) * (F β' ξ - F β ξ) := by
    intro Z hZs hZc
    obtain ⟨F, hF, hFs⟩ := hA Z hZs fun l t =>
      ⟨(hZc l t).1.le.trans hεεA, (hZc l t).2.le.trans hεεA⟩
    have hFd : ∀ β, Differentiable ℝ (F β) := fun β => (hF.contDiff β).differentiable (by simp)
    have hord : ∀ β β', β < β' → ∀ ξ, |ξ - x 0| ≤ ℓ →
        6 * μ < deriv (F β') ξ - deriv (F β) ξ := by
      intro β β' hlt ξ hξ
      have h3 := abs_lt.1 ((hFs β).1 ξ hξ)
      have h4 := abs_lt.1 ((hFs β').1 ξ hξ)
      have h5 := hgap β β' hlt
      linarith [h3.2, h4.1]
    refine ⟨F, hF, fun β t ht => ?_, fun l t hlt => ?_,
      fun β β' hlt ξ hξ => by linarith [hord β β' hlt ξ hξ], fun β β' hlt => ?_⟩
    · have h3 := hw₁' β t ((habs ht).trans hww₁)
      have h4 := dist_triangle (Z (κ β) t) (K c (κ β) t) x
      linarith [(hZc (κ β) t).1]
    · refine hσ0 l t ?_
      have h3 : |Z l t 0 - x 0| ≤ |Z l t 0 - K c l t 0| + |K c l t 0 - x 0| := by
        have h4 : Z l t 0 - x 0 = (Z l t 0 - K c l t 0) + (K c l t 0 - x 0) := by ring
        rw [h4]
        exact abs_add_le _ _
      have h5 := hcoord (Z l t) (K c l t) 0
      have h6 := hcoord (K c l t) x 0
      linarith [(hZc l t).1]
    · -- the difference of the two graphs
      set g : ℝ → ℝ := fun ξ => F β' ξ - F β ξ with hg
      have hgd : Differentiable ℝ g := (hFd β').sub (hFd β)
      have hgderiv : ∀ ξ, deriv g ξ = deriv (F β') ξ - deriv (F β) ξ := fun ξ =>
        ((hFd β' ξ).hasDerivAt.sub (hFd β ξ).hasDerivAt).deriv
      have hconv : Convex ℝ (Icc (x 0 - ℓ) (x 0 + ℓ)) := convex_Icc _ _
      have hmemI : ∀ ξ, ξ ∈ Icc (x 0 - ℓ) (x 0 + ℓ) ↔ |ξ - x 0| ≤ ℓ := fun ξ => by
        rw [abs_le, mem_Icc]
        constructor <;> rintro ⟨h7, h8⟩ <;> constructor <;> linarith
      have hge : ∀ ξ ∈ interior (Icc (x 0 - ℓ) (x 0 + ℓ)), 6 * μ ≤ deriv g ξ := by
        intro ξ hξ
        rw [hgderiv]
        exact (hord β β' hlt ξ ((hmemI ξ).1 (interior_subset hξ))).le
      have hmvt := hconv.mul_sub_le_image_sub_of_le_deriv hgd.continuous.continuousOn
        hgd.differentiableOn hge
      have hg0 : |g (x 0)| ≤ 2 * (μ * ℓ) := by
        have h3 := (hFs β).2
        have h4 := (hFs β').2
        have h5 : g (x 0) = (F β' (x 0) - x 1) - (F β (x 0) - x 1) := by
          simp only [hg]
          ring
        rw [h5]
        have h6 := abs_sub (F β' (x 0) - x 1) (F β (x 0) - x 1)
        linarith
      have hx0 : x 0 ∈ Icc (x 0 - ℓ) (x 0 + ℓ) := ⟨by linarith, by linarith⟩
      have hxr : x 0 + ℓ / 2 ∈ Icc (x 0 - ℓ) (x 0 + ℓ) := ⟨by linarith, by linarith⟩
      have hxl : x 0 - ℓ / 2 ∈ Icc (x 0 - ℓ) (x 0 + ℓ) := ⟨by linarith, by linarith⟩
      have hμℓ : 0 < μ * ℓ := mul_pos hμ hℓ
      have hgr : 0 < g (x 0 + ℓ / 2) := by
        have h3 := hmvt (x 0) hx0 (x 0 + ℓ / 2) hxr (by linarith)
        have e1 : 6 * μ * (x 0 + ℓ / 2 - x 0) = 3 * (μ * ℓ) := by ring
        rw [e1] at h3
        linarith [(abs_le.1 hg0).1]
      have hgl : g (x 0 - ℓ / 2) < 0 := by
        have h3 := hmvt (x 0 - ℓ / 2) hxl (x 0) hx0 (by linarith)
        have e1 : 6 * μ * (x 0 - (x 0 - ℓ / 2)) = 3 * (μ * ℓ) := by ring
        rw [e1] at h3
        linarith [(abs_le.1 hg0).2]
      obtain ⟨a, ha, hga⟩ : (0 : ℝ) ∈ g '' Ioo (x 0 - ℓ / 2) (x 0 + ℓ / 2) :=
        intermediate_value_Ioo (by linarith) hgd.continuous.continuousOn ⟨hgl, hgr⟩
      have hmono : StrictMonoOn g (Icc (x 0 - ℓ) (x 0 + ℓ)) :=
        strictMonoOn_of_deriv_pos hconv hgd.continuous.continuousOn fun ξ hξ =>
          lt_of_lt_of_le (by positivity) (hge ξ hξ)
      have haI : a ∈ Icc (x 0 - ℓ) (x 0 + ℓ) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
      refine ⟨a, by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2], ?_, fun ξ hξ hξa => ?_⟩
      · have h3 : F β' a - F β a = 0 := hga
        linarith
      · rcases lt_or_gt_of_ne hξa with h3 | h3
        · have h4 := hmono ((hmemI ξ).2 hξ) haI h3
          rw [hga] at h4
          exact mul_pos_of_neg_of_neg (by linarith) h4
        · have h4 := hmono haI ((hmemI ξ).2 hξ) h3
          rw [hga] at h4
          exact mul_pos (by linarith) h4
  obtain ⟨f, hf, hfd, hfσ, hford, hfx⟩ := hfacts (K a') (hKu a') hPc
  obtain ⟨g, hg, hgd, hgσ, hgord, hgx⟩ := hfacts H hHs hHc
  refine ⟨fun l t hl => ?_, f, g, hf, hg, fun β t ht => ⟨hfd β t ht, hgd β t ht⟩,
    fun β t _ hor => ?_, fun β ξ hξ1 hξ2 => ?_, ?_⟩
  · refine hσ0 l t ?_
    by_contra hlt
    push Not at hlt
    have h3 := hcoord (K c l t) x 0
    have h4 := hcoord (K c l t) x 1
    obtain ⟨β, hβ'⟩ := hWc.only l t (by linarith) (by linarith)
    exact hl β hβ'
  · rcases hor with h3 | h3
    · exact hfσ (κ β) t h3
    · exact hgσ (κ β) t h3
  · obtain ⟨t, ht, hξ⟩ := hg.exists_eq β ξ hξ2
    have ht' : t ∈ Icc (τ β - w) (τ β + w) := Ioo_subset_Icc_self ht
    have hσt : σ (κ β) t = 0 := hgσ (κ β) t (by rw [hξ]; exact hξ1)
    have hHK : H (κ β) t = K a' (κ β) t := by
      simp only [hH]
      rw [hσt, mul_zero, add_zero]
    have h3 : K a' (κ β) t 0 = ξ := by
      rw [← hHK]
      exact hξ
    have h4 := hf.eq_graph β t ht' (by rw [h3]; exact hξ2)
    have h5 := hg.eq_graph β t ht' (by rw [hξ]; exact hξ2)
    rw [h3] at h4
    rw [hξ] at h5
    rw [← h4, ← h5, hHK]
  · rintro F (rfl | rfl)
    · exact ⟨hford, hfx⟩
    · exact ⟨hgord, hgx⟩

end Diagram
