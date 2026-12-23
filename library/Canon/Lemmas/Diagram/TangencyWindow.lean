/-
The picture of a hybrid of two nearby times in a window about a tangency of a family of closed
plane curves.
-/
import Canon.Lemmas.Diagram.EventTriangle
import Canon.Lemmas.Diagram.EventWindow
import Canon.Lemmas.Reidemeister.Smooth.LocalTangency

/-!
# The window picture at a tangency

Let a jointly smooth family of systems of closed plane curves have a nondegenerate tangency at
one time `c`.  In a small window about the point of tangency the curves of a nearby time are two
strands, graphs over the direction of the common tangent, which are disjoint before `c` and meet
exactly twice after `c`, or the other way round.  The same holds for the hybrid systems which
are read at a time before `c` away from the point of tangency and at a time after `c` near it.

## Main definitions

* `Diagram.IsStrandWindow`: a system of plane curves meets a window in two strands along which
  the first coordinate is strictly monotone.
* `Diagram.StrandsMeetTwice`: the two strands meet exactly twice, near the middle of the window.

## Main results

* `Diagram.eventually_hybrid_close`: hybrids of times near `c` are close to the curves of the
  time `c`, together with their velocities.
* `Diagram.exists_tangency_window`: the window picture of a nondegenerate tangency, for the
  system of a time before the tangency and the hybrid system.
-/

open Set Filter Topology
open scoped ContDiff

namespace Diagram

variable {n : ℕ}

/-- **Hybrids of nearby times are close to the curves of the time `c`.**  Let `K` be a jointly
smooth family of systems of closed plane curves and `σ` smooth functions of the parameters with
the period of the curves.  For all pairs of times `(u₁, u₂)` near `(c, c)` the hybrid curves
`t ↦ K (u₁ + (u₂ - u₁) σ l t) l t` and their velocities are `ε`-close to the curves of the time
`c` and their velocities, at all parameters. -/
theorem eventually_hybrid_close {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hK : ∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 l q.2)
    (hper : ∀ u l, Function.Periodic (K u l) (2 * Real.pi)) {σ : Fin n → ℝ → ℝ}
    (hσ : ∀ l, ContDiff ℝ ∞ (σ l)) (hσper : ∀ l, Function.Periodic (σ l) (2 * Real.pi)) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 ((c, c) : ℝ × ℝ), ∀ l t,
      dist (K (a.1 + (a.2 - a.1) * σ l t) l t) (K c l t) < ε ∧
        dist (deriv (fun x => K (a.1 + (a.2 - a.1) * σ l x) l x) t) (deriv (K c l) t) < ε := by
  refine eventually_all.2 fun l => ?_
  set h : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun z => K (z.1.1 + (z.1.2 - z.1.1) * σ l z.2) l z.2 with hh
  have hsm : ContDiff ℝ ∞ h := by
    have h1 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => (z.1.1 + (z.1.2 - z.1.1) * σ l z.2, z.2) :=
      ((contDiff_fst.comp contDiff_fst).add
        (((contDiff_snd.comp contDiff_fst).sub (contDiff_fst.comp contDiff_fst)).mul
          ((hσ l).comp contDiff_snd))).prodMk contDiff_snd
    exact (hK l).comp h1
  have hsm1 : ContDiff ℝ 1 h := hsm.of_le (by norm_cast)
  have hp : ∀ a : ℝ × ℝ, Function.Periodic (fun x => h (a, x)) (2 * Real.pi) := by
    intro a x
    simp only [hh]
    rw [hσper l x, hper _ l x]
  have h0 : ∀ t, h ((c, c), t) = K c l t := fun t => by simp [hh]
  have h1 := Reidemeister.eventually_forall_dist_lt Real.two_pi_pos hsm1.continuous hp (c, c) hε
  have h2 := Reidemeister.eventually_forall_dist_lt Real.two_pi_pos
    (Reidemeister.continuous_deriv_curve hsm1)
    (fun a => Reidemeister.periodic_deriv (hp a)) (c, c) hε
  filter_upwards [h1, h2] with a ha1 ha2 t
  refine ⟨?_, ?_⟩
  · have := ha1 t
    rwa [h0] at this
  · have := ha2 t
    have e1 : (fun x => h ((c, c), x)) = K c l := funext h0
    simp only [e1] at this
    exact this

/-- The system `Z` of plane curves meets the window `|z 0 - x 0| ≤ ℓ`, `|z 1 - x 1| ≤ h` about
the point `x` in **two strands**: only parameter points of the open box of half-width `w` about
the parameter `t₁` of the `i`-th curve and of the open box about the parameter `t₂` of the `j`-th
curve are mapped into the window; along each box the first coordinate is strictly monotone, in the
direction of the sign `ε₁`, respectively `ε₂`, and runs from beyond one vertical side of the
window to beyond the other; where it is in the range of the window the second coordinate is
strictly inside the range of the window; and the two arcs stay within `r` of `x`. -/
structure IsStrandWindow (Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (i j : Fin n) (t₁ t₂ w ℓ h ε₁ ε₂ r : ℝ) : Prop where
  /-- Only the two boxes are mapped into the window. -/
  only : ∀ l t, |Z l t 0 - x 0| ≤ ℓ → |Z l t 1 - x 1| ≤ h →
    PlaneDiagram.InArc i (t₁ - w) (t₁ + w) l t ∨ PlaneDiagram.InArc j (t₂ - w) (t₂ + w) l t
  /-- The first coordinate is strictly monotone along the first strand. -/
  deriv_pos₁ : ∀ t ∈ Icc (t₁ - w) (t₁ + w), 0 < ε₁ * deriv (Z i) t 0
  /-- The first coordinate is strictly monotone along the second strand. -/
  deriv_pos₂ : ∀ t ∈ Icc (t₂ - w) (t₂ + w), 0 < ε₂ * deriv (Z j) t 0
  /-- The first strand starts beyond a vertical side of the window. -/
  left₁ : ε₁ * (Z i (t₁ - w) 0 - x 0) < -ℓ
  /-- The first strand ends beyond the other vertical side of the window. -/
  right₁ : ℓ < ε₁ * (Z i (t₁ + w) 0 - x 0)
  /-- The second strand starts beyond a vertical side of the window. -/
  left₂ : ε₂ * (Z j (t₂ - w) 0 - x 0) < -ℓ
  /-- The second strand ends beyond the other vertical side of the window. -/
  right₂ : ℓ < ε₂ * (Z j (t₂ + w) 0 - x 0)
  /-- Between the vertical sides the first strand is strictly inside the window. -/
  abs_lt₁ : ∀ t ∈ Icc (t₁ - w) (t₁ + w), |Z i t 0 - x 0| ≤ ℓ → |Z i t 1 - x 1| < h
  /-- Between the vertical sides the second strand is strictly inside the window. -/
  abs_lt₂ : ∀ t ∈ Icc (t₂ - w) (t₂ + w), |Z j t 0 - x 0| ≤ ℓ → |Z j t 1 - x 1| < h
  /-- The first strand stays near the centre of the window. -/
  dist_lt₁ : ∀ t ∈ Icc (t₁ - w) (t₁ + w), dist (Z i t) x < r
  /-- The second strand stays near the centre of the window. -/
  dist_lt₂ : ∀ t ∈ Icc (t₂ - w) (t₂ + w), dist (Z j t) x < r

/-- The first strand of a window about the origin lies in the open disc of every radius which
is at least the radius of the window. -/
theorem IsStrandWindow.norm_lt₁ {Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {i j : Fin n}
    {t₁ t₂ w ℓ h ε₁ ε₂ r R : ℝ} (hwin : IsStrandWindow Z 0 i j t₁ t₂ w ℓ h ε₁ ε₂ r) (hr : r ≤ R)
    {t : ℝ} (ht : t ∈ Icc (t₁ - w) (t₁ + w)) : ‖Z i t‖ < R := by
  have h3 := hwin.dist_lt₁ t ht
  rw [dist_zero_right] at h3
  exact h3.trans_le hr

/-- The second strand of a window about the origin lies in the open disc of every radius which
is at least the radius of the window. -/
theorem IsStrandWindow.norm_lt₂ {Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {i j : Fin n}
    {t₁ t₂ w ℓ h ε₁ ε₂ r R : ℝ} (hwin : IsStrandWindow Z 0 i j t₁ t₂ w ℓ h ε₁ ε₂ r) (hr : r ≤ R)
    {t : ℝ} (ht : t ∈ Icc (t₂ - w) (t₂ + w)) : ‖Z j t‖ < R := by
  have h3 := hwin.dist_lt₂ t ht
  rw [dist_zero_right] at h3
  exact h3.trans_le hr

/-- The two strands of the system `Z` over the boxes of half-width `w` about the parameters `t₁`
of the `i`-th curve and `t₂` of the `j`-th curve **meet exactly twice**, at points whose first
coordinate is within `d` of that of `x`. -/
def StrandsMeetTwice (Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (i j : Fin n) (t₁ t₂ w d : ℝ) : Prop :=
  ∃ a a' b b' : ℝ, a ∈ Icc (t₁ - w) (t₁ + w) ∧ a' ∈ Icc (t₁ - w) (t₁ + w) ∧
    b ∈ Icc (t₂ - w) (t₂ + w) ∧ b' ∈ Icc (t₂ - w) (t₂ + w) ∧ a ≠ a' ∧
    Z i a = Z j b ∧ Z i a' = Z j b' ∧ |Z i a 0 - x 0| < d ∧ |Z i a' 0 - x 0| < d ∧
    ∀ t ∈ Icc (t₁ - w) (t₁ + w), ∀ t' ∈ Icc (t₂ - w) (t₂ + w), Z i t = Z j t' →
      (t = a ∧ t' = b) ∨ (t = a' ∧ t' = b')

/-- **The window picture of a nondegenerate tangency.**  Let `K` be a jointly smooth family of
systems of closed plane curves which at the time `c` has a nondegenerate tangency at the point
`x`, between the branches through the parameter `t₁` of the `i`-th curve and the parameter `t₂`
of the `j`-th curve, the common tangent not being vertical, and let no third parameter point be
mapped to `x` at the time `c`.  Then there are parameter boxes of half-width `w` about `t₁` and
`t₂`, a window about `x` and a radius `ρ`, all as small as we please, such that for every slope
function `σ` which is `1` where the curves of the time `c` are within `ρ / 2` of `x` and `0`
where they are not within `ρ`, and all times `a' < c < b'` close enough to `c`: the system of
the time `a'` and the hybrid system `t ↦ K (a' + (b' - a') σ l t) l t` both meet the window in
two strands, with the same data; the slope function vanishes outside the two boxes and, on the
boxes, where the first coordinate is in the outer half of the window; and the strands of one of
the two systems are disjoint while those of the other meet exactly twice, near the middle of the
window. -/
theorem exists_tangency_window {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hK : ∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 l q.2)
    (hper : ∀ u l, Function.Periodic (K u l) (2 * Real.pi))
    {c : ℝ} {i j : Fin n} {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hne : ¬ SameParam i j t₁ t₂) (h₁ : K c i t₁ = x) (h₂ : K c j t₂ = x)
    (hx : ∀ l t, K c l t = x → SameParam i l t₁ t ∨ SameParam j l t₂ t)
    (hv₁ : deriv (K c i) t₁ 0 ≠ 0) (hv₂ : deriv (K c j) t₂ 0 ≠ 0)
    (hpar : planeDet (deriv (K c i) t₁) (deriv (K c j) t₂) = 0)
    (hnd : Function.Injective (fderiv ℝ (fun z : ℝ × ℝ × ℝ =>
      (K z.1 i z.2.1 - K z.1 j z.2.2, planeDet (deriv (K z.1 i) z.2.1) (deriv (K z.1 j) z.2.2)))
        (c, t₁, t₂)))
    {w₀ r₀ : ℝ} (hw₀ : 0 < w₀) (hr₀ : 0 < r₀) :
    ∃ (w ℓ h ε₁ ε₂ ρ : ℝ), 0 < w ∧ w ≤ w₀ ∧ 0 < ℓ ∧ ℓ ≤ r₀ ∧ 0 < h ∧ h ≤ r₀ ∧
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ 0 < ρ ∧ ρ ≤ r₀ ∧
      ¬ (i = j ∧ ∃ m : ℤ, |t₂ + m * (2 * Real.pi) - t₁| ≤ 2 * w) ∧
      ∀ σ : Fin n → ℝ → ℝ, (∀ l, ContDiff ℝ ∞ (σ l)) →
        (∀ l, Function.Periodic (σ l) (2 * Real.pi)) →
        (∀ l t, dist (K c l t) x ≤ ρ / 2 → σ l t = 1) →
        (∀ l t, ρ ≤ dist (K c l t) x → σ l t = 0) →
        ∃ δ > 0, ∀ a' b', c - δ < a' → a' < c → c < b' → b' < c + δ →
          (∀ l t, ¬ PlaneDiagram.InArc i (t₁ - w) (t₁ + w) l t →
            ¬ PlaneDiagram.InArc j (t₂ - w) (t₂ + w) l t → σ l t = 0) ∧
          (∀ Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2),
            (Z = K a' ∨ Z = fun l t => K (a' + (b' - a') * σ l t) l t) →
            IsStrandWindow Z x i j t₁ t₂ w ℓ h ε₁ ε₂ r₀ ∧
            (∀ t ∈ Icc (t₁ - w) (t₁ + w), ℓ / 2 ≤ |Z i t 0 - x 0| → σ i t = 0) ∧
            (∀ t ∈ Icc (t₂ - w) (t₂ + w), ℓ / 2 ≤ |Z j t 0 - x 0| → σ j t = 0)) ∧
          (((∀ t ∈ Icc (t₁ - w) (t₁ + w), ∀ t' ∈ Icc (t₂ - w) (t₂ + w),
                K a' i t ≠ K a' j t') ∧
              StrandsMeetTwice (fun l t => K (a' + (b' - a') * σ l t) l t) x i j t₁ t₂ w
                (ℓ / 20)) ∨
            (StrandsMeetTwice (K a') x i j t₁ t₂ w (ℓ / 20) ∧
              ∀ t ∈ Icc (t₁ - w) (t₁ + w), ∀ t' ∈ Icc (t₂ - w) (t₂ + w),
                K (a' + (b' - a') * σ i t) i t ≠ K (a' + (b' - a') * σ j t') j t')) := by
  classical
  have hKu : ∀ u l, ContDiff ℝ ∞ (K u l) := fun u l =>
    (hK l).comp (contDiff_const.prodMk contDiff_id)
  have hc1 : ∀ l, ContDiff ℝ 1 (K c l) := fun l => (hKu c l).of_le (by norm_cast)
  have hcoord : ∀ (z z' : EuclideanSpace ℝ (Fin 2)) (k : Fin 2), |z k - z' k| ≤ dist z z' := by
    intro z z' k
    rw [dist_eq_norm]
    exact abs_apply_le_norm (z - z') k
  -- the two branches
  set κ : Bool → Fin n := fun β => bif β then j else i with hκ
  set τ : Bool → ℝ := fun β => bif β then t₂ else t₁ with hτ
  have hτx : ∀ β, K c (κ β) (τ β) = x := by
    intro β
    cases β
    · exact h₁
    · exact h₂
  have honly : ∀ l t, K c l t = x → ∃ β, SameParam (κ β) l (τ β) t := by
    intro l t hlt
    rcases hx l t hlt with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hv : ∀ β, deriv (K c (κ β)) (τ β) 0 ≠ 0 := by
    intro β
    cases β
    · exact hv₁
    · exact hv₂
  have hvv₁ : deriv (K c i) t₁ ≠ 0 := fun h0 => hv₁ (by rw [h0]; rfl)
  have hvv₂ : deriv (K c j) t₂ ≠ 0 := fun h0 => hv₂ (by rw [h0]; rfl)
  -- the scale at which the two boxes are disjoint
  obtain ⟨d, hd, hdne⟩ := exists_pos_forall_not_sameParam hne
  -- the scale at which the branches stay near `x`
  obtain ⟨w₁, hw₁, hw₁i, hw₁j⟩ : ∃ w₁ > 0, (∀ t, |t - t₁| ≤ w₁ → dist (K c i t) x < r₀ / 2) ∧
      ∀ t, |t - t₂| ≤ w₁ → dist (K c j t) x < r₀ / 2 := by
    obtain ⟨ν₁, hν₁, hν₁'⟩ := Metric.continuousAt_iff.1
      ((hKu c i).continuous.continuousAt (x := t₁)) (r₀ / 2) (by positivity)
    obtain ⟨ν₂, hν₂, hν₂'⟩ := Metric.continuousAt_iff.1
      ((hKu c j).continuous.continuousAt (x := t₂)) (r₀ / 2) (by positivity)
    refine ⟨min ν₁ ν₂ / 2, by positivity, fun t ht => ?_, fun t ht => ?_⟩
    · have h3 := hν₁' (x := t) (by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt ht (lt_of_lt_of_le (half_lt_self (lt_min hν₁ hν₂)) (min_le_left _ _)))
      rwa [h₁] at h3
    · have h3 := hν₂' (x := t) (by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt ht (lt_of_lt_of_le (half_lt_self (lt_min hν₁ hν₂)) (min_le_right _ _)))
      rwa [h₂] at h3
  -- the local picture of the tangency
  obtain ⟨wL, hwL, hwLle, δ₀, hδ₀, θ, hθ, hL0, hL1, hL2⟩ :=
    Reidemeister.Smooth.exists_local_tangency (c₁ := fun u a => K u i a)
      (c₂ := fun u b => K u j b) (hK i) (hK j) (h₁.trans h₂.symm) hvv₁ hvv₂ hpar hnd
      (min (min w₀ d) w₁) (lt_min (lt_min hw₀ hd) hw₁)
  have hwLw₀ : wL ≤ w₀ := hwLle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hwLd : wL ≤ d := hwLle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwLw₁ : wL ≤ w₁ := hwLle.trans (min_le_right _ _)
  -- the window
  obtain ⟨ς, w, ℓ, h, εW, hς, -, hw, hwle, hℓ, hℓle, hh, hhle, hεW, hW⟩ :=
    exists_window_graphs (γ := K c) hc1 (hper c) hτx honly hv hwL hr₀
  have hsub : ∀ {t t₀ : ℝ}, t ∈ Icc (t₀ - w) (t₀ + w) → t ∈ Icc (t₀ - wL) (t₀ + wL) :=
    fun {t t₀} ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have habs : ∀ {t t₀ : ℝ}, t ∈ Icc (t₀ - w) (t₀ + w) → |t - t₀| ≤ w := fun {t t₀} ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- a parameter of a closed box which is mapped into the window lies in the open box
  have hopen : ∀ Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ l, Function.Periodic (Z l) (2 * Real.pi)) →
      (∀ β, ς β * (Z (κ β) (τ β - w) 0 - x 0) < -ℓ ∧ ℓ < ς β * (Z (κ β) (τ β + w) 0 - x 0)) →
      ∀ β l t, |Z l t 0 - x 0| ≤ ℓ → PlaneDiagram.OnArc (κ β) (τ β - w) (τ β + w) l t →
        PlaneDiagram.InArc (κ β) (τ β - w) (τ β + w) l t := by
    rintro Z hZper hends β l t h0 ⟨rfl, k, hk⟩
    have hZk : Z (κ β) (t + k * (2 * Real.pi)) = Z (κ β) t := (hZper (κ β)).int_mul k t
    have hςabs : |ς β * (Z (κ β) t 0 - x 0)| ≤ ℓ := by
      rw [abs_mul]
      rcases hς β with h3 | h3 <;> rw [h3] <;> simpa using h0
    refine ⟨rfl, k, lt_of_le_of_ne hk.1 fun h3 => ?_, lt_of_le_of_ne hk.2 fun h3 => ?_⟩
    · have h4 := (hends β).1
      rw [h3, hZk] at h4
      linarith [(abs_le.1 hςabs).1]
    · have h4 := (hends β).2
      rw [← h3, hZk] at h4
      linarith [(abs_le.1 hςabs).2]
  refine ⟨w, ℓ, h, ς false, ς true, min ℓ h / 4, hw, hwle.trans hwLw₀, hℓ, hℓle, hh, hhle,
    hς false, hς true, by positivity, ?_, ?_, fun σ hσ hσper hσ1 hσ0 => ?_⟩
  · linarith [min_le_left ℓ h]
  · rintro ⟨hij, m, hm⟩
    refine hdne (t₁ + (t₂ + m * (2 * Real.pi) - t₁) / 2) (t₂ - (t₂ + m * (2 * Real.pi) - t₁) / 2)
      ?_ ?_ ⟨hij, m, by ring⟩
    · rw [add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hwle.trans hwLd]
    · rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hwle.trans hwLd]
  set ρ : ℝ := min ℓ h / 4 with hρ
  have hρpos : 0 < ρ := by positivity
  have hρℓ : ρ ≤ ℓ / 4 := by
    rw [hρ]
    linarith [min_le_left ℓ h]
  have hρh : ρ ≤ h / 4 := by
    rw [hρ]
    linarith [min_le_right ℓ h]
  -- parameters near the tangency are mapped near `x`, where the slope function is `1`
  have hm0 : 0 < min (ρ / 2) (ℓ / 40) := lt_min (by positivity) (by positivity)
  obtain ⟨η₁, hη₁, hη₁'⟩ : ∃ η > 0, ∀ a, |a - t₁| < η →
      dist (K c i a) x < min (ρ / 2) (ℓ / 40) := by
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
      ((hKu c i).continuous.continuousAt (x := t₁)) _ hm0
    refine ⟨ν, hν, fun a ha => ?_⟩
    have h3 := hν' (x := a) (by rwa [Real.dist_eq])
    rwa [h₁] at h3
  obtain ⟨η₂, hη₂, hη₂'⟩ : ∃ η > 0, ∀ b, |b - t₂| < η →
      dist (K c j b) x < min (ρ / 2) (ℓ / 40) := by
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
      ((hKu c j).continuous.continuousAt (x := t₂)) _ hm0
    refine ⟨ν, hν, fun b hb => ?_⟩
    have h3 := hν' (x := b) (by rwa [Real.dist_eq])
    rwa [h₂] at h3
  set η := min (min η₁ η₂) w with hηdef
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) hw
  have hηη₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hηη₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hηw : η ≤ w := min_le_right _ _
  have hin : ∀ {t t₀ : ℝ}, |t - t₀| < η → t ∈ Icc (t₀ - w) (t₀ + w) := fun {t t₀} ht =>
    ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
  obtain ⟨εC, hεC, hC⟩ := exists_pos_forall_near_of_close (γ₁ := K c i) (γ₂ := K c j)
    (isCompact_Icc (a := t₁ - wL) (b := t₁ + wL)) (isCompact_Icc (a := t₂ - wL) (b := t₂ + wL))
    (hKu c i).continuous.continuousOn (hKu c j).continuous.continuousOn hL0 hη
  -- closeness of the curves at nearby times and of the hybrid curves to the curves at `c`
  set ε := min (min εW εC) (min (ℓ / 40) (r₀ / 2)) with hεdef
  have hε : 0 < ε := lt_min (lt_min hεW hεC) (lt_min (by positivity) (by positivity))
  have hεεW : ε ≤ εW := (min_le_left _ _).trans (min_le_left _ _)
  have hεεC : ε ≤ εC := (min_le_left _ _).trans (min_le_right _ _)
  have hεℓ : ε ≤ ℓ / 40 := (min_le_right _ _).trans (min_le_left _ _)
  have hεr₀ : ε ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_hybrid_close hK hper hσ hσper c hε)
  refine ⟨min δ₁ δ₀, lt_min hδ₁ hδ₀, fun a' b' ha' ha'c hcb' hb' => ?_⟩
  have hδδ₁ : min δ₁ δ₀ ≤ δ₁ := min_le_left _ _
  have hδδ₀ : min δ₁ δ₀ ≤ δ₀ := min_le_right _ _
  have ha'abs : |a' - c| < δ₁ := by
    rw [abs_lt]
    constructor <;> linarith
  have hb'abs : |b' - c| < δ₁ := by
    rw [abs_lt]
    constructor <;> linarith
  have key : ∀ u₁ u₂, |u₁ - c| < δ₁ → |u₂ - c| < δ₁ → ∀ l t,
      dist (K (u₁ + (u₂ - u₁) * σ l t) l t) (K c l t) < ε ∧
        dist (deriv (fun y => K (u₁ + (u₂ - u₁) * σ l y) l y) t) (deriv (K c l) t) < ε := by
    intro u₁ u₂ hu₁ hu₂
    exact hball (y := (u₁, u₂)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hu₁ hu₂)
  set H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun l t => K (a' + (b' - a') * σ l t) l t with hH
  have hHd : ∀ l, Differentiable ℝ (H l) := by
    intro l
    have h3 : ContDiff ℝ ∞ fun t : ℝ => (a' + (b' - a') * σ l t, t) :=
      (contDiff_const.add (contDiff_const.mul (hσ l))).prodMk contDiff_id
    exact ((hK l).comp h3).differentiable (by simp)
  have hPc : ∀ l t, dist (K a' l t) (K c l t) < ε ∧
      dist (deriv (K a' l) t) (deriv (K c l) t) < ε := by
    intro l t
    have h3 := key a' a' ha'abs ha'abs l t
    simp only [sub_self, zero_mul, add_zero] at h3
    exact h3
  have hBc : ∀ l t, dist (K b' l t) (K c l t) < ε := by
    intro l t
    have h3 := (key b' b' hb'abs hb'abs l t).1
    simp only [sub_self, zero_mul, add_zero] at h3
    exact h3
  have hHc : ∀ l t, dist (H l t) (K c l t) < ε ∧
      dist (deriv (H l) t) (deriv (K c l) t) < ε := fun l t => key a' b' ha'abs hb'abs l t
  -- the time `c` itself in the window
  obtain ⟨hWc, hWc'⟩ := hW (K c) (fun l => (hKu c l).differentiable (by simp)) (fun l t => by
    rw [dist_self, dist_self]
    exact ⟨hεW.le, hεW.le⟩)
  -- the slope function near the tangency
  have hσi : ∀ a, |a - t₁| < η → σ i a = 1 := fun a ha =>
    hσ1 i a ((hη₁' a (ha.trans_le hηη₁)).le.trans (min_le_left _ _))
  have hσj : ∀ b, |b - t₂| < η → σ j b = 1 := fun b hb =>
    hσ1 j b ((hη₂' b (hb.trans_le hηη₂)).le.trans (min_le_left _ _))
  -- the facts about a system which is close to the time `c`
  have hfacts : ∀ Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2), (∀ l, Differentiable ℝ (Z l)) →
      (∀ l, Function.Periodic (Z l) (2 * Real.pi)) →
      (∀ l t, dist (Z l t) (K c l t) < ε ∧ dist (deriv (Z l) t) (deriv (K c l) t) < ε) →
      IsStrandWindow Z x i j t₁ t₂ w ℓ h (ς false) (ς true) r₀ ∧
        (∀ t ∈ Icc (t₁ - w) (t₁ + w), ℓ / 2 ≤ |Z i t 0 - x 0| → σ i t = 0) ∧
        (∀ t ∈ Icc (t₂ - w) (t₂ + w), ℓ / 2 ≤ |Z j t 0 - x 0| → σ j t = 0) := by
    intro Z hZd hZper hZc
    obtain ⟨hon, hβ⟩ := hW Z hZd (fun l t => ⟨(hZc l t).1.le.trans hεεW, (hZc l t).2.le.trans hεεW⟩)
    have hend : ∀ (l : Fin n) (t : ℝ), ℓ / 2 ≤ |Z l t 0 - x 0| → σ l t = 0 := by
      intro l t hlt
      refine hσ0 l t ?_
      have h3 : |Z l t 0 - x 0| ≤ |Z l t 0 - K c l t 0| + |K c l t 0 - x 0| := by
        have h4 : Z l t 0 - x 0 = (Z l t 0 - K c l t 0) + (K c l t 0 - x 0) := by ring
        rw [h4]
        exact abs_add_le _ _
      have h5 := hcoord (Z l t) (K c l t) 0
      have h6 := hcoord (K c l t) x 0
      linarith [(hZc l t).1]
    refine ⟨⟨fun l t h0 h1 => ?_, (hβ false).1, (hβ true).1, (hβ false).2.1, (hβ false).2.2.1,
      (hβ true).2.1, (hβ true).2.2.1, (hβ false).2.2.2, (hβ true).2.2.2, fun t ht => ?_,
      fun t ht => ?_⟩, fun t _ => hend i t, fun t _ => hend j t⟩
    · obtain ⟨β, hβ'⟩ := hon l t h0 h1
      have hβ'' := hopen Z hZper (fun β => ⟨(hβ β).2.1, (hβ β).2.2.1⟩) β l t h0 hβ'
      cases β
      · exact Or.inl hβ''
      · exact Or.inr hβ''
    · have h3 := hw₁i t ((habs ht).trans (hwle.trans hwLw₁))
      have h4 := dist_triangle (Z i t) (K c i t) x
      linarith [(hZc i t).1]
    · have h3 := hw₁j t ((habs ht).trans (hwle.trans hwLw₁))
      have h4 := dist_triangle (Z j t) (K c j t) x
      linarith [(hZc j t).1]
  -- common points of the strands of a nearby system are near the tangency
  have hnear : ∀ Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2), (∀ l t, dist (Z l t) (K c l t) < ε) →
      ∀ a ∈ Icc (t₁ - wL) (t₁ + wL), ∀ b ∈ Icc (t₂ - wL) (t₂ + wL), Z i a = Z j b →
        |a - t₁| < η ∧ |b - t₂| < η := fun Z hZ a ha b hb hab =>
    hC (Z i) (Z j) (fun a _ => (hZ i a).le.trans hεεC) (fun b _ => (hZ j b).le.trans hεεC)
      a ha b hb hab
  -- near the tangency the hybrid is the time `b'`
  have hHB₁ : ∀ a, |a - t₁| < η → H i a = K b' i a := by
    intro a ha
    simp only [hH]
    rw [hσi a ha, mul_one, add_sub_cancel]
  have hHB₂ : ∀ b, |b - t₂| < η → H j b = K b' j b := by
    intro b hb
    simp only [hH]
    rw [hσj b hb, mul_one, add_sub_cancel]
  have hHcommon : ∀ t ∈ Icc (t₁ - w) (t₁ + w), ∀ t' ∈ Icc (t₂ - w) (t₂ + w), H i t = H j t' →
      K b' i t = K b' j t' := by
    intro t ht t' ht' htt'
    obtain ⟨hn1, hn2⟩ := hnear H (fun l t => (hHc l t).1) t (hsub ht) t' (hsub ht') htt'
    rw [← hHB₁ t hn1, ← hHB₂ t' hn2]
    exact htt'
  -- a point of a nearby system at a parameter near the tangency is near the middle
  have hmid₁ : ∀ (Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)), (∀ l t, dist (Z l t) (K c l t) < ε) →
      ∀ a, |a - t₁| < η → |Z i a 0 - x 0| < ℓ / 20 := by
    intro Z hZ a ha
    have h3 := hcoord (Z i a) x 0
    have h4 := dist_triangle (Z i a) (K c i a) x
    have h5 := (hη₁' a (ha.trans_le hηη₁)).trans_le (min_le_right _ _)
    linarith [hZ i a]
  refine ⟨fun l t hl1 hl2 => ?_, ?_, ?_⟩
  · refine hσ0 l t ?_
    by_contra hlt
    push Not at hlt
    have h3 := hcoord (K c l t) x 0
    have h4 := hcoord (K c l t) x 1
    obtain ⟨β, hβ'⟩ := hWc l t (by linarith) (by linarith)
    have hβ'' := hopen (K c) (hper c) (fun β => ⟨(hWc' β).2.1, (hWc' β).2.2.1⟩) β l t
      (by linarith) hβ'
    cases β
    · exact hl1 hβ''
    · exact hl2 hβ''
  · rintro Z (rfl | rfl)
    · exact hfacts _ (fun l => (hKu a' l).differentiable (by simp)) (hper a') hPc
    · refine hfacts _ hHd (fun l t => ?_) hHc
      simp only [hH]
      rw [hσper l t, hper _ l t]
  · rcases hθ with hθ1 | hθ1
    · -- the crossings are at the time `b'`
      have hno := hL1 a' (by rw [hθ1]; linarith) (by rw [hθ1]; linarith)
      obtain ⟨a, b, a₂, b₂, ha, ha₂, hb, hb₂, hab, hab₂, -, huniq⟩ :=
        hL2 b' (by rw [hθ1]; linarith) (by rw [hθ1]; linarith)
      obtain ⟨hna, hnb⟩ := hnear (K b') hBc a (Ioo_subset_Icc_self ⟨ha.1, by linarith [ha.2]⟩)
        b (Ioo_subset_Icc_self hb) hab
      obtain ⟨hna₂, hnb₂⟩ := hnear (K b') hBc a₂
        (Ioo_subset_Icc_self ⟨by linarith [ha₂.1], ha₂.2⟩) b₂ (Ioo_subset_Icc_self hb₂) hab₂
      refine Or.inl ⟨fun t ht t' ht' => hno t (hsub ht) t' (hsub ht'), a, a₂, b, b₂, hin hna,
        hin hna₂, hin hnb, hin hnb₂, (ha.2.trans ha₂.1).ne, ?_, ?_, ?_, ?_, ?_⟩
      · show H i a = H j b
        rw [hHB₁ a hna, hHB₂ b hnb]
        exact hab
      · show H i a₂ = H j b₂
        rw [hHB₁ a₂ hna₂, hHB₂ b₂ hnb₂]
        exact hab₂
      · exact hmid₁ H (fun l t => (hHc l t).1) a hna
      · exact hmid₁ H (fun l t => (hHc l t).1) a₂ hna₂
      · intro t ht t' ht' htt'
        exact huniq t (hsub ht) t' (hsub ht') (hHcommon t ht t' ht' htt')
    · -- the crossings are at the time `a'`
      have hno := hL1 b' (by rw [hθ1]; linarith) (by rw [hθ1]; linarith)
      obtain ⟨a, b, a₂, b₂, ha, ha₂, hb, hb₂, hab, hab₂, -, huniq⟩ :=
        hL2 a' (by rw [hθ1]; linarith) (by rw [hθ1]; linarith)
      obtain ⟨hna, hnb⟩ := hnear (K a') (fun l t => (hPc l t).1) a
        (Ioo_subset_Icc_self ⟨ha.1, by linarith [ha.2]⟩) b (Ioo_subset_Icc_self hb) hab
      obtain ⟨hna₂, hnb₂⟩ := hnear (K a') (fun l t => (hPc l t).1) a₂
        (Ioo_subset_Icc_self ⟨by linarith [ha₂.1], ha₂.2⟩) b₂ (Ioo_subset_Icc_self hb₂) hab₂
      refine Or.inr ⟨⟨a, a₂, b, b₂, hin hna, hin hna₂, hin hnb, hin hnb₂, (ha.2.trans ha₂.1).ne,
        hab, hab₂, hmid₁ (K a') (fun l t => (hPc l t).1) a hna,
        hmid₁ (K a') (fun l t => (hPc l t).1) a₂ hna₂,
        fun t ht t' ht' htt' => huniq t (hsub ht) t' (hsub ht') htt'⟩, fun t ht t' ht' htt' => ?_⟩
      exact hno t (hsub ht) t' (hsub ht') (hHcommon t ht t' ht' htt')

end Diagram
