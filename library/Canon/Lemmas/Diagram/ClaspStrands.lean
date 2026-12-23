/-
A thin ellipse crossed by graphs with bounded increments: the facts of real analysis behind the
diagrams of clasps.
-/
import Canon.Lemmas.Diagram.ClaspLink
import Canon.Lemmas.Knot.StandardCurves

/-!
# Strands through a thin ellipse

The curve `θ ↦ (xc + r cos θ, y₀ + κ r sin θ)` is an ellipse with the horizontal axis
`[xc - r, xc + r] × {y₀}`, thin when `κ` is small.  A curve that crosses the axis as a graph
`x = f y` whose increments are bounded by `M` times the increments of `y` meets a thin enough
ellipse exactly twice, once on the upper half and once on the lower half, and transversally.

## Main definitions and results

* `Diagram.ClaspPosition.eq_of_abs_sub_le`, `Diagram.ClaspPosition.not_abs_sub_lt`: two points of
  one half of a circle, away from the ends of the horizontal diameter, whose abscissas differ by
  little compared with their ordinates, coincide.
* `Diagram.ClaspPosition.exists_upper`, `Diagram.ClaspPosition.exists_lower`: the ellipse meets
  the graph on each half.
* `Diagram.ClaspPosition.IsStrandPosition`: plane curves that cross a box as `k` graphs.
* `Diagram.ClaspPosition.IsStrandPosition.exists_margin`: the graphs stay away from the vertical
  sides of the box.
-/

open scoped Manifold ContDiff Topology

open Set Real

noncomputable section

namespace Diagram

namespace ClaspPosition

/-! ### Two real lemmas -/

/-- Two points of a circle of radius `r` on the same side of its horizontal diameter, away from
the ends of the diameter, whose abscissas differ by at most a small multiple of the difference of
their ordinates, coincide. -/
theorem eq_of_abs_sub_le {r m c u₁ v₁ u₂ v₂ : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hK : (c * r) ^ 2 < m * (2 * r - m))
    (h₁ : u₁ ^ 2 + v₁ ^ 2 = r ^ 2) (h₂ : u₂ ^ 2 + v₂ ^ 2 = r ^ 2) (hu₁ : |u₁| ≤ r - m)
    (hu₂ : |u₂| ≤ r - m) (hv : 0 < v₁ * v₂) (hL : |u₁ - u₂| ≤ c * |v₁ - v₂|) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hm : 0 ≤ r - m := (abs_nonneg _).trans hu₁
  have hcr : 0 ≤ c * r := mul_nonneg hc hr.le
  have hm0 : 0 < m := by
    by_contra hm0
    push Not at hm0
    nlinarith [sq_nonneg (c * r)]
  have hv₁ : c * r < |v₁| := by
    refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
    rw [sq_abs]
    nlinarith [abs_le.1 hu₁]
  have hv₂ : c * r < |v₂| := by
    refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
    rw [sq_abs]
    nlinarith [abs_le.1 hu₂]
  have hs : |v₁ + v₂| = |v₁| + |v₂| := by
    rcases lt_trichotomy v₁ 0 with h | h | h
    · have h2 : v₂ < 0 := by nlinarith
      rw [abs_of_neg h, abs_of_neg h2, abs_of_neg (by linarith)]
      ring
    · rw [h, zero_mul] at hv
      exact absurd hv (lt_irrefl _)
    · have h2 : 0 < v₂ := by nlinarith
      rw [abs_of_pos h, abs_of_pos h2, abs_of_pos (by linarith)]
  have ht : |u₁ + u₂| ≤ 2 * r := by
    have := abs_add_le u₁ u₂
    linarith
  have hprod : |v₁ - v₂| * |v₁ + v₂| = |u₁ - u₂| * |u₁ + u₂| := by
    rw [← abs_mul, ← abs_mul]
    have : (v₁ - v₂) * (v₁ + v₂) = -((u₁ - u₂) * (u₁ + u₂)) := by linarith
    rw [this, abs_neg]
  have hw : v₁ = v₂ := by
    by_contra hne
    have hpos : 0 < |v₁ - v₂| := abs_pos.2 (sub_ne_zero.2 hne)
    have h1 : |v₁ - v₂| * (|v₁| + |v₂|) ≤ c * |v₁ - v₂| * (2 * r) := by
      rw [← hs, hprod]
      exact mul_le_mul hL ht (abs_nonneg _) (mul_nonneg hc hpos.le)
    nlinarith
  refine ⟨?_, hw⟩
  rw [hw, sub_self, abs_zero, mul_zero] at hL
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hL)

/-- Two points as in `eq_of_abs_sub_le` cannot have abscissas that differ by strictly less than
the small multiple of the difference of their ordinates. -/
theorem not_abs_sub_lt {r m c u₁ v₁ u₂ v₂ : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hK : (c * r) ^ 2 < m * (2 * r - m))
    (h₁ : u₁ ^ 2 + v₁ ^ 2 = r ^ 2) (h₂ : u₂ ^ 2 + v₂ ^ 2 = r ^ 2) (hu₁ : |u₁| ≤ r - m)
    (hu₂ : |u₂| ≤ r - m) (hv : 0 < v₁ * v₂) : ¬ |u₁ - u₂| < c * |v₁ - v₂| := by
  intro hL
  obtain ⟨-, hw⟩ := eq_of_abs_sub_le hr hc hK h₁ h₂ hu₁ hu₂ hv hL.le
  rw [hw, sub_self, abs_zero, mul_zero] at hL
  exact absurd hL (not_lt.2 (abs_nonneg _))

/-- If near `x` the increments of `u` are bounded by `M` times the increments of `v`, the same
holds for the derivatives at `x`. -/
theorem abs_deriv_le_of_eventually {u v : ℝ → ℝ} {u' v' M x : ℝ} (hu : HasDerivAt u u' x)
    (hv : HasDerivAt v v' x) (h : ∀ᶠ y in 𝓝 x, |u y - u x| ≤ M * |v y - v x|) :
    |u'| ≤ M * |v'| := by
  have h1 : Filter.Tendsto (fun y => |slope u x y|) (𝓝[≠] x) (𝓝 |u'|) :=
    (continuous_abs.tendsto _).comp hu.tendsto_slope
  have h2 : Filter.Tendsto (fun y => M * |slope v x y|) (𝓝[≠] x) (𝓝 (M * |v'|)) :=
    ((continuous_abs.tendsto _).comp hv.tendsto_slope).const_mul M
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hyx
  have hne : y - x ≠ 0 := sub_ne_zero.2 hyx
  have hpos : 0 < |y - x| := abs_pos.2 hne
  rw [slope_def_field, slope_def_field, abs_div, abs_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hy hpos.le

/-- A function with bounded increments on a set is continuous on it. -/
theorem continuousOn_of_abs_sub_le {f : ℝ → ℝ} {S : Set ℝ} {M : ℝ}
    (hf : ∀ y ∈ S, ∀ y' ∈ S, |f y - f y'| ≤ M * |y - y'|) : ContinuousOn f S := by
  have h : LipschitzOnWith (Real.toNNReal M) f S := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact (hf y hy y' hy').trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) (abs_nonneg _))
  exact h.continuousOn

section Arc

variable {f : ℝ → ℝ} {xc r y₀ η κ M : ℝ}

/-- The ordinates of the points of a flat ellipse lie in the strip around its axis. -/
theorem ordinate_mem (hr : 0 < r) (hκ : 0 ≤ κ) (hκr : κ * r ≤ η) (θ : ℝ) :
    y₀ + κ * (r * sin θ) ∈ Icc (y₀ - η) (y₀ + η) := by
  have h1 := neg_one_le_sin θ
  have h2 := sin_le_one θ
  have h3 : 0 ≤ κ * r := mul_nonneg hκ hr.le
  constructor <;> nlinarith

/-- The function measuring the horizontal distance from the graph of `f` to the point of the
ellipse with parameter `θ` is continuous. -/
theorem continuous_gap (hr : 0 < r) (hκ : 0 ≤ κ) (hκr : κ * r ≤ η)
    (hf : ∀ y ∈ Icc (y₀ - η) (y₀ + η), ∀ y' ∈ Icc (y₀ - η) (y₀ + η), |f y - f y'| ≤ M * |y - y'|) :
    Continuous fun θ => xc + r * cos θ - f (y₀ + κ * (r * sin θ)) := by
  have h1 : Continuous fun θ : ℝ => y₀ + κ * (r * sin θ) := by fun_prop
  have h2 : Continuous fun θ : ℝ => f (y₀ + κ * (r * sin θ)) :=
    ((continuousOn_of_abs_sub_le hf).comp_continuous h1 fun θ => ordinate_mem hr hκ hκr θ)
  exact (by fun_prop : Continuous fun θ : ℝ => xc + r * cos θ).sub h2

/-- A flat ellipse whose axis crosses the graph of a function `x = f y` with bounded increments
meets the graph on its upper half. -/
theorem exists_upper (hr : 0 < r) (hκ : 0 ≤ κ) (hκr : κ * r ≤ η)
    (hf : ∀ y ∈ Icc (y₀ - η) (y₀ + η), ∀ y' ∈ Icc (y₀ - η) (y₀ + η), |f y - f y'| ≤ M * |y - y'|)
    (h₁ : xc - r < f y₀) (h₂ : f y₀ < xc + r) :
    ∃ θ ∈ Ioo 0 π, xc + r * cos θ = f (y₀ + κ * (r * sin θ)) := by
  have hc := (continuous_gap (xc := xc) hr hκ hκr hf).continuousOn (s := Icc 0 π)
  have h0 : (0 : ℝ) ∈ Icc (xc + r * cos π - f (y₀ + κ * (r * sin π)))
      (xc + r * cos 0 - f (y₀ + κ * (r * sin 0))) := by
    rw [cos_pi, sin_pi, cos_zero, sin_zero]
    simp only [mul_zero, add_zero, mul_neg, mul_one]
    constructor <;> linarith
  obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc' pi_pos.le hc h0
  have hθ0' : xc + r * cos θ = f (y₀ + κ * (r * sin θ)) := sub_eq_zero.1 hθ0
  refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, hθ0'⟩
  · rintro rfl
    rw [cos_zero, sin_zero] at hθ0'
    simp only [mul_zero, add_zero, mul_one] at hθ0'
    linarith
  · rintro rfl
    rw [cos_pi, sin_pi] at hθ0'
    simp only [mul_zero, add_zero, mul_neg, mul_one] at hθ0'
    linarith

/-- A flat ellipse whose axis crosses the graph of a function `x = f y` with bounded increments
meets the graph on its lower half. -/
theorem exists_lower (hr : 0 < r) (hκ : 0 ≤ κ) (hκr : κ * r ≤ η)
    (hf : ∀ y ∈ Icc (y₀ - η) (y₀ + η), ∀ y' ∈ Icc (y₀ - η) (y₀ + η), |f y - f y'| ≤ M * |y - y'|)
    (h₁ : xc - r < f y₀) (h₂ : f y₀ < xc + r) :
    ∃ θ ∈ Ioo π (2 * π), xc + r * cos θ = f (y₀ + κ * (r * sin θ)) := by
  have hc := (continuous_gap (xc := xc) hr hκ hκr hf).continuousOn (s := Icc π (2 * π))
  have h0 : (0 : ℝ) ∈ Icc (xc + r * cos π - f (y₀ + κ * (r * sin π)))
      (xc + r * cos (2 * π) - f (y₀ + κ * (r * sin (2 * π)))) := by
    rw [cos_pi, sin_pi, cos_two_pi, sin_two_pi]
    simp only [mul_zero, add_zero, mul_neg, mul_one]
    constructor <;> linarith
  obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc (by linarith [pi_pos]) hc h0
  have hθ0' : xc + r * cos θ = f (y₀ + κ * (r * sin θ)) := sub_eq_zero.1 hθ0
  refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, hθ0'⟩
  · rintro rfl
    rw [cos_pi, sin_pi] at hθ0'
    simp only [mul_zero, add_zero, mul_neg, mul_one] at hθ0'
    linarith
  · rintro rfl
    rw [cos_two_pi, sin_two_pi] at hθ0'
    simp only [mul_zero, add_zero, mul_one] at hθ0'
    linarith

/-- If the increments of the difference against the small term dominate, the sign of
`-v T - B` is that of `-v T`. -/
theorem det_sign {v T B : ℝ} (hB : |B| < |v| * |T|) :
    (0 < -v * T - B ↔ v * T < 0) ∧ -v * T - B ≠ 0 := by
  rw [← abs_mul] at hB
  have h1 := le_abs_self B
  have h2 := neg_abs_le B
  rcases lt_or_ge (v * T) 0 with h | h
  · rw [abs_of_neg h] at hB
    exact ⟨⟨fun _ => h, fun _ => by linarith⟩, by intro h0; linarith⟩
  · rw [abs_of_nonneg h] at hB
    exact ⟨⟨fun h0 => by linarith, fun h0 => by linarith⟩, by intro h0; linarith⟩

end Arc

/-! ### Strands in a box -/

/-- The plane curves `(X i, Y i)` are in strand position in the box
`[x₁, x₂] × [y₀ - η, y₀ + η]`: the part of the curves inside the box consists of the `k` graphs
`x = f j y`, `y₀ - η ≤ y ≤ y₀ + η`, the `j`-th on the curve `st j`; the functions `f j` have
increments bounded by `M` times the increment of the variable, take their values strictly
between `x₁` and `x₂` and increase with `j`; and the curve `st j` runs through the box with
increasing ordinate if `ε j = 1` and with decreasing ordinate if `ε j = -1`. -/
structure IsStrandPosition {n : ℕ} (X Y : Fin n → ℝ → ℝ) (x₁ x₂ y₀ η : ℝ) (k : ℕ)
    (st : Fin k → Fin n) (f : Fin k → ℝ → ℝ) (M : ℝ) (ε : Fin k → ℝ) : Prop where
  /-- Different graphs lie on different curves. -/
  injective : Function.Injective st
  /-- A point of a curve in the box lies on one of the graphs. -/
  eq_of_mem : ∀ i θ, X i θ ∈ Icc x₁ x₂ → Y i θ ∈ Icc (y₀ - η) (y₀ + η) →
    ∃ j, i = st j ∧ X i θ = f j (Y i θ)
  /-- The graphs lie on the curves. -/
  exists_eq : ∀ j, ∀ y ∈ Icc (y₀ - η) (y₀ + η), ∃ θ, X (st j) θ = f j y ∧ Y (st j) θ = y
  /-- The functions have bounded increments. -/
  lipschitz : ∀ j, ∀ y ∈ Icc (y₀ - η) (y₀ + η), ∀ y' ∈ Icc (y₀ - η) (y₀ + η),
    |f j y - f j y'| ≤ M * |y - y'|
  /-- The graphs lie strictly between the two vertical sides of the box. -/
  lt : ∀ j, ∀ y ∈ Icc (y₀ - η) (y₀ + η), x₁ < f j y ∧ f j y < x₂
  /-- The graphs are ordered from left to right. -/
  strictMono : ∀ y ∈ Icc (y₀ - η) (y₀ + η), StrictMono fun j => f j y
  /-- The directions are signs. -/
  sign : ∀ j, ε j = 1 ∨ ε j = -1
  /-- The curves run through the box in the given vertical direction. -/
  deriv_pos : ∀ j θ, X (st j) θ ∈ Icc x₁ x₂ → Y (st j) θ ∈ Icc (y₀ - η) (y₀ + η) →
    0 < ε j * deriv (Y (st j)) θ

/-- The graphs of curves in strand position stay at a positive distance from the vertical sides
of the box. -/
theorem IsStrandPosition.exists_margin {n : ℕ} {X Y : Fin n → ℝ → ℝ} {x₁ x₂ y₀ η : ℝ} {k : ℕ}
    {st : Fin k → Fin n} {f : Fin k → ℝ → ℝ} {M : ℝ} {ε : Fin k → ℝ}
    (h : IsStrandPosition X Y x₁ x₂ y₀ η k st f M ε) (hη : 0 ≤ η) :
    ∃ m > 0, ∀ j, ∀ y ∈ Icc (y₀ - η) (y₀ + η), x₁ + m ≤ f j y ∧ f j y ≤ x₂ - m := by
  have hne : (Icc (y₀ - η) (y₀ + η)).Nonempty := ⟨y₀, by constructor <;> linarith⟩
  have hone : ∀ j, ∃ m > 0, ∀ y ∈ Icc (y₀ - η) (y₀ + η), x₁ + m ≤ f j y ∧ f j y ≤ x₂ - m := by
    intro j
    have hc := continuousOn_of_abs_sub_le (h.lipschitz j)
    obtain ⟨y₁, hy₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
    obtain ⟨y₂, hy₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
    refine ⟨min (f j y₁ - x₁) (x₂ - f j y₂), lt_min (by linarith [(h.lt j y₁ hy₁).1])
      (by linarith [(h.lt j y₂ hy₂).2]), fun y hy => ⟨?_, ?_⟩⟩
    · have := isMinOn_iff.1 hmin y hy
      have h1 := min_le_left (f j y₁ - x₁) (x₂ - f j y₂)
      linarith
    · have := isMaxOn_iff.1 hmax y hy
      have h1 := min_le_right (f j y₁ - x₁) (x₂ - f j y₂)
      linarith
  choose m hm hmf using hone
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, fun j => j.elim0⟩
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    refine ⟨Finset.univ.inf' Finset.univ_nonempty m, ?_, fun j y hy => ?_⟩
    · rw [gt_iff_lt, Finset.lt_inf'_iff]
      exact fun j _ => hm j
    · have h1 := Finset.inf'_le m (Finset.mem_univ j)
      have h2 := hmf j y hy
      constructor <;> linarith [h2.1, h2.2]

/-- Curves in strand position stay in strand position when their parameter is rescaled by a
positive factor. -/
theorem IsStrandPosition.comp_mul {n : ℕ} {X Y : Fin n → ℝ → ℝ} {x₁ x₂ y₀ η : ℝ} {k : ℕ}
    {st : Fin k → Fin n} {f : Fin k → ℝ → ℝ} {M : ℝ} {ε : Fin k → ℝ}
    (h : IsStrandPosition X Y x₁ x₂ y₀ η k st f M ε) {c : ℝ} (hc : 0 < c) :
    IsStrandPosition (fun i θ => X i (c * θ)) (fun i θ => Y i (c * θ)) x₁ x₂ y₀ η k st f M ε := by
  refine ⟨h.injective, fun i θ => h.eq_of_mem i (c * θ), fun j y hy => ?_, h.lipschitz, h.lt,
    h.strictMono, h.sign, fun j θ h1 h2 => ?_⟩
  · obtain ⟨θ, h1, h2⟩ := h.exists_eq j y hy
    exact ⟨θ / c, by rw [mul_div_cancel₀ _ hc.ne']; exact h1,
      by rw [mul_div_cancel₀ _ hc.ne']; exact h2⟩
  · have h3 := h.deriv_pos j (c * θ) h1 h2
    have e : deriv (fun θ => Y (st j) (c * θ)) θ = c * deriv (Y (st j)) (c * θ) := by
      rw [deriv_comp_mul_left, smul_eq_mul]
    show 0 < ε j * deriv (fun θ => Y (st j) (c * θ)) θ
    rw [e]
    nlinarith

/-! ### The link of flat curves and a tilted circle -/

/-- The vertical projection of a vector vanishes exactly when its first two coordinates do. -/
theorem vertProj_eq_zero_iff (v : EuclideanSpace ℝ (Fin 3)) :
    vertProj v = 0 ↔ v 0 = 0 ∧ v 1 = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simpa [vertProj] using And.intro h0 h1
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [vertProj, h0, h1]

/-- Two points have the same vertical projection exactly when their first two coordinates
agree. -/
theorem vertProj_eq_vertProj_iff (p q : EuclideanSpace ℝ (Fin 3)) :
    vertProj p = vertProj q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simpa [vertProj] using And.intro h0 h1
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [vertProj, h0, h1]

/-- The determinant of the vertical projections of two vectors. -/
theorem planeDet_vertProj (v w : EuclideanSpace ℝ (Fin 3)) :
    planeDet (vertProj v) (vertProj w) = v 0 * w 1 - v 1 * w 0 := by
  simp [planeDet, vertProj]

/-- The coordinates of the velocity of a component of a link are the derivatives of its
coordinates. -/
theorem hasDerivAt_coord {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (θ : ℝ) (j : Fin 3) : HasDerivAt (fun s => L i s j) (deriv (L i) θ j) θ :=
  Knot.hasDerivAt_euclidean_iff.1 ((L.contDiff i).differentiable (by simp) θ).hasDerivAt j

end ClaspPosition

end Diagram
