/-
The Gauss integrand near a transversal double point: comparison with its linear model.
-/
import Canon.Lemmas.Analysis.GaussLinking.KernelBound

/-!
# The Gauss integrand near a transversal double point

When two curves of a family pass through each other at the parameter `u = 0`, the difference
`r (u, σ, τ)` of their points has a simple zero at the origin: to first order it is the linear map
`u w + σ A - τ B` with `A`, `B` the two velocities and `w` the velocity of separation, three
linearly independent vectors.  The Gauss integrand is then singular at the origin, of the order of
the inverse square of the distance.

This file compares the integrand with that of the linear model, which is `u det (A, B, w)` times
the plane kernel of `Canon/Lemmas/Analysis/GaussLinking/PlaneIntegral.lean`
(`GaussLinking.gaussIntegrand_model`).  The difference is bounded by a constant times the inverse
of the distance to the origin (`GaussLinking.abs_gaussIntegrand_sub_model_le`,
`GaussLinking.exists_bound_gaussIntegrand_sub_model`), hence integrable over a square in `(σ, τ)`
uniformly in `u`, and by dominated convergence its integral over a small square is continuous in
`u` at `u = 0` (`GaussLinking.tendsto_integral_gaussIntegrand_sub_model`).  So the jump of the
Gauss integral across a transversal double point is the jump of the linear model.
-/

open MeasureTheory Set Filter Topology

namespace GaussLinking

/-! ### Norms, determinants and scalar products -/

/-- The Euclidean length of a vector is at most twice its norm. -/
theorem sqrt_dot3_le (d : ℝ × ℝ × ℝ) : Real.sqrt (dot3 d d) ≤ 2 * ‖d‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h := abs_dot3_le d d
  have h2 := le_abs_self (dot3 d d)
  nlinarith [norm_nonneg d]

/-- The determinant is additive in each of its arguments: the difference of two determinants as
a sum of three determinants of differences. -/
theorem det3_sub_det3_telescope (a b r A B L : ℝ × ℝ × ℝ) :
    det3 a b r - det3 A B L = det3 (a - A) b r + det3 A (b - B) r + det3 A B (r - L) := by
  simp only [det3, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The difference of the scalar squares of two vectors. -/
theorem dot3_self_sub_dot3_self (r L : ℝ × ℝ × ℝ) :
    dot3 L L - dot3 r r = dot3 (L - r) (L + r) := by
  simp only [dot3, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  ring

/-! ### The pointwise comparison -/

/-- **Comparison of the Gauss integrand with its linear model.**  If `a`, `b`, `r` are within
`K ρ`, `K ρ`, `K ρ²` of `A`, `B`, `L`, the vectors `A`, `B` have norm at most `K`, and `L`, `r`
have norm between `c ρ` and (for `L`) `K ρ`, with `0 < ρ ≤ 1`, then the Gauss integrand at
`(a, b, r)` differs from `det (A, B, L) / |L|³` by at most a constant times `1 / ρ`. -/
theorem abs_gaussIntegrand_sub_model_le {a b r A B L : ℝ × ℝ × ℝ} {K c ρ : ℝ} (hc : 0 < c)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : ‖a - A‖ ≤ K * ρ) (hb : ‖b - B‖ ≤ K * ρ)
    (hr : ‖r - L‖ ≤ K * ρ ^ 2) (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K) (hL : ‖L‖ ≤ K * ρ)
    (hcL : c * ρ ≤ ‖L‖) (hcr : c * ρ ≤ ‖r‖) :
    |gaussIntegrand a b r - det3 A B L / Real.sqrt (dot3 L L) ^ 3|
      ≤ (42 * K ^ 3 / c ^ 3 + 756 * K ^ 7 / c ^ 7) / ρ := by
  have hK : 0 ≤ K := le_trans (norm_nonneg _) hA
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
  -- norms of `b` and `r`
  have hb' : ‖b‖ ≤ 2 * K := by
    have : ‖b‖ ≤ ‖b - B‖ + ‖B‖ := by simpa using norm_add_le (b - B) B
    nlinarith
  have hr' : ‖r‖ ≤ 2 * K * ρ := by
    have : ‖r‖ ≤ ‖r - L‖ + ‖L‖ := by simpa using norm_add_le (r - L) L
    nlinarith
  -- the numerators
  have hN : |det3 a b r - det3 A B L| ≤ 42 * K ^ 3 * ρ ^ 2 := by
    rw [det3_sub_det3_telescope]
    have h1 : |det3 (a - A) b r| ≤ 6 * (K * ρ) * (2 * K) * (2 * K * ρ) :=
      (abs_det3_le _ _ _).trans (by gcongr)
    have h2 : |det3 A (b - B) r| ≤ 6 * K * (K * ρ) * (2 * K * ρ) :=
      (abs_det3_le _ _ _).trans (by gcongr)
    have h3 : |det3 A B (r - L)| ≤ 6 * K * K * (K * ρ ^ 2) :=
      (abs_det3_le _ _ _).trans (by gcongr)
    calc |det3 (a - A) b r + det3 A (b - B) r + det3 A B (r - L)|
        ≤ |det3 (a - A) b r| + |det3 A (b - B) r| + |det3 A B (r - L)| := abs_add_three _ _ _
      _ ≤ 6 * (K * ρ) * (2 * K) * (2 * K * ρ) + 6 * K * (K * ρ) * (2 * K * ρ)
          + 6 * K * K * (K * ρ ^ 2) := by linarith
      _ = 42 * K ^ 3 * ρ ^ 2 := by ring
  have hN0 : |det3 A B L| ≤ 6 * K ^ 3 * ρ := by
    calc |det3 A B L| ≤ 6 * ‖A‖ * ‖B‖ * ‖L‖ := abs_det3_le _ _ _
      _ ≤ 6 * K * K * (K * ρ) := by gcongr
      _ = 6 * K ^ 3 * ρ := by ring
  -- the Euclidean lengths
  set x := Real.sqrt (dot3 r r) with hx
  set y := Real.sqrt (dot3 L L) with hy
  have hcρ : 0 < c * ρ := mul_pos hc hρ
  have hxl : c * ρ ≤ x := hcr.trans (norm_le_sqrt_dot3 r)
  have hyl : c * ρ ≤ y := hcL.trans (norm_le_sqrt_dot3 L)
  have hxu : x ≤ 4 * K * ρ := (sqrt_dot3_le r).trans (by linarith)
  have hyu : y ≤ 2 * K * ρ := (sqrt_dot3_le L).trans (by linarith)
  have hx0 : 0 < x := lt_of_lt_of_le hcρ hxl
  have hy0 : 0 < y := lt_of_lt_of_le hcρ hyl
  have hx2 : x ^ 2 = dot3 r r := Real.sq_sqrt (Real.sqrt_pos.mp hx0).le
  have hy2 : y ^ 2 = dot3 L L := Real.sq_sqrt (Real.sqrt_pos.mp hy0).le
  have hsq : |y ^ 2 - x ^ 2| ≤ 9 * K ^ 2 * ρ ^ 3 := by
    rw [hx2, hy2, dot3_self_sub_dot3_self]
    have h1 : ‖L - r‖ ≤ K * ρ ^ 2 := by rwa [norm_sub_rev]
    have h2 : ‖L + r‖ ≤ 3 * K * ρ := (norm_add_le _ _).trans (by linarith)
    calc |dot3 (L - r) (L + r)| ≤ 3 * ‖L - r‖ * ‖L + r‖ := abs_dot3_le _ _
      _ ≤ 3 * (K * ρ ^ 2) * (3 * K * ρ) := by gcongr
      _ = 9 * K ^ 2 * ρ ^ 3 := by ring
  have hyx : |y - x| * (2 * c * ρ) ≤ 9 * K ^ 2 * ρ ^ 3 := by
    have h1 : |y ^ 2 - x ^ 2| = |y - x| * (y + x) := by
      rw [show y ^ 2 - x ^ 2 = (y - x) * (y + x) by ring, abs_mul,
        abs_of_pos (show (0:ℝ) < y + x by linarith)]
    rw [h1] at hsq
    have h2 : |y - x| * (2 * c * ρ) ≤ |y - x| * (y + x) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have hcube : |y ^ 3 - x ^ 3| * (2 * c * ρ) ≤ 9 * K ^ 2 * ρ ^ 3 * (28 * K ^ 2 * ρ ^ 2) := by
    have h1 : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + y * x + x ^ 2) := by ring
    have h2 : 0 ≤ y ^ 2 + y * x + x ^ 2 := by positivity
    have h3 : y ^ 2 + y * x + x ^ 2 ≤ 28 * K ^ 2 * ρ ^ 2 := by
      have hKρ : 0 ≤ K * ρ := mul_nonneg hK hρ.le
      nlinarith [mul_le_mul hyu hxu hx0.le (by linarith : (0:ℝ) ≤ 2 * K * ρ),
        mul_le_mul hyu hyu hy0.le (by linarith : (0:ℝ) ≤ 2 * K * ρ),
        mul_le_mul hxu hxu hx0.le (by linarith : (0:ℝ) ≤ 4 * K * ρ)]
    rw [h1, abs_mul, abs_of_nonneg h2]
    calc |y - x| * (y ^ 2 + y * x + x ^ 2) * (2 * c * ρ)
        = (|y - x| * (2 * c * ρ)) * (y ^ 2 + y * x + x ^ 2) := by ring
      _ ≤ (9 * K ^ 2 * ρ ^ 3) * (28 * K ^ 2 * ρ ^ 2) :=
          mul_le_mul hyx h3 h2 (by positivity)
  -- assembling
  have hx3 : (c * ρ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hcρ.le hxl 3
  have hy3 : (c * ρ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hcρ.le hyl 3
  have hsplit : gaussIntegrand a b r - det3 A B L / y ^ 3
      = (det3 a b r - det3 A B L) / x ^ 3 + det3 A B L * (y ^ 3 - x ^ 3) / (x ^ 3 * y ^ 3) := by
    unfold gaussIntegrand
    rw [← hx]
    field_simp
    ring
  rw [hsplit]
  have hT1 : |(det3 a b r - det3 A B L) / x ^ 3| ≤ 42 * K ^ 3 / c ^ 3 / ρ := by
    rw [abs_div, abs_of_pos (pow_pos hx0 3)]
    calc |det3 a b r - det3 A B L| / x ^ 3 ≤ 42 * K ^ 3 * ρ ^ 2 / (c * ρ) ^ 3 :=
          div_le_div₀ (by positivity) hN (by positivity) hx3
      _ = 42 * K ^ 3 / c ^ 3 / ρ := by field_simp
  have hT2 : |det3 A B L * (y ^ 3 - x ^ 3) / (x ^ 3 * y ^ 3)| ≤ 756 * K ^ 7 / c ^ 7 / ρ := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos (pow_pos hx0 3) (pow_pos hy0 3))]
    have hnum : |det3 A B L| * |y ^ 3 - x ^ 3| * (2 * c * ρ)
        ≤ 6 * K ^ 3 * ρ * (9 * K ^ 2 * ρ ^ 3 * (28 * K ^ 2 * ρ ^ 2)) := by
      calc |det3 A B L| * |y ^ 3 - x ^ 3| * (2 * c * ρ)
          = |det3 A B L| * (|y ^ 3 - x ^ 3| * (2 * c * ρ)) := by ring
        _ ≤ 6 * K ^ 3 * ρ * (9 * K ^ 2 * ρ ^ 3 * (28 * K ^ 2 * ρ ^ 2)) :=
            mul_le_mul hN0 hcube (by positivity) (by positivity)
    have hden : (c * ρ) ^ 3 * (c * ρ) ^ 3 ≤ x ^ 3 * y ^ 3 :=
      mul_le_mul hx3 hy3 (by positivity) (by positivity)
    have hnum' : |det3 A B L| * |y ^ 3 - x ^ 3|
        ≤ 6 * K ^ 3 * ρ * (9 * K ^ 2 * ρ ^ 3 * (28 * K ^ 2 * ρ ^ 2)) / (2 * c * ρ) := by
      rw [le_div_iff₀ (by positivity)]
      exact hnum
    calc |det3 A B L| * |y ^ 3 - x ^ 3| / (x ^ 3 * y ^ 3)
        ≤ (6 * K ^ 3 * ρ * (9 * K ^ 2 * ρ ^ 3 * (28 * K ^ 2 * ρ ^ 2)) / (2 * c * ρ))
            / ((c * ρ) ^ 3 * (c * ρ) ^ 3) :=
          div_le_div₀ (by positivity) hnum' (by positivity) hden
      _ = 756 * K ^ 7 / c ^ 7 / ρ := by field_simp; ring
  calc |(det3 a b r - det3 A B L) / x ^ 3 + det3 A B L * (y ^ 3 - x ^ 3) / (x ^ 3 * y ^ 3)|
      ≤ |(det3 a b r - det3 A B L) / x ^ 3| + |det3 A B L * (y ^ 3 - x ^ 3) / (x ^ 3 * y ^ 3)| :=
        abs_add_le _ _
    _ ≤ 42 * K ^ 3 / c ^ 3 / ρ + 756 * K ^ 7 / c ^ 7 / ρ := add_le_add hT1 hT2
    _ = (42 * K ^ 3 / c ^ 3 + 756 * K ^ 7 / c ^ 7) / ρ := by ring

/-! ### The linear model -/

/-- For linearly independent `A`, `B`, `w` of norm at most `K`, the vector `u w + σ A - τ B` is
bounded below by a multiple of `|u| + |σ| + |τ|`. -/
theorem det3_mul_le_norm_plane {A B w : ℝ × ℝ × ℝ} {K : ℝ} (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K)
    (hw : ‖w‖ ≤ K) (u σ τ : ℝ) :
    |det3 A B w| * (|u| + |σ| + |τ|) ≤ 18 * K ^ 2 * ‖u • w + σ • A - τ • B‖ := by
  have hK : 0 ≤ K := le_trans (norm_nonneg _) hA
  set L := u • w + σ • A - τ • B with hL
  have e1 : det3 A B L = u * det3 A B w := by
    simp only [hL, det3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have e2 : det3 L B w = σ * det3 A B w := by
    simp only [hL, det3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have e3 : det3 A L w = -τ * det3 A B w := by
    simp only [hL, det3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have h1 : |u| * |det3 A B w| ≤ 6 * K ^ 2 * ‖L‖ := by
    rw [← abs_mul, ← e1]
    calc |det3 A B L| ≤ 6 * ‖A‖ * ‖B‖ * ‖L‖ := abs_det3_le _ _ _
      _ ≤ 6 * K * K * ‖L‖ := by gcongr
      _ = 6 * K ^ 2 * ‖L‖ := by ring
  have h2 : |σ| * |det3 A B w| ≤ 6 * K ^ 2 * ‖L‖ := by
    rw [← abs_mul, ← e2]
    calc |det3 L B w| ≤ 6 * ‖L‖ * ‖B‖ * ‖w‖ := abs_det3_le _ _ _
      _ ≤ 6 * ‖L‖ * K * K := by gcongr
      _ = 6 * K ^ 2 * ‖L‖ := by ring
  have h3 : |τ| * |det3 A B w| ≤ 6 * K ^ 2 * ‖L‖ := by
    rw [← abs_neg τ, ← abs_mul, ← e3]
    calc |det3 A L w| ≤ 6 * ‖A‖ * ‖L‖ * ‖w‖ := abs_det3_le _ _ _
      _ ≤ 6 * K * ‖L‖ * K := by gcongr
      _ = 6 * K ^ 2 * ‖L‖ := by ring
  nlinarith

/-- The linear model of the Gauss integrand near a transversal double point: it is `u det (A, B,
w)` times the plane kernel of `Canon/Lemmas/Analysis/GaussLinking/PlaneIntegral.lean`. -/
theorem gaussIntegrand_model (A B w : ℝ × ℝ × ℝ) (u : ℝ) (p : ℝ × ℝ) :
    gaussIntegrand A B (u • w + p.1 • A - p.2 • B)
      = u * det3 A B w * planeKernel A (-B) (u • w) p := by
  have e1 : det3 A B (u • w + p.1 • A - p.2 • B) = u * det3 A B w := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have e2 : u • w + p.1 • A + p.2 • -B = u • w + p.1 • A - p.2 • B := by
    rw [smul_neg, sub_eq_add_neg]
  unfold gaussIntegrand planeKernel
  rw [e1, e2]
  ring

/-! ### Measurability, continuity and the dominating function -/

/-- The Gauss integrand of measurable functions is measurable. -/
theorem measurable_gaussIntegrand_comp {X : Type*} [MeasurableSpace X] {f g h : X → ℝ × ℝ × ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => gaussIntegrand (f x) (g x) (h x) := by
  have f1 := hf.fst; have f2 := hf.snd.fst; have f3 := hf.snd.snd
  have g1 := hg.fst; have g2 := hg.snd.fst; have g3 := hg.snd.snd
  have h1 := hh.fst; have h2 := hh.snd.fst; have h3 := hh.snd.snd
  unfold gaussIntegrand det3 dot3
  refine Measurable.div ?_ ?_
  · exact ((f1.mul ((g2.mul h3).sub (g3.mul h2))).sub (f2.mul ((g1.mul h3).sub (g3.mul h1)))).add
      (f3.mul ((g1.mul h2).sub (g2.mul h1)))
  · exact (((h1.mul h1).add (h2.mul h2)).add (h3.mul h3)).sqrt.pow_const 3

/-- The Gauss integrand is continuous where its third argument does not vanish. -/
theorem continuousAt_gaussIntegrand_comp {X : Type*} [TopologicalSpace X] {f g h : X → ℝ × ℝ × ℝ}
    {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hh : ContinuousAt h x)
    (h0 : h x ≠ 0) : ContinuousAt (fun x => gaussIntegrand (f x) (g x) (h x)) x := by
  have f1 := hf.fst; have f2 := hf.snd.fst; have f3 := hf.snd.snd
  have g1 := hg.fst; have g2 := hg.snd.fst; have g3 := hg.snd.snd
  have h1 := hh.fst; have h2 := hh.snd.fst; have h3 := hh.snd.snd
  unfold gaussIntegrand det3 dot3
  refine ContinuousAt.div ?_ ?_ ?_
  · exact ((f1.mul ((g2.mul h3).sub (g3.mul h2))).sub (f2.mul ((g1.mul h3).sub (g3.mul h1)))).add
      (f3.mul ((g1.mul h2).sub (g2.mul h1)))
  · exact (Real.continuous_sqrt.continuousAt.comp
      (((h1.mul h1).add (h2.mul h2)).add (h3.mul h3))).pow 3
  · have := dot3_self_pos h0
    unfold dot3 at this
    exact (pow_pos (Real.sqrt_pos.mpr this) 3).ne'

/-- The function `|x| ^ (-1/2)` is integrable on every bounded interval. -/
theorem integrableOn_abs_rpow_neg_half (δ : ℝ) :
    IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2) : ℝ)) (Icc (-δ) δ) := by
  have h0 : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 2) : ℝ)) volume 0 c := by
    intro c hc
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c)
      (r := (-(1 / 2) : ℝ)) (by norm_num)
    refine h.congr ?_
    rw [uIoc_of_le hc]
    intro x hx
    simp [abs_of_pos hx.1]
  rcases le_or_gt 0 δ with hδ | hδ
  · have h1 := h0 δ hδ
    have h2 : IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 2) : ℝ)) volume (-δ) 0 := by
      rw [IntervalIntegrable.iff_comp_neg]
      simpa using h1.symm
    have h3 := h2.trans h1
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at h3
    exact h3
  · rw [Icc_eq_empty (by linarith)]
    exact integrableOn_empty

/-- For positive `s`, `t`: `1 / (s + t) ≤ (1/2) s ^ (-1/2) t ^ (-1/2)`. -/
theorem one_div_add_le_rpow {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    1 / (s + t) ≤ 1 / 2 * (s ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) := by
  have e : ∀ x : ℝ, 0 < x → x ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt x := by
    intro x hx
    rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow, one_div (x ^ (1 / 2 : ℝ))]
  rw [e s hs, e t ht]
  have h1 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h2 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h3 : 2 * (Real.sqrt s * Real.sqrt t) ≤ s + t := by
    nlinarith [sq_nonneg (Real.sqrt s - Real.sqrt t), Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]
  have h4 : 1 / 2 * (1 / Real.sqrt s * (1 / Real.sqrt t))
      = 1 / (2 * (Real.sqrt s * Real.sqrt t)) := by
    field_simp
  rw [h4]
  exact one_div_le_one_div_of_le (by positivity) h3

/-! ### The comparison on a cube and the limit of the integrals -/

variable {A B w : ℝ × ℝ × ℝ} {α β : ℝ → ℝ → ℝ × ℝ × ℝ} {r : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ} {K δ : ℝ}

/-- **Pointwise comparison near a transversal double point.**  Let `r (u, σ, τ)` agree to second
order at the origin with the linear map `u w + σ A - τ B`, where `A`, `B`, `w` are linearly
independent, and let `α (u, σ)`, `β (u, τ)` agree to first order with `A`, `B`.  Then on a small
cube `r` vanishes only at the origin, and the Gauss integrand of `(α, β, r)` differs from that of
the linear model `(A, B, u w + σ A - τ B)` by at most a constant times
`1 / (|u| + |σ| + |τ|)`. -/
theorem exists_bound_gaussIntegrand_sub_model (hD : det3 A B w ≠ 0) (hδ : 0 < δ)
    (hα : ∀ u σ, |u| ≤ δ → |σ| ≤ δ → ‖α u σ - A‖ ≤ K * (|u| + |σ|))
    (hβ : ∀ u τ, |u| ≤ δ → |τ| ≤ δ → ‖β u τ - B‖ ≤ K * (|u| + |τ|))
    (hr : ∀ u σ τ, |u| ≤ δ → |σ| ≤ δ → |τ| ≤ δ →
      ‖r u σ τ - (u • w + σ • A - τ • B)‖ ≤ K * (|u| + |σ| + |τ|) ^ 2) :
    ∃ η > 0, ∃ c > 0, ∃ C, 0 ≤ C ∧ η ≤ δ ∧ ∀ u σ τ, |u| ≤ η → |σ| ≤ η → |τ| ≤ η →
      0 < |u| + |σ| + |τ| →
        c * (|u| + |σ| + |τ|) ≤ ‖r u σ τ‖ ∧ c * (|u| + |σ| + |τ|) ≤ ‖u • w + σ • A - τ • B‖ ∧
        |gaussIntegrand (α u σ) (β u τ) (r u σ τ) - gaussIntegrand A B (u • w + σ • A - τ • B)|
          ≤ C / (|u| + |σ| + |τ|) := by
  set K₁ : ℝ := max |K| (max ‖A‖ (max ‖B‖ ‖w‖)) + 1 with hK₁
  have hK₁K : |K| ≤ K₁ := (le_max_left _ _).trans (by linarith)
  have hK₁A : ‖A‖ ≤ K₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith)
  have hK₁B : ‖B‖ ≤ K₁ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (by linarith)
  have hK₁w : ‖w‖ ≤ K₁ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (by linarith)
  have hK₁1 : 1 ≤ K₁ := by
    have : 0 ≤ max |K| (max ‖A‖ (max ‖B‖ ‖w‖)) := (abs_nonneg K).trans (le_max_left _ _)
    linarith
  have hK₁0 : 0 < K₁ := by linarith
  have hDpos : 0 < |det3 A B w| := abs_pos.mpr hD
  set c₀ : ℝ := |det3 A B w| / (18 * K₁ ^ 2) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set η : ℝ := min δ (min (1 / 3) (c₀ / (6 * K₁))) with hη
  have hηpos : 0 < η := by
    refine lt_min hδ (lt_min (by norm_num) (by positivity))
  have hηδ : η ≤ δ := min_le_left _ _
  have hη3 : η ≤ 1 / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hηc : η ≤ c₀ / (6 * K₁) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hηpos, c₀ / 2, by positivity,
    42 * K₁ ^ 3 / (c₀ / 2) ^ 3 + 756 * K₁ ^ 7 / (c₀ / 2) ^ 7, by positivity, hηδ, ?_⟩
  intro u σ τ hu hσ hτ hρ
  set ρ : ℝ := |u| + |σ| + |τ| with hρdef
  have hρ1 : ρ ≤ 1 := by linarith
  have hρη : ρ ≤ 3 * η := by linarith
  have hKρ : K₁ * ρ ≤ c₀ / 2 := by
    have h1 : K₁ * ρ ≤ K₁ * (3 * η) := mul_le_mul_of_nonneg_left hρη hK₁0.le
    have h2 : K₁ * (3 * (c₀ / (6 * K₁))) = c₀ / 2 := by field_simp; ring
    have h3 : K₁ * (3 * η) ≤ K₁ * (3 * (c₀ / (6 * K₁))) := by gcongr
    linarith
  set L : ℝ × ℝ × ℝ := u • w + σ • A - τ • B with hLdef
  have hKle : ∀ x : ℝ, 0 ≤ x → x ≤ ρ → K * x ≤ K₁ * ρ := by
    intro x hx hxρ
    calc K * x ≤ |K| * x := mul_le_mul_of_nonneg_right (le_abs_self K) hx
      _ ≤ K₁ * ρ := mul_le_mul hK₁K hxρ hx hK₁0.le
  have ha : ‖α u σ - A‖ ≤ K₁ * ρ :=
    (hα u σ (hu.trans hηδ) (hσ.trans hηδ)).trans
      (hKle _ (by positivity) (by simp only [hρdef]; linarith [abs_nonneg τ]))
  have hb : ‖β u τ - B‖ ≤ K₁ * ρ :=
    (hβ u τ (hu.trans hηδ) (hτ.trans hηδ)).trans
      (hKle _ (by positivity) (by simp only [hρdef]; linarith [abs_nonneg σ]))
  have hrr : ‖r u σ τ - L‖ ≤ K₁ * ρ ^ 2 := by
    refine (hr u σ τ (hu.trans hηδ) (hσ.trans hηδ) (hτ.trans hηδ)).trans ?_
    calc K * ρ ^ 2 ≤ |K| * ρ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ K₁ * ρ ^ 2 := mul_le_mul_of_nonneg_right hK₁K (by positivity)
  have hLu : ‖L‖ ≤ K₁ * ρ := by
    calc ‖L‖ ≤ ‖u • w‖ + ‖σ • A‖ + ‖τ • B‖ := by
          simp only [hLdef]
          exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = |u| * ‖w‖ + |σ| * ‖A‖ + |τ| * ‖B‖ := by simp [norm_smul]
      _ ≤ |u| * K₁ + |σ| * K₁ + |τ| * K₁ := by gcongr
      _ = K₁ * ρ := by simp only [hρdef]; ring
  have hLl : c₀ * ρ ≤ ‖L‖ := by
    have h := det3_mul_le_norm_plane hK₁A hK₁B hK₁w u σ τ
    have h2 : c₀ * ρ = |det3 A B w| * ρ / (18 * K₁ ^ 2) := by simp only [hc₀]; ring
    rw [h2, div_le_iff₀ (by positivity)]
    linarith
  have hrl : c₀ / 2 * ρ ≤ ‖r u σ τ‖ := by
    have h1 : ‖L‖ ≤ ‖r u σ τ‖ + ‖r u σ τ - L‖ := by
      have := norm_sub_le (r u σ τ) (r u σ τ - L)
      simpa using this
    have h2 : K₁ * ρ ^ 2 ≤ c₀ / 2 * ρ := by
      have : K₁ * ρ ^ 2 = (K₁ * ρ) * ρ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hKρ hρ.le
    linarith
  refine ⟨hrl, by linarith [mul_pos hc₀pos hρ], ?_⟩
  have key := abs_gaussIntegrand_sub_model_le (c := c₀ / 2) (by positivity) hρ hρ1 ha hb hrr hK₁A
    hK₁B hLu
    (by linarith [mul_pos hc₀pos hρ]) hrl
  exact key

/-- **The regular part of the Gauss integral near a transversal double point.**  Under the
hypotheses of `exists_bound_gaussIntegrand_sub_model` and continuity of `α`, `β`, `r`, on every
small enough square `|σ|, |τ| ≤ δ'` the integral of the difference between the Gauss integrand of
`(α u, β u, r u)` and that of the linear model `(A, B, u w + σ A - τ B)` is continuous in `u` at
`u = 0`, where the model integrand vanishes identically.  So this difference has the same limit
from both sides: the jump of the Gauss integral is the jump of the linear model. -/
theorem tendsto_integral_gaussIntegrand_sub_model (hD : det3 A B w ≠ 0) (hδ : 0 < δ)
    (hαc : Continuous fun q : ℝ × ℝ => α q.1 q.2) (hβc : Continuous fun q : ℝ × ℝ => β q.1 q.2)
    (hrc : Continuous fun q : ℝ × ℝ × ℝ => r q.1 q.2.1 q.2.2)
    (hα : ∀ u σ, |u| ≤ δ → |σ| ≤ δ → ‖α u σ - A‖ ≤ K * (|u| + |σ|))
    (hβ : ∀ u τ, |u| ≤ δ → |τ| ≤ δ → ‖β u τ - B‖ ≤ K * (|u| + |τ|))
    (hr : ∀ u σ τ, |u| ≤ δ → |σ| ≤ δ → |τ| ≤ δ →
      ‖r u σ τ - (u • w + σ • A - τ • B)‖ ≤ K * (|u| + |σ| + |τ|) ^ 2) :
    ∃ η > 0, η ≤ δ ∧ ∀ δ', 0 < δ' → δ' ≤ η →
      Tendsto (fun u : ℝ => ∫ p in Icc (-δ') δ' ×ˢ Icc (-δ') δ',
          (gaussIntegrand (α u p.1) (β u p.2) (r u p.1 p.2)
            - gaussIntegrand A B (u • w + p.1 • A - p.2 • B)))
        (𝓝 0)
        (𝓝 (∫ p in Icc (-δ') δ' ×ˢ Icc (-δ') δ',
          gaussIntegrand (α 0 p.1) (β 0 p.2) (r 0 p.1 p.2))) := by
  obtain ⟨η, hη, c, hc, C, hC, hηδ, hest⟩ := exists_bound_gaussIntegrand_sub_model hD hδ hα hβ hr
  refine ⟨η, hη, hηδ, fun δ' hδ' hδ'η => ?_⟩
  set Q : Set (ℝ × ℝ) := Icc (-δ') δ' ×ˢ Icc (-δ') δ' with hQ
  set F : ℝ → ℝ × ℝ → ℝ := fun u p => gaussIntegrand (α u p.1) (β u p.2) (r u p.1 p.2)
    - gaussIntegrand A B (u • w + p.1 • A - p.2 • B) with hF
  set bound : ℝ × ℝ → ℝ := fun p => C / 2 * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(1 / 2) : ℝ))
    with hbound
  -- the limit function
  have hF0 : (fun p : ℝ × ℝ => gaussIntegrand (α 0 p.1) (β 0 p.2) (r 0 p.1 p.2)) = F 0 := by
    funext p
    simp only [hF]
    rw [gaussIntegrand_model]
    simp
  rw [hF0]
  -- almost every point of the square is off the axes
  have hae : ∀ᵐ p ∂(volume.restrict Q), p ∈ Q ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    have h1 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
    have h2 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc),
      ae_restrict_of_ae h1, ae_restrict_of_ae h2] with p hp h1 h2
    exact ⟨hp, h1, h2⟩
  have hmemQ : ∀ p : ℝ × ℝ, p ∈ Q → |p.1| ≤ η ∧ |p.2| ≤ η := by
    intro p hp
    obtain ⟨h1, h2⟩ := hp
    exact ⟨(abs_le.mpr ⟨h1.1, h1.2⟩).trans hδ'η, (abs_le.mpr ⟨h2.1, h2.2⟩).trans hδ'η⟩
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · -- measurability
    refine Eventually.of_forall fun u => Measurable.aestronglyMeasurable ?_
    change Measurable fun p : ℝ × ℝ => gaussIntegrand (α u p.1) (β u p.2) (r u p.1 p.2)
      - gaussIntegrand A B (u • w + p.1 • A - p.2 • B)
    refine Measurable.sub ?_ ?_
    · refine measurable_gaussIntegrand_comp ?_ ?_ ?_
      · exact (hαc.comp (continuous_const.prodMk continuous_fst)).measurable
      · exact (hβc.comp (continuous_const.prodMk continuous_snd)).measurable
      · exact (hrc.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).measurable
    · refine measurable_gaussIntegrand_comp measurable_const measurable_const ?_
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => u • w + p.1 • A - p.2 • B).measurable
  · -- domination
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with u hu
    have hu' : |u| ≤ η := by
      have : |u| < η := by simpa [Real.dist_eq] using hu
      exact this.le
    filter_upwards [hae] with p hp
    obtain ⟨hpQ, hp1, hp2⟩ := hp
    obtain ⟨hσ, hτ⟩ := hmemQ p hpQ
    have hs : 0 < |p.1| := abs_pos.mpr hp1
    have ht : 0 < |p.2| := abs_pos.mpr hp2
    have hρ : 0 < |u| + |p.1| + |p.2| := by positivity
    obtain ⟨-, -, h3⟩ := hest u p.1 p.2 hu' hσ hτ hρ
    rw [Real.norm_eq_abs]
    calc |F u p| ≤ C / (|u| + |p.1| + |p.2|) := h3
      _ ≤ C / (|p.1| + |p.2|) := by
          apply div_le_div_of_nonneg_left hC (by positivity)
          linarith [abs_nonneg u]
      _ = C * (1 / (|p.1| + |p.2|)) := by ring
      _ ≤ C * (1 / 2 * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(1 / 2) : ℝ))) :=
          mul_le_mul_of_nonneg_left (one_div_add_le_rpow hs ht) hC
      _ = bound p := by simp only [hbound]; ring
  · -- integrability of the bound
    have hμ : (volume : Measure (ℝ × ℝ)).restrict Q
        = ((volume : Measure ℝ).restrict (Icc (-δ') δ')).prod
          ((volume : Measure ℝ).restrict (Icc (-δ') δ')) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hμ]
    exact (Integrable.mul_prod (integrableOn_abs_rpow_neg_half δ')
      (integrableOn_abs_rpow_neg_half δ')).const_mul (C / 2)
  · -- pointwise convergence
    filter_upwards [hae] with p hp
    obtain ⟨hpQ, hp1, hp2⟩ := hp
    obtain ⟨hσ, hτ⟩ := hmemQ p hpQ
    have hρ : 0 < |(0 : ℝ)| + |p.1| + |p.2| := by
      have := abs_pos.mpr hp1
      positivity
    obtain ⟨h1, h2, -⟩ := hest 0 p.1 p.2 (by simpa using hη.le) hσ hτ hρ
    have hcρ : 0 < c * (|(0 : ℝ)| + |p.1| + |p.2|) := mul_pos hc hρ
    have hr0 : r 0 p.1 p.2 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      linarith
    have hL0 : (0 : ℝ) • w + p.1 • A - p.2 • B ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h2
      linarith
    have hc1 : ContinuousAt (fun u : ℝ => gaussIntegrand (α u p.1) (β u p.2) (r u p.1 p.2)) 0 := by
      refine continuousAt_gaussIntegrand_comp ?_ ?_ ?_ hr0
      · exact (hαc.comp (continuous_id.prodMk continuous_const)).continuousAt
      · exact (hβc.comp (continuous_id.prodMk continuous_const)).continuousAt
      · exact (hrc.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hc2 : ContinuousAt (fun u : ℝ => gaussIntegrand A B (u • w + p.1 • A - p.2 • B)) 0 := by
      refine continuousAt_gaussIntegrand_comp continuousAt_const continuousAt_const ?_ hL0
      exact (by fun_prop : Continuous fun u : ℝ => u • w + p.1 • A - p.2 • B).continuousAt
    exact (hc1.sub hc2).tendsto

end GaussLinking
