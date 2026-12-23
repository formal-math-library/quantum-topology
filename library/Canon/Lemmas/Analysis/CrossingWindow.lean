/-
The window of a transversal crossing in a family of plane curves, to first order.
-/
import Mathlib

/-!
# The window of a transversal crossing

Let `F = (X, Y)` be a map of the plane of the parameters `(s, t)` to the plane, continuously
differentiable near a point `(s₀, t₀)` at which it vanishes: the curve `F (s, ·)` of the family
passes through the origin at the time `s₀`, at the parameter `t₀`. Suppose that the crossing is
transversal: the derivative `a` of `X` along `t` does not vanish at `(s₀, t₀)`, and neither does
the determinant `Δ` of the derivatives of `F` along `t` and along `s`.

`CrossingWindow.exists_window` says that for every small `r > 0` the curves of the times within
`2 c r` of `s₀` cross the strip `|X| ≤ r` on the window `|t - t₀| ≤ C r` of their parameters:
`X` is strictly monotone there, and on a fixed larger interval `|t - t₀| ≤ η`; it reaches `-r`
and `r` at the two ends of the window; `|Y| ≤ L r` on the window; and over the middle
`|X| ≤ r / 16` of the strip the curve of the time `s₀ - c r` lies on one side of the axis
`Y = 0` and the curve of the time `s₀ + c r` on the other side. The constants `c`, `C`, `L`,
`η` do not depend on `r`, and `c` can be taken as large as one likes.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace CrossingWindow

/-- Two real numbers whose difference is smaller than the second one have a positive
product. -/
theorem mul_pos_of_abs_sub_lt {u v : ℝ} (h : |u - v| < |v|) : 0 < u * v := by
  have h1 : u * v = v ^ 2 + (u - v) * v := by ring
  have h2 : |(u - v) * v| < v ^ 2 := by
    rw [abs_mul, ← sq_abs v, sq]
    exact mul_lt_mul_of_pos_right h (lt_of_le_of_lt (abs_nonneg _) h)
  rw [h1]
  linarith [neg_abs_le ((u - v) * v)]

/-- The first-order estimate of a map of the plane at a point where it vanishes, in
coordinates. -/
theorem exists_forall_abs_sub_le {F : ℝ × ℝ → ℝ × ℝ} {s₀ t₀ a b p q : ℝ}
    (hF : DifferentiableAt ℝ F (s₀, t₀)) (h0 : F (s₀, t₀) = 0)
    (hab : fderiv ℝ F (s₀, t₀) (0, 1) = (a, b)) (hpq : fderiv ℝ F (s₀, t₀) (1, 0) = (p, q))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t : ℝ, |s - s₀| < δ → |t - t₀| < δ →
      |(F (s, t)).1 - (p * (s - s₀) + a * (t - t₀))| ≤ ε * (|s - s₀| + |t - t₀|) ∧
        |(F (s, t)).2 - (q * (s - s₀) + b * (t - t₀))| ≤ ε * (|s - s₀| + |t - t₀|) := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hF.hasFDerivAt.isLittleO.bound hε)
  refine ⟨δ, hδ, fun s t hs ht => ?_⟩
  have hdist : dist (s, t) (s₀, t₀) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq])
  have h := hδ' hdist
  have hlin : fderiv ℝ F (s₀, t₀) ((s, t) - (s₀, t₀)) =
      (p * (s - s₀) + a * (t - t₀), q * (s - s₀) + b * (t - t₀)) := by
    have e : ((s, t) - (s₀, t₀) : ℝ × ℝ) =
        (s - s₀) • ((1 : ℝ), (0 : ℝ)) + (t - t₀) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, hab, hpq]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  rw [h0, sub_zero, hlin] at h
  have hn : ‖((s, t) - (s₀, t₀) : ℝ × ℝ)‖ ≤ |s - s₀| + |t - t₀| := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have h' := h.trans (mul_le_mul_of_nonneg_left hn hε.le)
  exact ⟨(norm_fst_le _).trans h', (norm_snd_le _).trans h'⟩

/-- The end of the window, to first order: a number within `r / 16` of
`p ς + a (C r)`, where `|ς| ≤ 2 c r` and `C |a| = 2 + 2 c |p|`, is at least `r` in the direction
of the sign `e` of `a`. -/
theorem le_of_abs_sub_le {a p e c C r X ς : ℝ} (he : e = 1 ∨ e = -1) (hea : e * a = |a|)
    (hCa : C * |a| = 2 + 2 * c * |p|) (hr : 0 < r) (hς : |ς| ≤ 2 * c * r)
    (hX : |X - (p * ς + a * (C * r))| ≤ r / 16) : r ≤ e * X := by
  have hps : |p * ς| ≤ 2 * c * |p| * r := by
    rw [abs_mul]
    calc |p| * |ς| ≤ |p| * (2 * c * r) := mul_le_mul_of_nonneg_left hς (abs_nonneg _)
      _ = 2 * c * |p| * r := by ring
  have hps' := abs_le.1 hps
  have hX' := abs_le.1 hX
  have e1 : e * a * (C * r) = (2 + 2 * c * |p|) * r := by
    rw [hea, ← hCa]
    ring
  rcases he with rfl | rfl
  · rw [one_mul] at e1 ⊢
    linarith [hX'.1, hX'.2, hps'.1, hps'.2]
  · rw [neg_one_mul] at e1 ⊢
    linarith [hX'.1, hX'.2, hps'.1, hps'.2]

/-- The depth on the window, to first order. -/
theorem abs_le_of_abs_sub_le {b q c C r Y ς τ : ℝ} (hr : 0 < r) (hς : |ς| ≤ 2 * c * r)
    (hτ : |τ| ≤ C * r) (hY : |Y - (q * ς + b * τ)| ≤ r / 16) :
    |Y| ≤ (2 * c * |q| + C * |b| + 1) * r := by
  have hqs : |q * ς| ≤ 2 * c * |q| * r := by
    rw [abs_mul]
    calc |q| * |ς| ≤ |q| * (2 * c * r) := mul_le_mul_of_nonneg_left hς (abs_nonneg _)
      _ = 2 * c * |q| * r := by ring
  have hbt : |b * τ| ≤ C * |b| * r := by
    rw [abs_mul]
    calc |b| * |τ| ≤ |b| * (C * r) := mul_le_mul_of_nonneg_left hτ (abs_nonneg _)
      _ = C * |b| * r := by ring
  have hqs' := abs_le.1 hqs
  have hbt' := abs_le.1 hbt
  have hY' := abs_le.1 hY
  rw [abs_le]
  constructor <;> linarith [hY'.1, hY'.2, hbt'.1, hbt'.2, hqs'.1, hqs'.2]

/-- The side of the axis over the middle of the strip, to first order: at the time `s₀ + ς`,
`|ς| = c r` with `c |a q - b p| ≥ |b| / 8 + |a|`, where `|X| ≤ r / 16`, the number `a Y` has the
sign of `(a q - b p) ς`. -/
theorem mul_pos_of_abs_sub_le {a b p q c r X Y ς τ : ℝ} (ha : a ≠ 0)
    (hcΔ : |b| / 8 + |a| ≤ c * |a * q - b * p|) (hr : 0 < r) (hς : |ς| = c * r)
    (hX : |X| ≤ r / 16) (k1 : |X - (p * ς + a * τ)| ≤ r / 16)
    (k2 : |Y - (q * ς + b * τ)| ≤ r / 16) : 0 < a * Y * ((a * q - b * p) * ς) := by
  have hid : a * Y - (a * q - b * p) * ς =
      b * X + a * (Y - (q * ς + b * τ)) - b * (X - (p * ς + a * τ)) := by ring
  refine mul_pos_of_abs_sub_lt ?_
  rw [hid, abs_mul (a * q - b * p), hς]
  have b1 : |b * X| ≤ |b| * (r / 16) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hX (abs_nonneg _)
  have b2 : |a * (Y - (q * ς + b * τ))| ≤ |a| * (r / 16) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left k2 (abs_nonneg _)
  have b3 : |b * (X - (p * ς + a * τ))| ≤ |b| * (r / 16) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left k1 (abs_nonneg _)
  have b4 := abs_sub (b * X + a * (Y - (q * ς + b * τ))) (b * (X - (p * ς + a * τ)))
  have b5 := abs_add_le (b * X) (a * (Y - (q * ς + b * τ)))
  have b6 : (|b| / 8 + |a|) * r ≤ |a * q - b * p| * (c * r) := by
    have := mul_le_mul_of_nonneg_right hcΔ hr.le
    linarith
  have b7 : 0 < |a| * r := mul_pos (abs_pos.2 ha) hr
  linarith

/-- **The window of a transversal crossing.** Let `F = (X, Y)` be continuously differentiable
near `(s₀, t₀)` and vanish there, with the derivative `(a, b)` along `t` and `(p, q)` along `s`
at that point, `a ≠ 0` and `a q - b p ≠ 0`; let `e` be the sign of `a` and `σ` the sign opposite
to that of `a (a q - b p)`, and let `N` be a neighbourhood of `(s₀, t₀)`. Then there are
positive constants `c`, `C`, `L`, `η`, `r₀`, the first as large as one likes (`cmin ≤ c`), such
that for every `r` with `0 < r ≤ r₀` and every time `s` within `2 c r` of `s₀`: the points
`(s, t)` with `|t - t₀| ≤ η` lie in `N` and `X (s, ·)` has a derivative of the sign `e` there;
`X (s, ·)` passes from beyond `-e r` to beyond `e r` on the window `|t - t₀| ≤ C r`, which is at
most half as long as the former interval, and `|Y (s, ·)| ≤ L r` on the window; and where
`|X| ≤ r / 16` on the window, `Y` has the sign `σ` at the time `s₀ - c r` and the sign `-σ` at
the time `s₀ + c r`. -/
theorem exists_window {F : ℝ × ℝ → ℝ × ℝ} {s₀ t₀ a b p q e σ : ℝ}
    (hF : ContDiffAt ℝ 1 F (s₀, t₀)) (h0 : F (s₀, t₀) = 0)
    (hab : fderiv ℝ F (s₀, t₀) (0, 1) = (a, b)) (hpq : fderiv ℝ F (s₀, t₀) (1, 0) = (p, q))
    (he : e = 1 ∨ e = -1) (hea : 0 < e * a) (hσ : σ = 1 ∨ σ = -1)
    (hσΔ : σ * (a * (a * q - b * p)) < 0) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 (s₀, t₀))
    (cmin : ℝ) :
    ∃ c C L η r₀ : ℝ, cmin ≤ c ∧ 0 < c ∧ 0 < C ∧ 0 < L ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      2 * (C * r) ≤ η ∧
      (∀ s ∈ Icc (s₀ - 2 * c * r) (s₀ + 2 * c * r), ∀ t ∈ Icc (t₀ - η) (t₀ + η),
        (s, t) ∈ N ∧ 0 < e * deriv (fun t => (F (s, t)).1) t) ∧
      (∀ s ∈ Icc (s₀ - 2 * c * r) (s₀ + 2 * c * r),
        r ≤ e * -(F (s, t₀ - C * r)).1 ∧ r ≤ e * (F (s, t₀ + C * r)).1 ∧
          ∀ t ∈ Icc (t₀ - C * r) (t₀ + C * r), |(F (s, t)).2| ≤ L * r) ∧
      (∀ t ∈ Icc (t₀ - C * r) (t₀ + C * r), |(F (s₀ - c * r, t)).1| ≤ r / 16 →
        0 < σ * (F (s₀ - c * r, t)).2) ∧
      ∀ t ∈ Icc (t₀ - C * r) (t₀ + C * r), |(F (s₀ + c * r, t)).1| ≤ r / 16 →
        σ * (F (s₀ + c * r, t)).2 < 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hea
  have hΔ : a * q - b * p ≠ 0 := by
    intro h
    rw [h] at hσΔ
    simp at hσΔ
  have ha' : 0 < |a| := abs_pos.2 ha
  have hΔ' : 0 < |a * q - b * p| := abs_pos.2 hΔ
  have hea' : e * a = |a| := by
    rcases he with rfl | rfl
    · rw [one_mul] at hea ⊢
      exact (abs_of_pos hea).symm
    · have : a < 0 := by linarith
      rw [abs_of_neg this]
      ring
  -- the constants
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = max cmin ((|b| / 8 + |a|) / |a * q - b * p|) := ⟨_, rfl⟩
  have hcmin : cmin ≤ c := hcdef ▸ le_max_left _ _
  have hc : 0 < c :=
    lt_of_lt_of_le (div_pos (by positivity) hΔ') (hcdef ▸ le_max_right _ _)
  have hcΔ : |b| / 8 + |a| ≤ c * |a * q - b * p| :=
    (div_le_iff₀ hΔ').1 (hcdef ▸ le_max_right _ _)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (2 + 2 * c * |p|) / |a| := ⟨_, rfl⟩
  have hC : 0 < C := by
    rw [hCdef]
    exact div_pos (by positivity) ha'
  have hCa : C * |a| = 2 + 2 * c * |p| := by
    rw [hCdef]
    exact div_mul_cancel₀ _ ha'.ne'
  have hM : 0 < 2 * c + C := by positivity
  obtain ⟨δ₁, hδ₁, hest⟩ := exists_forall_abs_sub_le (hF.differentiableAt (by simp)) h0 hab hpq
    (ε := 1 / (16 * (2 * c + C))) (by positivity)
  -- the derivative along `t` near the point
  have hev : ∀ᶠ z in 𝓝 (s₀, t₀), z ∈ N ∧ DifferentiableAt ℝ F z ∧
      |(fderiv ℝ F z (0, 1)).1 - a| < |a| / 2 := by
    have h1 : ∀ᶠ z in 𝓝 (s₀, t₀), DifferentiableAt ℝ F z :=
      (hF.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
    have h2 : ContinuousAt (fun z => (fderiv ℝ F z (0, 1)).1) (s₀, t₀) :=
      continuous_fst.continuousAt.comp
        ((hF.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
    have h3 : ∀ᶠ z in 𝓝 (s₀, t₀), |(fderiv ℝ F z (0, 1)).1 - a| < |a| / 2 := by
      have := h2.eventually (Metric.ball_mem_nhds _ (half_pos ha'))
      filter_upwards [this] with z hz
      rw [Real.dist_eq] at hz
      simpa only [hab] using hz
    filter_upwards [hN, h1, h3] with z hz1 hz2 hz3 using ⟨hz1, hz2, hz3⟩
  obtain ⟨δ₂, hδ₂, hbox⟩ := Metric.eventually_nhds_iff.1 hev
  have hη : 0 < min δ₁ δ₂ / 2 := half_pos (lt_min hδ₁ hδ₂)
  have hη₁ : min δ₁ δ₂ / 2 < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have hη₂ : min δ₁ δ₂ / 2 < δ₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  refine ⟨c, C, 2 * c * |q| + C * |b| + 1, min δ₁ δ₂ / 2,
    min δ₁ δ₂ / 2 / (2 * (2 * c + C)), hcmin, hc, hC, by positivity, hη,
    div_pos hη (by positivity), fun r hr hr₀ => ?_⟩
  have hMr : 2 * ((2 * c + C) * r) ≤ min δ₁ δ₂ / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 * c + C))).1 hr₀
    linarith
  have hcr : 0 < c * r := mul_pos hc hr
  have hCr : 0 < C * r := mul_pos hC hr
  have h2cr : 2 * c * r ≤ min δ₁ δ₂ / 2 := by linarith
  have hCr' : C * r ≤ min δ₁ δ₂ / 2 := by linarith
  -- the first-order estimate on the window
  have key : ∀ s t : ℝ, |s - s₀| ≤ 2 * c * r → |t - t₀| ≤ C * r →
      |(F (s, t)).1 - (p * (s - s₀) + a * (t - t₀))| ≤ r / 16 ∧
        |(F (s, t)).2 - (q * (s - s₀) + b * (t - t₀))| ≤ r / 16 := by
    intro s t hs ht
    have hb : 1 / (16 * (2 * c + C)) * (|s - s₀| + |t - t₀|) ≤ r / 16 := by
      calc 1 / (16 * (2 * c + C)) * (|s - s₀| + |t - t₀|)
          ≤ 1 / (16 * (2 * c + C)) * ((2 * c + C) * r) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = r / 16 := by
            field_simp
    obtain ⟨h1, h2⟩ := hest s t (by linarith) (by linarith)
    exact ⟨h1.trans hb, h2.trans hb⟩
  have hsabs : ∀ s ∈ Icc (s₀ - 2 * c * r) (s₀ + 2 * c * r), |s - s₀| ≤ 2 * c * r := by
    intro s hs
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have htabs : ∀ t ∈ Icc (t₀ - C * r) (t₀ + C * r), |t - t₀| ≤ C * r := by
    intro t ht
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · -- monotonicity
    intro s hs t ht
    have hd : dist (s, t) (s₀, t₀) < δ₂ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_lt (lt_of_le_of_lt ((hsabs s hs).trans h2cr) hη₂) (lt_of_le_of_lt ?_ hη₂)
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨hN', hdiff, hder⟩ := hbox hd
    refine ⟨hN', ?_⟩
    have h1 : HasDerivAt (fun t' : ℝ => (s, t')) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    have h2 : HasDerivAt (fun t' : ℝ => F (s, t')) (fderiv ℝ F (s, t) (0, 1)) t :=
      hdiff.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t' : ℝ => (F (s, t')).1) (fderiv ℝ F (s, t) (0, 1)).1 t := by
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := F (s, t))).comp_hasDerivAt t h2
      exact h
    rw [h3.deriv]
    have h4 := abs_lt.1 hder
    rcases he with rfl | rfl
    · rw [one_mul] at hea' ⊢
      rw [← hea'] at h4
      linarith [h4.1]
    · rw [neg_one_mul] at hea' ⊢
      rw [← hea'] at h4
      linarith [h4.2]
  · -- the ends of the window and the depth
    intro s hs
    have hs' := hsabs s hs
    refine ⟨?_, ?_, fun t ht =>
      abs_le_of_abs_sub_le hr hs' (htabs t ht) (key s t hs' (htabs t ht)).2⟩
    · have h1 := (key s (t₀ - C * r) hs' (by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hCr])).1
      rw [sub_sub_cancel_left] at h1
      refine le_of_abs_sub_le (ς := -(s - s₀)) he hea' hCa hr (by rwa [abs_neg]) ?_
      have e1 : -(F (s, t₀ - C * r)).1 - (p * -(s - s₀) + a * (C * r)) =
          -((F (s, t₀ - C * r)).1 - (p * (s - s₀) + a * -(C * r))) := by ring
      rwa [e1, abs_neg]
    · have h1 := (key s (t₀ + C * r) hs' (by
        rw [add_sub_cancel_left, abs_of_pos hCr])).1
      rw [add_sub_cancel_left] at h1
      exact le_of_abs_sub_le he hea' hCa hr hs' h1
  · -- the side at the time `s₀ - c r`
    intro t ht hX
    have hς : |s₀ - c * r - s₀| ≤ 2 * c * r := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hcr]
      linarith
    obtain ⟨k1, k2⟩ := key (s₀ - c * r) t hς (htabs t ht)
    rw [sub_sub_cancel_left] at k1 k2
    have hpos := mul_pos_of_abs_sub_le ha hcΔ hr (by rw [abs_neg, abs_of_pos hcr]) hX k1 k2
    have hneg : a * (a * q - b * p) * (F (s₀ - c * r, t)).2 < 0 := by
      have e1 : a * (F (s₀ - c * r, t)).2 * ((a * q - b * p) * -(c * r)) =
          -(a * (a * q - b * p) * (F (s₀ - c * r, t)).2 * (c * r)) := by ring
      rw [e1] at hpos
      exact neg_of_mul_neg_left (by linarith) hcr.le
    rcases hσ with rfl | rfl
    · rw [one_mul] at hσΔ ⊢
      exact pos_of_mul_neg_right hneg hσΔ.le
    · rw [neg_one_mul] at hσΔ ⊢
      have := neg_of_mul_neg_right hneg (by linarith)
      linarith
  · -- the side at the time `s₀ + c r`
    intro t ht hX
    have hς : |s₀ + c * r - s₀| ≤ 2 * c * r := by
      rw [add_sub_cancel_left, abs_of_pos hcr]
      linarith
    obtain ⟨k1, k2⟩ := key (s₀ + c * r) t hς (htabs t ht)
    rw [add_sub_cancel_left] at k1 k2
    have hpos := mul_pos_of_abs_sub_le ha hcΔ hr (abs_of_pos hcr) hX k1 k2
    have hpos' : 0 < a * (a * q - b * p) * (F (s₀ + c * r, t)).2 := by
      have e1 : a * (F (s₀ + c * r, t)).2 * ((a * q - b * p) * (c * r)) =
          a * (a * q - b * p) * (F (s₀ + c * r, t)).2 * (c * r) := by ring
      rw [e1] at hpos
      exact pos_of_mul_pos_left hpos hcr.le
    rcases hσ with rfl | rfl
    · rw [one_mul] at hσΔ ⊢
      exact neg_of_mul_pos_right hpos' hσΔ.le
    · rw [neg_one_mul] at hσΔ ⊢
      have h1 : 0 < a * (a * q - b * p) := by linarith
      have := pos_of_mul_pos_right hpos' h1.le
      linarith

end CrossingWindow

end
