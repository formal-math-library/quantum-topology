/-
Matching two curve germs that cross a line in the same direction.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Matching two transversal germs

Let two smooth curves `p`, `q` pass through one point at the time `R` and let a linear functional
`ℓ` increase on both.  Then in every small window about `R` one of them can be deformed, with `ℓ`
increasing all the time and at a definite rate, so that the two agree near `R`.  A cut-off
interpolation towards the slower curve does this: the derivative of the cut-off then has the
favourable sign up to an error that tends to zero with the window.

## Main result

* `CrossGerm.exists_match`: the deformations.
-/

open Set Filter Asymptotics
open scoped Topology ContDiff

noncomputable section

namespace CrossGerm

/-- The cut-off: `1` for `u² ≤ 1/4`, `0` for `u² ≥ 1/2`, decreasing in `|u|`. -/
def window (u : ℝ) : ℝ := Real.smoothTransition (2 - 4 * u ^ 2)

/-- The cut-off is smooth. -/
theorem contDiff_window : ContDiff ℝ ∞ window :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The cut-off has values in the unit interval. -/
theorem window_mem (u : ℝ) : window u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off is `1` up to distance one half from zero. -/
theorem window_eq_one {u : ℝ} (h : |u| ≤ 1 / 2) : window u = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs u, abs_nonneg u])

/-- The cut-off vanishes from distance one on. -/
theorem window_eq_zero {u : ℝ} (h : 1 ≤ |u|) : window u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs u, abs_nonneg u])

/-- The cut-off does not increase away from zero. -/
theorem deriv_window_mul_nonpos (u : ℝ) : deriv window u * u ≤ 0 := by
  have h1 : HasDerivAt (fun u : ℝ => 2 - 4 * u ^ 2) (-(4 * (2 * u))) u := by
    simpa using ((hasDerivAt_pow 2 u).const_mul 4).const_sub 2
  have h2 : HasDerivAt window (deriv Real.smoothTransition (2 - 4 * u ^ 2) * -(4 * (2 * u))) u :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp u h1
  have h3 : 0 ≤ deriv Real.smoothTransition (2 - 4 * u ^ 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  rw [h2.deriv]
  nlinarith [mul_nonneg h3 (mul_self_nonneg u)]

/-- The derivative of the cut-off times the variable is bounded. -/
theorem exists_abs_deriv_window_mul_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |deriv window u * u| ≤ C := by
  have hc : Continuous fun u => deriv window u * u :=
    (contDiff_window.continuous_deriv (by simp)).mul continuous_id
  have hs : HasCompactSupport fun u => deriv window u * u := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun u hu => ?_
    have h : window =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with v hv
      refine window_eq_zero ?_
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hv
      rcases hv with hv | hv
      · linarith [neg_le_abs v]
      · linarith [le_abs_self v]
    rw [h.deriv_eq, deriv_const, zero_mul]
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun u => (hC u).trans (le_max_left _ _)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve `p` moved towards `q` in the window of width `η` about `R`. -/
def interp (p q : ℝ → E) (R η s t : ℝ) : E :=
  p t + (Real.smoothTransition s * window ((t - R) / η)) • (q t - p t)

/-- The interpolation is jointly smooth in the stage and the time. -/
theorem contDiff_interp {p q : ℝ → E} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (R η : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => interp p q R η x.1 x.2 :=
  (hp.comp contDiff_snd).add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (contDiff_window.comp ((contDiff_snd.sub contDiff_const).div_const η))).smul
    ((hq.comp contDiff_snd).sub (hp.comp contDiff_snd)))

/-- At the stage zero the interpolation is the first curve. -/
theorem interp_zero (p q : ℝ → E) (R η t : ℝ) : interp p q R η 0 t = p t := by
  simp [interp, Real.smoothTransition.zero_of_nonpos le_rfl]

/-- Outside the window the interpolation is the first curve. -/
theorem interp_of_le {p q : ℝ → E} {R η s t : ℝ} (hη : 0 < η) (h : η ≤ |t - R|) :
    interp p q R η s t = p t := by
  have : window ((t - R) / η) = 0 :=
    window_eq_zero (by rw [abs_div, abs_of_pos hη, le_div_iff₀ hη, one_mul]; exact h)
  simp [interp, this]

/-- At the last stage the interpolation is the second curve in the inner half of the window. -/
theorem interp_one {p q : ℝ → E} {R η t : ℝ} (hη : 0 < η) (h : |t - R| ≤ η / 2) :
    interp p q R η 1 t = q t := by
  have : window ((t - R) / η) = 1 :=
    window_eq_one (by rw [abs_div, abs_of_pos hη, div_le_iff₀ hη]; linarith)
  simp [interp, this]

/-- The sign of the derivative of the cut-off bounds the extra term in the rate from below. -/
theorem rate_bound {C ε b η u σ d e : ℝ} (hC : |deriv window u * u| ≤ C) (hη : 0 < η)
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hd : d ≤ 0) (he : |e| ≤ ε * |u * η|) (hεC : C * ε ≤ b) :
    -b ≤ σ * (deriv window u * (1 / η)) * (u * η * d + e) := by
  set κ := deriv window u * u with hκ
  have h9 : σ * (deriv window u * (1 / η)) * (u * η * d + e) =
      σ * (κ * d) + σ * (deriv window u * (e / η)) := by
    rw [hκ]; field_simp
  have h11 : |e| / η ≤ ε * |u| := by
    rw [div_le_iff₀ hη]
    refine he.trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos hη, mul_assoc]
  have h10 : |deriv window u * (e / η)| ≤ C * ε := by
    rw [abs_mul, abs_div, abs_of_pos hη]
    refine (mul_le_mul_of_nonneg_left h11 (abs_nonneg _)).trans ?_
    rw [abs_mul] at hC
    nlinarith
  have h13 : 0 ≤ σ * (κ * d) :=
    mul_nonneg hσ.1 (mul_nonneg_of_nonpos_of_nonpos (deriv_window_mul_nonpos u) hd)
  have h14 : -(C * ε) ≤ σ * (deriv window u * (e / η)) := by
    have h15 : |σ * (deriv window u * (e / η))| ≤ C * ε := by
      rw [abs_mul, abs_of_nonneg hσ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hσ.2).trans h10
    exact (abs_le.1 h15).1
  rw [h9]
  linarith

/-- A function close to linear with positive slope has the sign of its argument. -/
theorem mul_sq_le_mul_of_abs_sub_le {x f a c ε : ℝ} (h : |f - x * a| ≤ ε * |x|)
    (hc : c + ε ≤ a) : c * x ^ 2 ≤ x * f := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h1
    nlinarith
  · rw [abs_of_neg hx] at h2
    nlinarith

/-- The norm of a convex combination. -/
theorem norm_combination_le {w L : ℝ} {P Q : E} (hw : w ∈ Icc (0 : ℝ) 1) (hP : ‖P‖ ≤ L)
    (hQ : ‖Q‖ ≤ L) : ‖(1 - w) • P + w • Q‖ ≤ L := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hw.1, Real.norm_of_nonneg (sub_nonneg.2 hw.2)]
  nlinarith [mul_le_mul_of_nonneg_left hP (sub_nonneg.2 hw.2), mul_le_mul_of_nonneg_left hQ hw.1]

/-- The velocity of the interpolated curve. -/
theorem hasDerivAt_interp {p q : ℝ → E} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (R η s t : ℝ) :
    HasDerivAt (interp p q R η s) (deriv p t +
      ((Real.smoothTransition s * window ((t - R) / η)) • (deriv q t - deriv p t) +
      (Real.smoothTransition s * (deriv window ((t - R) / η) * (1 / η))) • (q t - p t))) t := by
  have hu : HasDerivAt (fun r => (r - R) / η) (1 / η) t :=
    ((hasDerivAt_id t).sub_const R).div_const η
  have hw : HasDerivAt window (deriv window ((t - R) / η)) ((t - R) / η) :=
    (contDiff_window.differentiable (by simp) _).hasDerivAt
  have hwd : HasDerivAt (fun r => Real.smoothTransition s * window ((r - R) / η))
      (Real.smoothTransition s * (deriv window ((t - R) / η) * (1 / η))) t :=
    (hw.comp t hu).const_mul _
  exact (hp.differentiable (by simp) t).hasDerivAt.add (hwd.smul
    ((hq.differentiable (by simp) t).hasDerivAt.sub (hp.differentiable (by simp) t).hasDerivAt))

/-- A smooth curve is first-order close to its velocity under a linear functional. -/
theorem eventually_abs_sub_le {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (ℓ : E →L[ℝ] ℝ) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 R, |ℓ (f t - f R) - (t - R) * ℓ (deriv f R)| ≤ ε * |t - R| := by
  have hd := (hf.differentiable (by simp) R).hasDerivAt
  have h := (hasDerivAt_iff_isLittleO.1 (ℓ.hasFDerivAt.comp_hasDerivAt R hd)).def hε
  filter_upwards [h] with t ht
  simpa [smul_eq_mul, map_sub] using ht

/-- Interpolation towards the slower curve keeps `ℓ` increasing at a definite rate and keeps the
distance to the common point linearly bounded, in every small window. -/
theorem exists_interp_bounds {p q : ℝ → E} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) {R : ℝ}
    (hpq : p R = q R) (ℓ : E →L[ℝ] ℝ) (hb : 0 < ℓ (deriv q R))
    (hba : ℓ (deriv q R) ≤ ℓ (deriv p R)) :
    ∃ c L η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ s t, |t - R| ≤ η →
      c ≤ ℓ (deriv (interp p q R η s) t) ∧
      c * (t - R) ^ 2 ≤ (t - R) * ℓ (interp p q R η s t - p R) ∧
      ‖interp p q R η s t - p R‖ ≤ L * |t - R| := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_deriv_window_mul_le
  set a := ℓ (deriv p R) with hadef
  set b := ℓ (deriv q R) with hbdef
  set ε := b / (4 * (C + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hεC : C * ε ≤ b / 4 := by
    refine (mul_le_mul_of_nonneg_right (show C ≤ C + 1 by linarith) hεpos.le).trans (le_of_eq ?_)
    rw [hε]; field_simp
  have hεb : ε ≤ b / 4 := by
    rw [hε]
    exact div_le_div_of_nonneg_left hb.le (by norm_num) (by linarith)
  have hd : ∀ {f : ℝ → E}, ContDiff ℝ ∞ f → b ≤ ℓ (deriv f R) →
      ∀ᶠ t in 𝓝 R, b / 2 ≤ ℓ (deriv f t) := fun {f} hf h =>
    (((ℓ.continuous.comp (hf.continuous_deriv (by simp))).continuousAt (x := R)).eventually
      (eventually_ge_nhds (show b / 2 < ℓ (deriv f R) by linarith)))
  obtain ⟨Lp, hLp⟩ := ((hp.differentiable (by simp) R).hasDerivAt).isBigO_sub.bound
  obtain ⟨Lq, hLq⟩ := ((hq.differentiable (by simp) R).hasDerivAt).isBigO_sub.bound
  obtain ⟨η₀, hη₀, hall⟩ := Metric.eventually_nhds_iff.1
    ((eventually_abs_sub_le hp ℓ R (half_pos hεpos)).and
      ((eventually_abs_sub_le hq ℓ R (half_pos hεpos)).and
        ((hd hp hba).and ((hd hq le_rfl).and (hLp.and hLq)))))
  refine ⟨b / 4, max Lp Lq, η₀ / 2, by positivity, by positivity, fun η hη hηη s t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall (y := t) (by rw [Real.dist_eq]; linarith)
  rw [Real.norm_eq_abs] at h5 h6
  rw [← hadef] at h1
  rw [← hbdef] at h2
  set w := Real.smoothTransition s * window ((t - R) / η) with hw
  have hσ1 : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hw1 : w ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hσ1.1 (window_mem _).1, mul_le_one₀ hσ1.2 (window_mem _).1 (window_mem _).2⟩
  have hi : interp p q R η s t - p R = (1 - w) • (p t - p R) + w • (q t - q R) := by
    simp only [interp, ← hw, ← hpq, sub_smul, one_smul, smul_sub]
    abel
  refine ⟨?_, ?_, ?_⟩
  · rw [(hasDerivAt_interp hp hq R η s t).deriv]
    simp only [map_add, map_smul, map_sub, smul_eq_mul, ← hw]
    set e := ℓ (q t) - ℓ (p t) - (t - R) * (b - a) with he
    have hut : t - R = (t - R) / η * η := (div_mul_cancel₀ _ hη.ne').symm
    have heb : |e| ≤ ε * |t - R| := by
      have h7 : e = (ℓ (q t - q R) - (t - R) * b) - (ℓ (p t - p R) - (t - R) * a) := by
        simp only [he, map_sub, hpq]; ring
      rw [h7]
      refine (abs_sub _ _).trans ?_
      linarith
    have hmain := rate_bound (hC ((t - R) / η)) hη hσ1 hεpos.le (show b - a ≤ 0 by linarith)
      (hut ▸ heb) hεC
    rw [← hut, show (t - R) * (b - a) + e = ℓ (q t) - ℓ (p t) by simp only [he]; ring] at hmain
    have h15 : b / 2 ≤ (1 - w) * ℓ (deriv p t) + w * ℓ (deriv q t) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hw1.2),
        mul_le_mul_of_nonneg_left h4 hw1.1]
    linarith
  · rw [hi, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hP := mul_sq_le_mul_of_abs_sub_le (c := b / 4) h1 (by linarith)
    have hQ := mul_sq_le_mul_of_abs_sub_le (c := b / 4) h2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hP (sub_nonneg.2 hw1.2),
      mul_le_mul_of_nonneg_left hQ hw1.1]
  · rw [hi]
    exact norm_combination_le hw1
      (h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      (h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

/-- The family `H` is an admissible deformation of `p` in the window of width `η` about `R`. -/
structure IsWindowDeformation (ℓ : E →L[ℝ] ℝ) (c L : ℝ) (p : ℝ → E) (R η : ℝ) (H : ℝ → ℝ → E) :
    Prop where
  /-- The family is smooth. -/
  contDiff : ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 x.2
  /-- It starts at `p`. -/
  zero : ∀ t, H 0 t = p t
  /-- It does not move the times outside the window. -/
  eq_self : ∀ s t, η ≤ |t - R| → H s t = p t
  /-- The functional increases at a definite rate in the window. -/
  deriv_le : ∀ s t, |t - R| ≤ η → c ≤ ℓ (deriv (H s) t)
  /-- The functional separates the times of the window from the centre. -/
  sq_le : ∀ s t, |t - R| ≤ η → c * (t - R) ^ 2 ≤ (t - R) * ℓ (H s t - p R)
  /-- The distance from the centre grows at most linearly. -/
  norm_le : ∀ s t, |t - R| ≤ η → ‖H s t - p R‖ ≤ L * |t - R|

/-- **Matching two germs.**  Two curves through one point at the time `R`, on both of which `ℓ`
increases, have deformations in every small window, with constants independent of the window,
whose ends agree near `R`. -/
theorem exists_match {p q : ℝ → E} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) {R : ℝ}
    (hpq : p R = q R) (ℓ : E →L[ℝ] ℝ) (ha : 0 < ℓ (deriv p R)) (hb : 0 < ℓ (deriv q R)) :
    ∃ c L η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ H G : ℝ → ℝ → E,
      IsWindowDeformation ℓ c L p R η H ∧ IsWindowDeformation ℓ c L q R η G ∧
        ∀ t, |t - R| ≤ η / 2 → H 1 t = G 1 t := by
  have aux : ∀ {p q : ℝ → E}, ContDiff ℝ ∞ p → ContDiff ℝ ∞ q → p R = q R →
      0 < ℓ (deriv p R) → 0 < ℓ (deriv q R) → ℓ (deriv q R) ≤ ℓ (deriv p R) →
      ∃ c L η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ H G : ℝ → ℝ → E,
        IsWindowDeformation ℓ c L p R η H ∧ IsWindowDeformation ℓ c L q R η G ∧
          ∀ t, |t - R| ≤ η / 2 → H 1 t = G 1 t := by
    intro p q hp hq hpq _ hb hba
    obtain ⟨c, L, η₀, hc, hη₀, h⟩ := exists_interp_bounds hp hq hpq ℓ hb hba
    obtain ⟨c', L', η₀', hc', hη₀', h'⟩ := exists_interp_bounds hq hq rfl ℓ hb le_rfl
    refine ⟨min c c', max L L', min η₀ η₀', lt_min hc hc', lt_min hη₀ hη₀', fun η hη hηη => ?_⟩
    have h1 := h η hη (hηη.trans (min_le_left _ _))
    have h2 := h' η hη (hηη.trans (min_le_right _ _))
    refine ⟨interp p q R η, interp q q R η, ?_, ?_, fun t ht => ?_⟩
    · exact ⟨contDiff_interp hp hq R η, interp_zero p q R η, fun s t ht => interp_of_le hη ht,
        fun s t ht => (min_le_left _ _).trans (h1 s t ht).1,
        fun s t ht => le_trans (by gcongr; exact min_le_left _ _) (h1 s t ht).2.1,
        fun s t ht => (h1 s t ht).2.2.trans (by gcongr; exact le_max_left _ _)⟩
    · exact ⟨contDiff_interp hq hq R η, interp_zero q q R η, fun s t ht => interp_of_le hη ht,
        fun s t ht => (min_le_right _ _).trans (h2 s t ht).1,
        fun s t ht => le_trans (by gcongr; exact min_le_right _ _) (h2 s t ht).2.1,
        fun s t ht => (h2 s t ht).2.2.trans (by gcongr; exact le_max_right _ _)⟩
    · rw [interp_one hη ht, interp_one hη ht]
  rcases le_total (ℓ (deriv q R)) (ℓ (deriv p R)) with hba | hba
  · exact aux hp hq hpq ha hb hba
  · obtain ⟨c, L, η₀, hc, hη₀, h⟩ := aux hq hp hpq.symm hb ha hba
    refine ⟨c, L, η₀, hc, hη₀, fun η hη hηη => ?_⟩
    obtain ⟨H, G, hH, hG, he⟩ := h η hη hηη
    exact ⟨G, H, hG, hH, fun t ht => (he t ht).symm⟩

end CrossGerm
