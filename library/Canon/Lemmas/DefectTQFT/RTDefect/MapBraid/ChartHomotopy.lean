/-
Two charts of a drawn sphere are homotopic.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.ChartChange
import Canon.Lemmas.Topology.OnePointFamily

/-!
# Homotopies between charts

A homeomorphism of the sphere that keeps infinity, the marked points and both half planes is
homotopic to the identity: every point is turned and stretched to its image by the shorter way round
the marked point `0`.  On the way it stays on its side of the real line, or between two marked
points on this line.

## Main results

* `DefectTQFT.RTDefect.KeepsMarks.exists_homotopy`.
-/

open Set Filter Topology
open scoped OnePoint unitInterval

noncomputable section

namespace DefectTQFT.RTDefect

/-- The way from `z` to `w` round the origin, by a turn of less than half a circle. -/
def spiral (s : ℝ) (z w : ℂ) : ℂ :=
  z * Complex.exp (s * Complex.log (w / z))

theorem spiral_zero (z w : ℂ) : spiral 0 z w = z := by
  simp [spiral]

theorem spiral_one {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : spiral 1 z w = w := by
  rw [spiral, Complex.ofReal_one, one_mul, Complex.exp_log (div_ne_zero hw hz),
    mul_div_cancel₀ _ hz]

theorem norm_spiral {s : ℝ} {z w : ℂ} :
    ‖spiral s z w‖ = ‖z‖ * Real.exp (s * Real.log (‖w‖ / ‖z‖)) := by
  rw [spiral, norm_mul, Complex.norm_exp]
  simp [Complex.log_re]

/-- The distance from the origin stays between those of the ends. -/
theorem mul_exp_mul_log_mem {s a b : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    a * Real.exp (s * Real.log (b / a)) ∈ uIcc a b := by
  have h1 : a * Real.exp (Real.log (b / a)) = b := by
    rw [Real.exp_log (div_pos hb ha), mul_div_cancel₀ _ ha.ne']
  rcases le_total a b with h | h
  · have h2 : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 h)
    rw [uIcc_of_le h]
    constructor
    · exact le_mul_of_one_le_right ha.le (Real.one_le_exp (mul_nonneg hs.1 h2))
    · conv_rhs => rw [← h1]
      gcongr
      exact mul_le_of_le_one_left h2 hs.2
  · have h2 : Real.log (b / a) ≤ 0 := Real.log_nonpos (div_pos hb ha).le ((div_le_one ha).2 h)
    rw [uIcc_of_ge h]
    constructor
    · conv_lhs => rw [← h1]
      gcongr
      nlinarith [hs.2]
    · exact mul_le_of_le_one_right ha.le (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos
        hs.1 h2))

theorem spiral_ofReal {s x y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : 0 < x * y) :
    ∃ r ∈ uIcc x y, spiral s x y = (r : ℝ) := by
  have hyx : 0 < y / x := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h2 h1
    · exact div_pos_of_neg_of_neg h2 h1
  refine ⟨x * Real.exp (s * Real.log (y / x)), ?_, ?_⟩
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_exp_mul_log_mem hs h1 h2
    · have := mul_exp_mul_log_mem hs (neg_pos.2 h1) (neg_pos.2 h2)
      rw [neg_div_neg_eq, neg_mul] at this
      rw [← Set.neg_mem_neg, neg_uIcc]
      exact this
  · rw [spiral, ← Complex.ofReal_div, ← Complex.ofReal_log hyx.le]
    push_cast
    rfl

/-- Points on one side of the real line are joined on this side. -/
theorem spiral_im {s : ℝ} {z w : ℂ} (hs : s ∈ Icc (0 : ℝ) 1) (h : 0 < z.im * w.im) :
    0 < z.im * (spiral s z w).im := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h
  have key : |w.arg - z.arg| < Real.pi →
      (spiral s z w).im = ‖spiral s z w‖ * Real.sin ((1 - s) * z.arg + s * w.arg) := fun ha => by
    have h1 : Complex.log (w / z) = Complex.log w - Complex.log z := by
      have h2 : w / z = Complex.exp (Complex.log w - Complex.log z) := by
        rw [Complex.exp_sub, Complex.exp_log hw, Complex.exp_log hz]
      rw [h2, Complex.log_exp] <;> rw [Complex.sub_im, Complex.log_im, Complex.log_im]
      · exact (abs_lt.1 ha).1
      · exact (abs_lt.1 ha).2.le
    have h3 : spiral s z w = Complex.exp (Complex.log z + s * (Complex.log w - Complex.log z)) := by
      rw [Complex.exp_add, Complex.exp_log hz, spiral, h1]
    rw [h3, Complex.exp_im, Complex.norm_exp]
    congr 2
    simp [Complex.log_im]
    ring
  have hn : 0 < ‖spiral s z w‖ := by
    rw [norm_spiral]
    exact mul_pos (norm_pos_iff.2 hz) (Real.exp_pos _)
  have hc (a b x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : (1 - s) * x + s * y ∈ Ioo a b :=
    convex_Ioo a b hx hy (sub_nonneg.2 hs.2) hs.1 (by ring)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm {x : ℂ} (hx : 0 < x.im) : x.arg ∈ Ioo 0 Real.pi :=
      ⟨(Complex.arg_nonneg_iff.2 hx.le).lt_of_ne fun e =>
        hx.ne' (Complex.arg_eq_zero_iff.1 e.symm).2, Complex.arg_lt_pi_iff.2 (.inr hx.ne')⟩
    rw [key (abs_lt.2 ⟨by linarith [(hm h1).2, (hm h2).1], by linarith [(hm h1).1, (hm h2).2]⟩)]
    exact mul_pos h1 (mul_pos hn (Real.sin_pos_of_mem_Ioo (hc _ _ _ _ (hm h1) (hm h2))))
  · have hm {x : ℂ} (hx : x.im < 0) : x.arg ∈ Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg x, Complex.arg_neg_iff.2 hx⟩
    rw [key (abs_lt.2 ⟨by linarith [(hm h1).2, (hm h2).1], by linarith [(hm h1).1, (hm h2).2]⟩)]
    have h3 := hc _ _ _ _ (hm h1) (hm h2)
    exact mul_pos_of_neg_of_neg h1 (mul_neg_of_pos_of_neg hn
      (Real.sin_neg_of_neg_of_neg_pi_lt h3.2 h3.1))

/-- The ways depend continuously on the ends as long as these are not opposite to one another. -/
theorem continuousAt_spiral {Y : Type*} [TopologicalSpace Y] {s : Y → ℝ} {z w : Y → ℂ} {y : Y}
    (hs : ContinuousAt s y) (hz : ContinuousAt z y) (hw : ContinuousAt w y) (h0 : z y ≠ 0)
    (h : w y / z y ∈ Complex.slitPlane) : ContinuousAt (fun y => spiral (s y) (z y) (w y)) y :=
  hz.mul (Complex.continuous_exp.continuousAt.comp
    ((Complex.continuous_ofReal.continuousAt.comp hs).mul ((hw.div hz h0).clog h)))

variable {N : ℕ} {τ : OnePoint ℂ ≃ₜ OnePoint ℂ}

/-- **A map that keeps the marked points and the half planes is homotopic to the identity.**  The
homotopy keeps the marked points and the complement of them.  A point that it carries from an
interval between marked points to this interval stays there, and so do points off the real line. -/
theorem KeepsMarks.exists_homotopy (hτ : KeepsMarks N τ) (hN : 2 ≤ N) :
    ∃ A : (ContinuousMap.id (OnePoint ℂ)).Homotopy (τ : C(OnePoint ℂ, OnePoint ℂ)),
      (∀ s x (j : Fin N), A (s, x) = ((j : ℂ) : OnePoint ℂ) ↔ x = ((j : ℂ) : OnePoint ℂ)) ∧
      ∀ i s x, x ∈ slit i → τ x ∈ slit i → A (s, x) ∈ slit i := by
  obtain ⟨ρ, hmono, hρ, hnat⟩ := hτ.exists_strictMono hN
  have hplane (z : ℂ) : ∃ w : ℂ, τ (z : OnePoint ℂ) = w := by
    rcases h : τ (z : OnePoint ℂ) with _ | w
    · exact (OnePoint.coe_ne_infty _ (τ.injective (h.trans hτ.infty.symm))).elim
    · exact ⟨w, rfl⟩
  choose g hg using hplane
  have hgc : Continuous g :=
    (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.continuous_iff.2
      ((τ.continuous.comp OnePoint.continuous_coe).congr hg)
  have hgi : Function.Injective g := fun z w h =>
    OnePoint.coe_injective (τ.injective ((hg z).trans ((h ▸ rfl : _ = _).trans (hg w).symm)))
  have hgρ (x : ℝ) : g x = ρ x := OnePoint.coe_injective ((hg x).symm.trans (hρ x))
  have hρ0 : ρ 0 = 0 := by exact_mod_cast hnat 0 (by omega)
  have hg0 : g 0 = 0 := by
    have := hgρ 0
    rwa [hρ0, Complex.ofReal_zero] at this
  have hgne {z : ℂ} (hz : z ≠ 0) : g z ≠ 0 := fun h => hz (hgi (h.trans hg0.symm))
  have him {z : ℂ} (hz : z.im ≠ 0) : 0 < z.im * (g z).im := by
    obtain ⟨w, hw, hw'⟩ := (hτ.halfPlane z (decide (0 < z.im))).2 ⟨z, rfl, by
      rcases lt_or_gt_of_ne hz with h | h
      · simp [h, h.not_gt]
      · simp [h]⟩
    obtain rfl := OnePoint.coe_injective ((hg z).symm.trans hw)
    rcases lt_or_gt_of_ne hz with h | h
    · exact mul_pos_of_neg_of_neg h (by simpa [h.not_gt] using hw')
    · exact mul_pos h (by simpa [h] using hw')
  have hreal {x : ℝ} (hx : x ≠ 0) : 0 < x * ρ x := by
    rcases hx.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg h (hρ0 ▸ hmono h)
    · exact mul_pos h (hρ0 ▸ hmono h)
  have hslit {z : ℂ} (hz : z ≠ 0) : g z / z ∈ Complex.slitPlane := by
    by_contra h
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have e : g z = ((g z / z).re : ℂ) * z := by
      conv_lhs => rw [← div_mul_cancel₀ (g z) hz]
      congr 1
      exact Complex.ext rfl (by simp [h.2])
    by_cases hi : z.im = 0
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl (by simp [hi])⟩
      have h1 := hreal (x := x) (by exact_mod_cast hz)
      have h2 : ρ x = (g x / x).re * x := by
        rw [hgρ] at e ⊢
        exact_mod_cast e
      rw [h2] at h1
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h.1 (mul_self_nonneg x)]
    · have h1 := him hi
      rw [(congrArg Complex.im e).trans (Complex.im_ofReal_mul _ _)] at h1
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h.1 (mul_self_nonneg z.im)]
  have hbound (s : I) (z : ℂ) : ‖spiral s z (g z)‖ ∈ uIcc ‖z‖ ‖g z‖ := by
    by_cases hz : z = 0
    · rw [hz, hg0]
      simp [spiral]
    · rw [norm_spiral]
      exact mul_exp_mul_log_mem s.2 (norm_pos_iff.2 hz) (norm_pos_iff.2 (hgne hz))
  have hcont : Continuous fun p : I × ℂ => spiral p.1 p.2 (g p.2) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hz : p.2 = 0
    · have h1 : Tendsto (fun p : I × ℂ => max ‖p.2‖ ‖g p.2‖) (𝓝 p) (𝓝 0) := by
        have h2 : Continuous fun p : I × ℂ => max ‖p.2‖ ‖g p.2‖ :=
          continuous_snd.norm.max (hgc.comp continuous_snd).norm
        have h3 := h2.tendsto p
        rwa [hz, hg0, norm_zero, max_self] at h3
      have h2 : spiral p.1 p.2 (g p.2) = 0 := by simp [spiral, hz]
      show Tendsto _ _ (𝓝 (spiral p.1 p.2 (g p.2)))
      rw [h2]
      exact squeeze_zero_norm (fun p => (hbound p.1 p.2).2) h1
    · exact continuousAt_spiral (continuous_subtype_val.comp continuous_fst).continuousAt
        continuous_snd.continuousAt (hgc.comp continuous_snd).continuousAt hz (hslit hz)
  have hoff (s : I) {z : ℂ} (hz : z.im ≠ 0) : (spiral s z (g z)).im ≠ 0 := fun h => by
    have := spiral_im s.2 (him hz)
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  have hon (s : I) (x : ℝ) : ∃ r ∈ uIcc x (ρ x), spiral s x (g x) = (r : ℂ) := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx, hρ0], by simp [spiral, hx]⟩
    · rw [hgρ]
      exact spiral_ofReal s.2 (hreal hx)
  have hre {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
  refine ⟨⟨⟨fun p => OnePoint.map (fun z => spiral p.1 z (g z)) p.2,
    OnePoint.continuous_map_uncurry (φ := fun (s : I) z => spiral s z (g z)) hcont
      fun K _ hK => ?_⟩, fun x => ?_, fun x => ?_⟩, fun s x j => ?_, fun i s x hx hx' => ?_⟩
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hcl : IsCompact ((↑) ⁻¹' (τ.symm '' ((↑) '' Metric.closedBall (0 : ℂ) R)) : Set ℂ) :=
      OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage'
        (((isCompact_closedBall _ _).image OnePoint.continuous_coe).image τ.symm.continuous) (by
          rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
          rcases h : τ.symm (z : OnePoint ℂ) with _ | w
          · exact (OnePoint.coe_ne_infty z (((τ.symm_apply_eq).1 h).trans hτ.infty)).elim
          · exact ⟨w, rfl⟩)
    have ht := (isCompact_closedBall (0 : ℂ) R).union hcl
    refine ⟨_, ht.isClosed, ht, fun s z hz => ?_⟩
    have h1 := (hbound s z).1.trans (mem_closedBall_zero_iff.1 (hR hz))
    rcases min_le_iff.1 h1 with h | h
    · exact .inl (mem_closedBall_zero_iff.2 h)
    · exact .inr ⟨g z, ⟨_, mem_closedBall_zero_iff.2 h, rfl⟩, (τ.symm_apply_eq).2 (hg z).symm⟩
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg _ (spiral_zero z (g z))
  · induction x using OnePoint.rec with
    | infty => exact hτ.infty.symm
    | coe z =>
      refine Eq.trans (congrArg ((↑) : ℂ → OnePoint ℂ) ?_) (hg z).symm
      by_cases hz : z = 0
      · simp [hz, hg0, spiral]
      · exact spiral_one hz (hgne hz)
  · induction x using OnePoint.rec with
    | infty => exact iff_of_false (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _)
    | coe z =>
      show ((spiral s z (g z) : ℂ) : OnePoint ℂ) = _ ↔ _
      rw [OnePoint.coe_eq_coe, OnePoint.coe_eq_coe]
      by_cases hz : z.im = 0
      · obtain ⟨r, hr, h⟩ := hon s z.re
        have e (r : ℝ) : (r : ℂ) = (j : ℂ) ↔ r = (j : ℕ) := by exact_mod_cast Iff.rfl
        rw [hre hz, h, e, e]
        rcases lt_trichotomy z.re (j : ℕ) with h₁ | h₁ | h₁
        · have := hmono h₁
          rw [hnat j j.2] at this
          exact iff_of_false (hr.2.trans_lt (max_lt h₁ this)).ne h₁.ne
        · rw [h₁, hnat j j.2, uIcc_self] at hr
          exact iff_of_true hr h₁
        · have := hmono h₁
          rw [hnat j j.2] at this
          exact iff_of_false ((lt_min h₁ this).trans_le hr.1).ne' h₁.ne'
      · exact iff_of_false (fun h => hoff s hz (h ▸ Complex.natCast_im _))
          fun h => hz (h ▸ Complex.natCast_im _)
  · obtain ⟨z, rfl, hz⟩ := hx
    refine ⟨spiral s z (g z), rfl, fun h => ?_⟩
    by_cases him : z.im = 0
    · obtain ⟨w, hw, hw'⟩ := hx'
      rw [hre him, hρ, OnePoint.coe_eq_coe] at hw
      subst hw
      have h₁ := hz him
      have h₂ := hw' (Complex.ofReal_im _)
      rw [Complex.ofReal_re] at h₂
      obtain ⟨r, hr, h₃⟩ := hon s z.re
      rw [hre him, h₃, Complex.ofReal_re]
      exact ⟨(lt_min h₁.1 h₂.1).trans_le hr.1, hr.2.trans_lt (max_lt h₁.2 h₂.2)⟩
    · exact (hoff s him h).elim

end DefectTQFT.RTDefect

end
