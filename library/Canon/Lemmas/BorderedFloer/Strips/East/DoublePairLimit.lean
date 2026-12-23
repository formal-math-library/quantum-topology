/-
Limits of the pairs of functions on two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSplit
import Mathlib.Analysis.Complex.AbsMax

/-!
# Limits of pairs

On a circle about the puncture the two values of a pair on the merging sheets are the functions of
the pair up to their difference times the mixing, which tends to zero.  So where the values,
shifted on the inner sheet by a constant, converge uniformly there, the maximum principle makes
the two functions converge on the disc, and their common value at the centre fixes the constant.

## Main results

* `BorderedFloer.Strips.East.tendstoUniformlyOn_pair`: the limit, from the circle.
* `BorderedFloer.Strips.East.tendstoUniformlyOn_pair_of_upper`: from the upper semicircle, for
  functions that are real on the axis.
-/

open Set Filter Metric Complex
open scoped ComplexConjugate Topology

noncomputable section

namespace BorderedFloer.Strips.East

variable {ι : Type*} {l : Filter ι} {P Q μ : ι → ℝ} {η₁ η₂ : ι → ℂ → ℂ} {g₁ g₂ : ℂ → ℂ} {r R : ℝ}

/-- The mixing tends to zero uniformly on a circle. -/
theorem tendstoUniformlyOn_sheetMixing (hr : 0 < r) (hP : Tendsto P l (𝓝 0))
    (hQ : Tendsto Q l (𝓝 0)) :
    TendstoUniformlyOn (fun n => sheetMixing (P n) (Q n)) 0 l (sphere 0 r) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hev : ∀ w ∈ sphere (0 : ℂ) r, ∀ᶠ v in 𝓝 (((0 : ℝ), (0 : ℝ)), w),
      ‖sheetMixing v.1.1 v.1.2 v.2‖ < ε := fun w hw => by
    have hw' : 0 < ‖w‖ := (mem_sphere_zero_iff_norm.1 hw).symm ▸ hr
    have hc : ContinuousAt (fun v : (ℝ × ℝ) × ℂ => sheetMixing v.1.1 v.1.2 v.2) ((0, 0), w) :=
      (contDiffAt_sheetCorrection (p := 0) (q := 0) (by simpa using hw') (by simpa using hw')
        0 0 0 (n := 0)).2.continuousAt
    refine hc.norm.eventually_lt continuousAt_const ?_
    show ‖sheetMixing 0 0 w‖ < ε
    rw [sheetMixing_zero (norm_pos_iff.1 hw'), norm_zero]
    exact hε
  have hall : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ w ∈ sphere (0 : ℂ) r,
      ‖sheetMixing x.1 x.2 w‖ < ε :=
    (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually hev
  filter_upwards [(hP.prodMk_nhds hQ).eventually hall] with n hn w hw
  rw [Pi.zero_apply, dist_zero_left]
  exact hn w hw

/-- **The limit of pairs.**  Where the values on the two sheets converge uniformly on a circle,
the functions converge on its disc, and the constant to the difference at the centre. -/
theorem tendstoUniformlyOn_pair (hr : 0 < r) (hrR : r < R) (hP : Tendsto P l (𝓝 0))
    (hQ : Tendsto Q l (𝓝 0)) (hpos : ∀ᶠ n in l, 0 < P n ∧ 0 < Q n)
    (hη : ∀ᶠ n in l, DifferentiableOn ℂ (η₁ n) (ball 0 R) ∧
      DifferentiableOn ℂ (η₂ n) (ball 0 R) ∧ η₁ n 0 = η₂ n 0)
    (hg₁ : DifferentiableOn ℂ g₁ (ball 0 R)) (hg₂ : DifferentiableOn ℂ g₂ (ball 0 R))
    (h₁ : TendstoUniformlyOn
      (fun n w => pairFunction (η₁ n) (η₂ n) (P n) (Q n) (outerRoot (P n) (Q n) w)) g₁ l
      (sphere 0 r))
    (h₂ : TendstoUniformlyOn
      (fun n w => pairFunction (η₁ n) (η₂ n) (P n) (Q n)
        (-((P n * Q n : ℝ) : ℂ) / outerRoot (P n) (Q n) w) + μ n) g₂ l (sphere 0 r)) :
    Tendsto (fun n => (μ n : ℂ)) l (𝓝 (g₂ 0 - g₁ 0)) ∧
      TendstoUniformlyOn η₁ g₁ l (closedBall 0 r) ∧
      TendstoUniformlyOn (fun n w => η₂ n w + μ n) g₂ l (closedBall 0 r) := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    ((hg₁.continuousOn.sub hg₂.continuousOn).mono (sphere_subset_closedBall.trans hsub))
  set L := g₂ 0 - g₁ 0
  set C' := |C| + ‖L‖ + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  set K := 1 + 2 * (C' + 2 + (4 * C' + 4))
  have hK : 0 < K := by positivity
  -- all three distances are small with those on the circle
  have key : ∀ ε > 0, ε ≤ 1 / 8 → ∀ᶠ n in l, dist (μ n : ℂ) L ≤ 2 * (ε * K) ∧
      ∀ w ∈ closedBall (0 : ℂ) r, dist (g₁ w) (η₁ n w) ≤ ε * K ∧
        dist (g₂ w) (η₂ n w + μ n) ≤ ε * K := by
    intro ε hε hε8
    filter_upwards [hpos, hη, Metric.tendstoUniformlyOn_iff.1 h₁ ε hε,
      Metric.tendstoUniformlyOn_iff.1 h₂ ε hε,
      Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_sheetMixing hr hP hQ) ε hε,
      Metric.tendsto_nhds.1 hP (r / 8) (by linarith),
      Metric.tendsto_nhds.1 hQ (r / 8) (by linarith)]
      with n hpn ⟨hd₁, hd₂, h0⟩ hA hB hm hPn hQn
    set b := C' + 2 + ‖(μ n : ℂ)‖ with hb
    set e := ε * (1 + 2 * b) with he
    have hsph : ∀ w ∈ sphere (0 : ℂ) r, ‖η₁ n w - g₁ w‖ ≤ e ∧ ‖η₂ n w + μ n - g₂ w‖ ≤ e := by
      intro w hw
      have hwr := mem_sphere_zero_iff_norm.1 hw
      obtain ⟨s1, s2⟩ := pairFunction_sheets (η₁ := η₁ n) (η₂ := η₂ n)
        (show |P n| < ‖w‖ / 8 by rw [hwr]; simpa [Real.dist_eq] using hPn)
        (show |Q n| < ‖w‖ / 8 by rw [hwr]; simpa [Real.dist_eq] using hQn)
        (mul_pos hpn.1 hpn.2).ne' h0
      have a1 := hA w hw
      have a2 := hB w hw
      have a3 : ‖sheetMixing (P n) (Q n) w‖ < ε := by simpa using hm w hw
      rw [dist_comm, dist_eq_norm, s1] at a1
      rw [dist_comm, dist_eq_norm, s2] at a2
      set D := η₁ n w - η₂ n w
      set m := sheetMixing (P n) (Q n) w
      have hD : ‖D‖ ≤ 2 * b := by
        have hDe : D = (η₁ n w + D * m - g₁ w) - (η₂ n w - D * m + μ n - g₂ w) +
            (g₁ w - g₂ w) + μ n - 2 * (D * m) := by
          simp only [D]; ring
        have hn : ‖D‖ ≤ ε + ε + C' + ‖(μ n : ℂ)‖ + 2 * (‖D‖ * ε) := by
          have hCw : ‖g₁ w - g₂ w‖ ≤ C' := by
            have hCw : ‖g₁ w - g₂ w‖ ≤ C := hC w hw
            rw [hC']
            linarith [le_abs_self C, norm_nonneg L]
          have hDm : ‖2 * (D * m)‖ ≤ 2 * (‖D‖ * ε) := by
            rw [norm_mul, norm_mul, RCLike.norm_ofNat]
            gcongr
          calc ‖D‖ = _ := congrArg norm hDe
            _ ≤ ‖η₁ n w + D * m - g₁ w‖ + ‖η₂ n w - D * m + μ n - g₂ w‖ + ‖g₁ w - g₂ w‖ +
                  ‖(μ n : ℂ)‖ + ‖2 * (D * m)‖ :=
                (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left
                  ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)) _)
            _ ≤ _ := by linarith [a1.le, a2.le]
        nlinarith [norm_nonneg D]
      have hDm : ‖D * m‖ ≤ 2 * b * ε := by
        rw [norm_mul]
        exact mul_le_mul hD a3.le (norm_nonneg _) (by positivity)
      constructor
      · calc ‖η₁ n w - g₁ w‖ = ‖(η₁ n w + D * m - g₁ w) - D * m‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
          _ ≤ _ := by rw [he]; linarith [a1.le]
      · calc ‖η₂ n w + μ n - g₂ w‖ = ‖(η₂ n w - D * m + μ n - g₂ w) + D * m‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
          _ ≤ _ := by rw [he]; linarith [a2.le]
    have hball : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball 0 R) →
        (∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ e) → ∀ w ∈ closedBall (0 : ℂ) r, ‖f w‖ ≤ e :=
      fun {f} hf hfe w hw => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (hf.diffContOnCl_ball hsub) (fun z hz => hfe z (frontier_ball_subset_sphere hz))
        (by rwa [closure_ball _ hr.ne'])
    have c₁ := hball (f := fun w => η₁ n w - g₁ w) (hd₁.sub hg₁) fun w hw => (hsph w hw).1
    have c₂ := hball (f := fun w => η₂ n w + μ n - g₂ w) ((hd₂.add_const _).sub hg₂)
      fun w hw => (hsph w hw).2
    have hc0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
    have hμ : ‖(μ n : ℂ) - L‖ ≤ 2 * e := by
      calc ‖(μ n : ℂ) - L‖ = ‖(η₂ n 0 + μ n - g₂ 0) - (η₁ n 0 - g₁ 0)‖ := by
            rw [h0]; congr 1; simp only [L]; ring
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by linarith [c₁ 0 hc0, c₂ 0 hc0]
    -- the constant is bounded
    have hμb : ‖(μ n : ℂ)‖ ≤ 4 * C' + 4 := by
      have h' := norm_sub_norm_le (μ n : ℂ) L
      have : e ≤ 1 / 8 * (1 + 2 * b) := mul_le_mul_of_nonneg_right hε8 (by positivity)
      have hL : ‖L‖ ≤ C' := by rw [hC']; linarith [abs_nonneg C]
      linarith
    have heK : e ≤ ε * K := mul_le_mul_of_nonneg_left (by linarith) hε.le
    refine ⟨(dist_eq_norm _ _).trans_le (hμ.trans (by linarith)), fun w hw => ⟨?_, ?_⟩⟩ <;>
      rw [dist_comm, dist_eq_norm]
    · exact (c₁ w hw).trans heK
    · exact (c₂ w hw).trans heK
  have small : ∀ δ > 0, ∃ ε > 0, ε ≤ 1 / 8 ∧ 2 * (ε * K) < δ := fun δ hδ => by
    refine ⟨min (1 / 8) (δ / (4 * K)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    calc 2 * (min (1 / 8) (δ / (4 * K)) * K) ≤ 2 * (δ / (4 * K) * K) := by
          gcongr; exact min_le_right _ _
      _ < δ := by field_simp; linarith
  refine ⟨Metric.tendsto_nhds.2 fun δ hδ => ?_, Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_,
    Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_⟩ <;> obtain ⟨ε, hε, hε8, hεK⟩ := small δ hδ
  · exact (key ε hε hε8).mono fun n hn => hn.1.trans_lt hεK
  · exact (key ε hε hε8).mono fun n hn w hw => (hn.2 w hw).1.trans_lt (by nlinarith)
  · exact (key ε hε hε8).mono fun n hn w hw => (hn.2 w hw).2.trans_lt (by nlinarith)

/-- **The limit of pairs from the upper semicircle**, for functions that are real on the axis. -/
theorem tendstoUniformlyOn_pair_of_upper (hr : 0 < r) (hrR : r < R) (hP : Tendsto P l (𝓝 0))
    (hQ : Tendsto Q l (𝓝 0)) (hpos : ∀ᶠ n in l, 0 < P n ∧ 0 < Q n)
    (hη : ∀ᶠ n in l, DifferentiableOn ℂ (η₁ n) (ball 0 R) ∧
      DifferentiableOn ℂ (η₂ n) (ball 0 R) ∧ η₁ n 0 = η₂ n 0)
    (hconj : ∀ᶠ n in l, ∀ x ∈ ball (0 : ℂ) R,
      η₁ n (conj x) = conj (η₁ n x) ∧ η₂ n (conj x) = conj (η₂ n x))
    (hg₁ : DifferentiableOn ℂ g₁ (ball 0 R)) (hg₂ : DifferentiableOn ℂ g₂ (ball 0 R))
    (hgconj : ∀ x ∈ ball (0 : ℂ) R, g₁ (conj x) = conj (g₁ x) ∧ g₂ (conj x) = conj (g₂ x))
    (h₁ : TendstoUniformlyOn
      (fun n w => pairFunction (η₁ n) (η₂ n) (P n) (Q n) (outerRoot (P n) (Q n) w)) g₁ l
      (sphere 0 r ∩ {z | 0 ≤ z.im}))
    (h₂ : TendstoUniformlyOn
      (fun n w => pairFunction (η₁ n) (η₂ n) (P n) (Q n)
        (-((P n * Q n : ℝ) : ℂ) / outerRoot (P n) (Q n) w) + μ n) g₂ l
      (sphere 0 r ∩ {z | 0 ≤ z.im})) :
    Tendsto (fun n => (μ n : ℂ)) l (𝓝 (g₂ 0 - g₁ 0)) ∧
      TendstoUniformlyOn η₁ g₁ l (closedBall 0 r) ∧
      TendstoUniformlyOn (fun n w => η₂ n w + μ n) g₂ l (closedBall 0 r) := by
  have hsym : ∀ᶠ n in l, ∀ w ∈ sphere (0 : ℂ) r,
      pairFunction (η₁ n) (η₂ n) (P n) (Q n) (outerRoot (P n) (Q n) (conj w)) =
        conj (pairFunction (η₁ n) (η₂ n) (P n) (Q n) (outerRoot (P n) (Q n) w)) ∧
      pairFunction (η₁ n) (η₂ n) (P n) (Q n)
          (-((P n * Q n : ℝ) : ℂ) / outerRoot (P n) (Q n) (conj w)) + μ n =
        conj (pairFunction (η₁ n) (η₂ n) (P n) (Q n)
          (-((P n * Q n : ℝ) : ℂ) / outerRoot (P n) (Q n) w) + μ n) := by
    filter_upwards [hpos, hη, hconj, Metric.tendsto_nhds.1 hP (r / 8) (by linarith),
      Metric.tendsto_nhds.1 hQ (r / 8) (by linarith)] with n hpn hηn hcn hPn hQn w hw
    have hwr := mem_sphere_zero_iff_norm.1 hw
    have hp : |P n| < ‖w‖ / 8 := by rw [hwr]; simpa [Real.dist_eq] using hPn
    have hq : |Q n| < ‖w‖ / 8 := by rw [hwr]; simpa [Real.dist_eq] using hQn
    obtain ⟨s1, s2⟩ := pairFunction_sheets (η₁ := η₁ n) (η₂ := η₂ n) hp hq
      (mul_pos hpn.1 hpn.2).ne' hηn.2.2
    obtain ⟨t1, t2⟩ := pairFunction_sheets (η₁ := η₁ n) (η₂ := η₂ n) (w := conj w)
      (by rwa [norm_conj]) (by rwa [norm_conj]) (mul_pos hpn.1 hpn.2).ne' hηn.2.2
    obtain ⟨c1, c2⟩ := hcn w (mem_ball_zero_iff.2 (hwr ▸ hrR))
    rw [s1, s2, t1, t2, (sheetCorrection_conj hp hq 0 0 0).2, c1, c2]
    simp
  have hfull : ∀ {f : ι → ℂ → ℂ} {g : ℂ → ℂ},
      (∀ᶠ n in l, ∀ w ∈ sphere (0 : ℂ) r, f n (conj w) = conj (f n w)) →
      (∀ w ∈ sphere (0 : ℂ) r, g (conj w) = conj (g w)) →
      TendstoUniformlyOn f g l (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) →
      TendstoUniformlyOn f g l (sphere 0 r) := fun {f g} hf hg h => by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε, hf] with n hn hfn z hz
    rcases le_total 0 z.im with hi | hi
    · exact hn z ⟨hz, hi⟩
    · have := hn (conj z) ⟨by simpa using hz, show (0 : ℝ) ≤ (conj z).im by simpa using hi⟩
      rwa [hfn z hz, hg z hz, Complex.dist_conj_conj] at this
  have hgs : ∀ w ∈ sphere (0 : ℂ) r, g₁ (conj w) = conj (g₁ w) ∧ g₂ (conj w) = conj (g₂ w) :=
    fun w hw => hgconj w (mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hw).symm ▸ hrR))
  exact tendstoUniformlyOn_pair hr hrR hP hQ hpos hη hg₁ hg₂
    (hfull (hsym.mono fun n hn w hw => (hn w hw).1) (fun w hw => (hgs w hw).1) h₁)
    (hfull (hsym.mono fun n hn w hw => (hn w hw).2) (fun w hw => (hgs w hw).2) h₂)

end BorderedFloer.Strips.East
