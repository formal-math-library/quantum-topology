/-
Limits of the exact forms of the surface projection on a sheet.
-/
import Canon.Lemmas.RiemannSurface.SectorLogarithm
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Limits of logarithms

If exponentials converge uniformly on a compact connected set, so do the exponents, up to periods.
Hence, where functions `exp (i θ + ∑ a log (z - q) + g)` on half discs converge on a semicircle to
one of the same kind with all `q` at the origin, the exponents add up to that of the limit, the
constant arguments converge up to turns, and by the maximum principle the holomorphic parts
converge uniformly on the closed disc.

## Main results

* `BorderedFloer.Strips.East.exists_tendsto_log`: convergence of logarithms.
* `BorderedFloer.Strips.East.limit_exponent`: the exponents add up.
* `BorderedFloer.Strips.East.tendstoUniformlyOn_regular_part`: the holomorphic parts.
-/

open Set Filter Metric Complex SectorPuncture
open scoped ComplexConjugate Real Topology

noncomputable section

namespace BorderedFloer.Strips.East

variable {ι : Type*} {l : Filter ι}

/-- **Convergence of logarithms**: if exponentials converge uniformly on a compact connected set,
the exponents converge uniformly up to periods. -/
theorem exists_tendsto_log {S : Set ℂ} (hS : IsCompact S) (hSc : IsPreconnected S)
    {L : ι → ℂ → ℂ} {L₀ : ℂ → ℂ} (hL : ∀ᶠ n in l, ContinuousOn (L n) S) (hL₀ : ContinuousOn L₀ S)
    (h : TendstoUniformlyOn (fun n z => exp (L n z)) (fun z => exp (L₀ z)) l S) :
    ∃ k : ι → ℤ, TendstoUniformlyOn (fun n z => L n z - k n * (2 * π * I)) L₀ l S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, tendstoUniformlyOn_empty⟩
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hL₀.neg.cexp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z₀ hz₀)
  set d : ι → ℂ → ℂ := fun n z => exp (L n z - L₀ z)
  have hd : ∀ ε > 0, ∀ᶠ n in l, ∀ z ∈ S, ‖d n z - 1‖ < ε := fun ε hε => by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / (M + 1)) (by positivity)] with n hn z hz
    have h1 := hn z hz
    rw [dist_comm, dist_eq_norm] at h1
    have e : d n z - 1 = (exp (L n z) - exp (L₀ z)) * exp (-L₀ z) := by
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, exp_zero,
        ← sub_eq_add_neg]
    rw [e, norm_mul]
    calc ‖exp (L n z) - exp (L₀ z)‖ * ‖exp (-L₀ z)‖ ≤ ε / (M + 1) * M :=
          mul_le_mul h1.le (hM z hz) (norm_nonneg _) (by positivity)
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        exact (mul_lt_mul_iff_right₀ hε).2 (by linarith)
  have hkn : ∀ᶠ n in l, ∃ k : ℤ, ∀ z ∈ S, L n z - k * (2 * π * I) - L₀ z = log (d n z) := by
    filter_upwards [hd (1 / 2) (by norm_num), hL] with n hn hLn
    have hre : ∀ z ∈ S, 0 < (d n z).re := fun z hz => by
      have := (abs_lt.1 ((abs_re_le_norm _).trans_lt (hn z hz))).1
      simp only [sub_re, one_re] at this
      linarith
    set F := fun z => L n z - L₀ z - log (d n z)
    have hFc : ContinuousOn F S := (hLn.sub hL₀).sub <| fun z hz =>
      ((hLn.sub hL₀).cexp z hz).clog (Or.inl (hre z hz))
    have hF : MapsTo F S (range fun k : ℤ => (k : ℂ) * (2 * π * I)) := fun z hz => by
      have he : exp (L n z - L₀ z) = exp (log (d n z)) := (exp_log (exp_ne_zero _)).symm
      obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 he
      exact ⟨k, by simp only [F, hk, add_sub_cancel_left]⟩
    obtain ⟨k, hk⟩ := hF hz₀
    refine ⟨k, fun z hz => ?_⟩
    have := ((countable_range _).mono hF.image_subset).isTotallyDisconnected _ subset_rfl
      (hSc.image _ hFc) (mem_image_of_mem _ hz) (mem_image_of_mem _ hz₀)
    simp only [F] at this hk
    linear_combination this - hk
  choose! k hk using fun n (hn : ∃ k : ℤ, ∀ z ∈ S,
    L n z - k * (2 * π * I) - L₀ z = log (d n z)) => hn
  refine ⟨k, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.1 (continuousAt_clog one_mem_slitPlane) ε hε
  filter_upwards [hkn, hd δ hδ] with n hn hdn z hz
  rw [dist_comm, dist_eq_norm, hk n hn z hz]
  simpa [dist_eq_norm] using hδs (x := d n z) (by rw [dist_eq_norm]; exact hdn z hz)

/-- The closed upper semicircle of radius `r` is compact and connected. -/
theorem isCompact_isPreconnected_semicircle {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) ∧
      IsPreconnected (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) := by
  refine ⟨(isCompact_sphere _ _).inter_right (isClosed_le continuous_const continuous_im), ?_⟩
  have h : sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im} =
      (fun t : ℝ => (r : ℂ) * exp ((t : ℂ) * I)) '' Icc 0 π := by
    refine Subset.antisymm (fun z hz => ⟨arg z, ⟨arg_nonneg_iff.2 hz.2, arg_le_pi z⟩, ?_⟩) ?_
    · show (r : ℂ) * _ = z
      rw [← mem_sphere_zero_iff_norm.1 hz.1]
      exact norm_mul_exp_arg_mul_I z
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨by simp [abs_of_nonneg hr], show (0 : ℝ) ≤ _ from ?_⟩
      rw [im_ofReal_mul, exp_ofReal_mul_I_im]
      exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  rw [h]
  exact isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))

/-- The logarithms at points tending to the origin converge uniformly on a semicircle to the
logarithm at the origin. -/
theorem tendstoUniformlyOn_upperLog_sub {r : ℝ} (hr : 0 < r) {q : ι → ℝ}
    (hq : Tendsto q l (𝓝 0)) :
    TendstoUniformlyOn (fun n z => upperLog (z - q n)) upperLog l
      (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) := by
  have hS := (isCompact_isPreconnected_semicircle hr.le).1
  have hc : ∀ x ∈ Icc (-(r / 2)) (r / 2) ×ˢ (sphere (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}),
      ContinuousAt (fun x : ℝ × ℂ => upperLog (x.2 - x.1)) x := fun x hx => by
    refine ((differentiableAt_upperLog (sub_ofReal_im_nonneg hx.2.2 x.1)
      (sub_ne_zero.2 fun e => ?_)).continuousAt).comp' (f := fun x : ℝ × ℂ => x.2 - x.1)
      (by fun_prop)
    have := mem_sphere_zero_iff_norm.1 hx.2.1
    rw [e, norm_real, Real.norm_eq_abs] at this
    linarith [abs_le.2 hx.1]
  have hu := (isCompact_Icc.prod hS).uniformContinuousOn_of_continuous
    fun x hx => (hc x hx).continuousWithinAt
  rw [Metric.uniformContinuousOn_iff] at hu
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδs⟩ := hu ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hq (min δ (r / 2))
    (lt_min hδ (by linarith)))] with n hn z hz
  rw [Real.dist_0_eq_abs, lt_min_iff] at hn
  have := hδs ((0 : ℝ), z) ⟨⟨by linarith, by linarith⟩, hz⟩ (q n, z)
    ⟨abs_le.1 hn.2.le, hz⟩ (by simp [Prod.dist_eq, hn.1])
  simpa using this

variable {m : ℕ} {κ : Fin m → ℝ} {q : ι → Fin m → ℝ} {θ : ι → ℝ} {g : ι → ℂ → ℂ}
  {γ θ₀ r R : ℝ} {g₀ : ℂ → ℂ}

/-- The sums of logarithms at points tending to the origin converge uniformly on a semicircle. -/
theorem tendstoUniformlyOn_sum_upperLog (hr : 0 < r)
    (hq : ∀ j, Tendsto (fun n => q n j) l (𝓝 0)) :
    TendstoUniformlyOn (fun n z => ∑ j, (κ j : ℂ) * upperLog (z - q n j))
      (fun z => ((∑ j, κ j : ℝ) : ℂ) * upperLog z) l
      (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) := by
  classical
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  set C := ∑ j, |κ j| + 1
  have hC : 0 < C := by positivity
  filter_upwards [(eventually_all (ι := Fin m)).2 fun j => Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_upperLog_sub hr (hq j)) (ε / C) (by positivity)] with n hn z hz
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ j, ((κ j : ℂ) * upperLog z - κ j * upperLog (z - q n j))‖
      ≤ ∑ j, |κ j| * (ε / C) := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => by
        rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hn j z hz).le (abs_nonneg _)
    _ < ε := by
      rw [← Finset.sum_mul, mul_div_assoc', div_lt_iff₀ hC, mul_comm]
      exact (mul_lt_mul_iff_right₀ hε).2 (lt_add_one _)

/-- The exact forms are eventually continuous on a semicircle. -/
theorem eventually_continuousOn_form (hr : 0 < r) (hrR : r < R)
    (hq : ∀ j, Tendsto (fun n => q n j) l (𝓝 0))
    (hg : ∀ᶠ n in l, DifferentiableOn ℂ (g n) (ball 0 R)) :
    ∀ᶠ n in l, ContinuousOn
      (fun z => (θ n : ℂ) * I + (∑ j, (κ j : ℂ) * upperLog (z - q n j)) + g n z)
      (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) := by
  have hev : ∀ᶠ n in l, ∀ j, |q n j| < r := eventually_all.2 fun j => by
    filter_upwards [Metric.tendsto_nhds.1 (hq j) r hr] with n hn
    simpa using hn
  filter_upwards [hg, hev] with n hn hn'
  refine (continuousOn_const.add (continuousOn_finsetSum _ fun j _ => fun z hz => ?_)).add
    (hn.continuousOn.mono fun z hz => by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz.1]; exact hrR)
  refine (((differentiableAt_upperLog (sub_ofReal_im_nonneg hz.2 _)
    (sub_ne_zero.2 fun e => ?_)).continuousAt.comp' (f := fun w : ℂ => w - q n j)
      (by fun_prop)).const_mul _).continuousWithinAt
  have := mem_sphere_zero_iff_norm.1 hz.1
  rw [e, norm_real, Real.norm_eq_abs] at this
  linarith [hn' j]

/-- Both sides of a convergence of exact forms on a semicircle, up to periods. -/
theorem exists_tendsto_exponents (hr : 0 < r) (hrR : r < R)
    (hq : ∀ j, Tendsto (fun n => q n j) l (𝓝 0))
    (hg : ∀ᶠ n in l, DifferentiableOn ℂ (g n) (ball 0 R)) (hg₀ : DifferentiableOn ℂ g₀ (ball 0 R))
    (hconv : TendstoUniformlyOn
      (fun n z => exp ((θ n : ℂ) * I + (∑ j, κ j * upperLog (z - q n j)) + g n z))
      (fun z => exp ((θ₀ : ℂ) * I + γ * upperLog z + g₀ z)) l
      (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im})) :
    ∃ k : ι → ℤ, TendstoUniformlyOn
      (fun n z => ((θ n - k n * (2 * π) : ℝ) : ℂ) * I + g n z)
      (fun z => ((θ₀ : ℝ) : ℂ) * I + ((γ - ∑ j, κ j : ℝ) : ℂ) * upperLog z + g₀ z) l
      (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) := by
  classical
  set S : Set ℂ := sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  obtain ⟨hSc, hSp⟩ := isCompact_isPreconnected_semicircle hr.le
  have hne : ∀ z ∈ S, z ≠ 0 := fun z hz => norm_pos_iff.1 (by
    rw [mem_sphere_zero_iff_norm.1 hz.1]; exact hr)
  have hlog : ContinuousOn upperLog S := fun z hz =>
    (differentiableAt_upperLog hz.2 (hne z hz)).continuousAt.continuousWithinAt
  have hsub : S ⊆ ball (0 : ℂ) R := fun z hz => by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz.1]; exact hrR
  have hsum := tendstoUniformlyOn_sum_upperLog (κ := κ) hr hq
  obtain ⟨k, hk⟩ := exists_tendsto_log hSc hSp
    (L := fun n z => (θ n : ℂ) * I + (∑ j, (κ j : ℂ) * upperLog (z - q n j)) + g n z)
    (eventually_continuousOn_form hr hrR hq hg)
    (((continuousOn_const).add (continuousOn_const.mul hlog)).add (hg₀.continuousOn.mono hsub))
    hconv
  refine ⟨k, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  simp only [Pi.add_def, Pi.mul_def] at hk
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hk (ε / 2) (by positivity),
    Metric.tendstoUniformlyOn_iff.1 hsum (ε / 2) (by positivity)] with n h1 h2 z hz
  have h3 := h1 z hz
  have h4 := h2 z hz
  rw [dist_eq_norm] at h3 h4 ⊢
  set a := ((θ₀ : ℂ) * I + γ * upperLog z + g₀ z) -
    (((θ n : ℂ) * I + (∑ j, (κ j : ℂ) * upperLog (z - q n j)) + g n z) - k n * (2 * π * I))
  set b := ((∑ j, κ j : ℝ) : ℂ) * upperLog z - ∑ j, (κ j : ℂ) * upperLog (z - q n j)
  refine (le_of_eq (congrArg norm (?_ : _ = a - b))).trans_lt
    ((norm_sub_le a b).trans_lt (by linarith))
  simp only [a, b]
  push_cast
  ring

/-- The imaginary part of a function commuting with conjugation vanishes on the axis. -/
theorem im_eq_zero_of_conj (hs : ∀ z ∈ ball (0 : ℂ) R, g₀ (conj z) = conj (g₀ z)) {x : ℝ}
    (hx : |x| < R) : (g₀ x).im = 0 := by
  have := hs x (by simpa using hx)
  rw [conj_ofReal] at this
  exact conj_eq_iff_im.1 this.symm

/-- **The exponents add up** to that of the limit, and the constant arguments converge to that of
the limit up to turns. -/
theorem limit_exponent [l.NeBot] (hr : 0 < r) (hrR : r < R)
    (hq : ∀ j, Tendsto (fun n => q n j) l (𝓝 0))
    (hg : ∀ᶠ n in l, DifferentiableOn ℂ (g n) (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, g n (conj z) = conj (g n z))
    (hg₀ : DifferentiableOn ℂ g₀ (ball 0 R))
    (hs : ∀ z ∈ ball (0 : ℂ) R, g₀ (conj z) = conj (g₀ z))
    (hconv : TendstoUniformlyOn
      (fun n z => exp ((θ n : ℂ) * I + (∑ j, κ j * upperLog (z - q n j)) + g n z))
      (fun z => exp ((θ₀ : ℂ) * I + γ * upperLog z + g₀ z)) l
      (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im})) :
    (∑ j, κ j = γ) ∧ ∃ k : ι → ℤ, Tendsto (fun n => θ n - k n * (2 * π)) l (𝓝 θ₀) ∧
      TendstoUniformlyOn g g₀ l (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨k, hk⟩ := exists_tendsto_exponents hr hrR hq (hg.mono fun n hn => hn.1) hg₀ hconv
  set A := fun n z => ((θ n - k n * (2 * π) : ℝ) : ℂ) * I + g n z
  set s := γ - ∑ j, κ j with hsdef
  have hend : ∀ x : ℝ, |x| = r → Tendsto (fun n => θ n - k n * (2 * π)) l
      (𝓝 (θ₀ + s * (upperLog x).im)) := fun x hx => by
    have hm : (x : ℂ) ∈ sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im} :=
      ⟨by simpa using hx, show (0 : ℝ) ≤ (x : ℂ).im by simp⟩
    have h1 := (continuous_im.tendsto _).comp (hk.tendsto_at hm)
    have h2 : (((θ₀ : ℝ) : ℂ) * I + (s : ℂ) * upperLog (x : ℂ) + g₀ x).im =
        θ₀ + s * (upperLog x).im := by
      simp [im_eq_zero_of_conj hs (show |x| < R by linarith)]
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [hg] with n hn
    simp [A, im_eq_zero_of_conj hn.2 (show |x| < R by linarith)]
  have h1 := hend r (abs_of_pos hr)
  have h2 := hend (-r) (by rw [abs_neg, abs_of_pos hr])
  rw [upperLog_im_of_pos (by simp) (by simpa using hr), mul_zero, add_zero] at h1
  rw [upperLog_im_of_neg (by simp) (by simpa using hr)] at h2
  have hs0 : s = 0 := by
    have := tendsto_nhds_unique h1 h2
    nlinarith [Real.pi_pos]
  refine ⟨by rw [hsdef] at hs0; linarith, k, h1, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hk (ε / 2) (by positivity),
    Metric.tendsto_nhds.1 h1 (ε / 2) (by positivity)] with n hA hθ z hz
  have h3 := hA z hz
  rw [hs0, dist_eq_norm, ofReal_zero, zero_mul, add_zero] at h3
  rw [Real.dist_eq, abs_sub_comm] at hθ
  set a := (θ₀ : ℂ) * I + g₀ z - (((θ n - k n * (2 * π) : ℝ) : ℂ) * I + g n z)
  set b := ((θ₀ - (θ n - k n * (2 * π)) : ℝ) : ℂ) * I
  have hb : ‖b‖ = |θ₀ - (θ n - k n * (2 * π))| := by
    simp only [b, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
  rw [dist_eq_norm, show g₀ z - g n z = a - b by simp only [a, b]; push_cast; ring]
  exact (norm_sub_le a b).trans_lt (by rw [hb]; linarith)

/-- **The holomorphic parts converge uniformly on the closed disc.** -/
theorem tendstoUniformlyOn_regular_part (hr : 0 < r) (hrR : r < R)
    (hg : ∀ᶠ n in l, DifferentiableOn ℂ (g n) (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, g n (conj z) = conj (g n z))
    (hg₀ : DifferentiableOn ℂ g₀ (ball 0 R))
    (hs : ∀ z ∈ ball (0 : ℂ) R, g₀ (conj z) = conj (g₀ z))
    (hconv : TendstoUniformlyOn g g₀ l (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im})) :
    TendstoUniformlyOn g g₀ l (closedBall 0 r) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv (ε / 2) (by positivity), hg]
    with n hn hgn z hz
  have hd : DiffContOnCl ℂ (fun w => g₀ w - g n w) (ball 0 r) :=
    ((hg₀.sub hgn.1).mono (closedBall_subset_ball hrR)).diffContOnCl_ball subset_rfl
  rw [dist_eq_norm]
  refine (norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := ε / 2) (fun w hw => ?_)
    (by rwa [closure_ball _ hr.ne'])).trans_lt (by linarith)
  rw [frontier_ball _ hr.ne', mem_sphere_zero_iff_norm] at hw
  rcases le_total 0 w.im with h | h
  · rw [← dist_eq_norm]
    exact (hn w ⟨by simpa using hw, h⟩).le
  · have hw' : conj w ∈ ball (0 : ℂ) R := by simpa [hw] using hrR
    rw [← conj_conj w, hs _ hw', hgn.2 _ hw', ← map_sub, norm_conj, ← dist_eq_norm]
    exact (hn _ ⟨by simpa using hw, show (0 : ℝ) ≤ (conj w).im by simpa using h⟩).le

end BorderedFloer.Strips.East
