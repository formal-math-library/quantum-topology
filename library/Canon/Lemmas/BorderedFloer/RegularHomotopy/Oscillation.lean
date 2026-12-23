/-
Families of closed plane curves made immersed by an oscillation.
-/
import Canon.Lemmas.BorderedFloer.RegularHomotopy.Angle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Families of plane curves made immersed

Let a family of closed plane curves begin and end with immersed curves of the same turning. A small,
fast oscillation makes all curves immersed: its velocity is a loop with mean zero that avoids the
ray against the direction of motion. It is switched on at the first curve and off at the last.

## Main result

* `BorderedFloer.RegularHomotopy.exists_immersed_family`: the family of immersed curves.
-/

open Set Real Function
open scoped ContDiff

noncomputable section

namespace BorderedFloer.RegularHomotopy

/-- The oscillation: a figure eight. -/
def wiggle (s : ℝ) : ℝ × ℝ :=
  (sin (4 * π * s) / (4 * π), -cos (2 * π * s) / (2 * π))

/-- The velocity of the oscillation: a loop with mean zero that avoids the closed negative axis. -/
def wiggleVelocity (s : ℝ) : ℝ × ℝ :=
  (cos (4 * π * s), sin (2 * π * s))

/-- The derivative of the oscillation is its velocity. -/
theorem hasDerivAt_wiggle (s : ℝ) : HasDerivAt wiggle (wiggleVelocity s) s := by
  have l1 : HasDerivAt (fun x : ℝ => 4 * π * x) (4 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (4 * π)
  have l2 : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have h : HasDerivAt wiggle _ s :=
    HasDerivAt.prodMk (l1.sin.div_const (4 * π)) ((l2.cos.neg).div_const (2 * π))
  refine h.congr_deriv ?_
  simp [wiggleVelocity, pi_ne_zero]

/-- The oscillation is smooth. -/
theorem contDiff_wiggle : ContDiff ℝ ∞ wiggle := by unfold wiggle; fun_prop

/-- The oscillation is periodic. -/
theorem wiggle_add_intCast (s : ℝ) (n : ℤ) : wiggle (s + n) = wiggle s := by
  have e1 : 4 * π * (s + n) = 4 * π * s + (2 * n : ℤ) * (2 * π) := by push_cast; ring
  have e2 : 2 * π * (s + n) = 2 * π * s + (n : ℤ) * (2 * π) := by ring
  simp only [wiggle, e1, e2, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- The oscillation is bounded by one. -/
theorem norm_wiggle_le (s : ℝ) : ‖wiggle s‖ ≤ 1 := by
  have hpi := Real.pi_gt_three
  simp only [wiggle, Prod.norm_def, Real.norm_eq_abs, abs_div, abs_neg]
  refine max_le ?_ ?_ <;>
    rw [abs_of_pos (a := (_ : ℝ) * π) (by positivity), div_le_one (by positivity)]
  · linarith [abs_sin_le_one (4 * π * s)]
  · linarith [abs_cos_le_one (2 * π * s)]

/-- A positive push forwards added to a multiple of the velocity of the oscillation is bounded
below by a fifth of the sum of the two sizes. -/
theorem le_norm_add_smul_wiggleVelocity {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (s : ℝ) :
    (a + μ) / 5 ≤ ‖((a, 0) : ℝ × ℝ) + μ • wiggleVelocity s‖ := by
  have hcos : cos (4 * π * s) = 1 - 2 * sin (2 * π * s) ^ 2 := by
    rw [show 4 * π * s = 2 * (2 * π * s) by ring, cos_two_mul]
    linarith [sin_sq_add_cos_sq (2 * π * s)]
  set S := sin (2 * π * s)
  have hS : |S| ≤ 1 := abs_sin_le_one _
  have hx : |a + μ * (1 - 2 * S ^ 2)| ≤ ‖((a, 0) : ℝ × ℝ) + μ • wiggleVelocity s‖ := by
    refine le_trans (le_of_eq ?_) (norm_fst_le _)
    simp [wiggleVelocity, hcos]
  have hy : μ * |S| ≤ ‖((a, 0) : ℝ × ℝ) + μ • wiggleVelocity s‖ := by
    refine le_trans (le_of_eq ?_) (norm_snd_le _)
    simp [wiggleVelocity, abs_of_nonneg hμ, S]
  have hx' := (le_abs_self _).trans hx
  rcases le_total (1 / 2 : ℝ) |S| with h | h
  · have h2 : μ * (1 / 2) ≤ μ * |S| := mul_le_mul_of_nonneg_left h hμ
    have h3 : S ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg S]
    have h4 : μ * S ^ 2 ≤ μ := mul_le_of_le_one_right hμ h3
    linarith
  · have h3 : S ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg S]
    have h4 : μ * S ^ 2 ≤ μ * (1 / 4) := mul_le_mul_of_nonneg_left h3 hμ
    linarith

/-- Angles that differ by a whole turn give one rotation. -/
theorem rotate_add_int_mul_two_pi (θ : ℝ) (n : ℤ) (v : ℝ × ℝ) :
    rotate (θ + n * (2 * π)) v = rotate θ v := by
  simp [rotate, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- A periodic continuous function is bounded. -/
theorem exists_bound {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    (hp : ∀ t, f (t + 1) = f t) : ∃ M, 0 ≤ M ∧ ∀ t, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  rw [← Function.Periodic.sub_int_mul_eq (f := f) hp (n := ⌊t⌋), mul_one]
  exact (hM _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans (le_max_left _ _)

/-- A positive periodic continuous function is bounded below by a positive number. -/
theorem exists_lower_bound {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ t, f (t + 1) = f t)
    (h : ∀ t, 0 < f t) : ∃ ε > 0, ∀ t, ε ≤ f t := by
  obtain ⟨x, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hf.continuousOn
  refine ⟨f x, h x, fun t => ?_⟩
  rw [← Function.Periodic.sub_int_mul_eq (f := f) hp (x := t) (n := ⌊t⌋), mul_one]
  exact hmin (⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ : t - ⌊t⌋ ∈ Icc (0 : ℝ) 1)

/-- **Families of plane curves become immersed by a small oscillation.** Let the curves `K u` be
closed up to a fixed translation and let `K 0` and `K 1` be immersed with velocities at angles that
grow alike over a period. Then there are immersed curves `G u` with `G 0 = K 0` and `G 1 = K 1` such
that `G u` is as close to `K (c u)` as desired; they are a smooth family if the curves `K u` are. -/
theorem exists_immersed_family {K : ℝ → ℝ → ℝ × ℝ} {p : ℝ × ℝ} {m : ℤ} {θ₀ θ₁ : ℝ → ℝ}
    (hK : Continuous (uncurry K)) (hK' : Continuous fun x : ℝ × ℝ => deriv (K x.1) x.2)
    (hKs : ∀ u, ContDiff ℝ ∞ (K u)) (hKp : ∀ u t, K u (t + 1) = K u t + p)
    (hθ₀ : ContDiff ℝ ∞ θ₀) (hv₀ : ∀ t, ∃ a : ℝ, 0 < a ∧ deriv (K 0) t = rotate (θ₀ t) (a, 0))
    (hp₀ : ∀ t, θ₀ (t + 1) = θ₀ t + 2 * π * m)
    (hθ₁ : ContDiff ℝ ∞ θ₁) (hv₁ : ∀ t, ∃ a : ℝ, 0 < a ∧ deriv (K 1) t = rotate (θ₁ t) (a, 0))
    (hp₁ : ∀ t, θ₁ (t + 1) = θ₁ t + 2 * π * m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℝ → ℝ) (G : ℝ → ℝ → ℝ × ℝ), (∀ u, c u ∈ Icc (0 : ℝ) 1) ∧ Continuous (uncurry G) ∧
      (Continuous fun x : ℝ × ℝ => deriv (G x.1) x.2) ∧ (∀ u, ContDiff ℝ ∞ (G u)) ∧
      (ContDiff ℝ ∞ (uncurry K) → ContDiff ℝ ∞ (uncurry G)) ∧
      (∀ u t, G u (t + 1) = G u t + p) ∧ (∀ u t, dist (K (c u) t) (G u t) < δ) ∧
      (∀ u t, deriv (G u) t ≠ 0) ∧ G 0 = K 0 ∧ G 1 = K 1 := by
  have hKd (u t : ℝ) : deriv (K u) (t + 1) = deriv (K u) t := by
    rw [← deriv_comp_add_const, show (fun s => K u (s + 1)) = fun s => K u s + p from
      funext (hKp u), deriv_add_const]
  have hne {u : ℝ} {θ : ℝ → ℝ} (h : ∀ t, ∃ a : ℝ, 0 < a ∧ deriv (K u) t = rotate (θ t) (a, 0))
      (t : ℝ) : 0 < ‖deriv (K u) t‖ := by
    obtain ⟨a, ha, e⟩ := h t
    have h1 := norm_le_two_mul_norm_rotate (θ t) (a, 0)
    have h2 : a ≤ ‖((a, 0) : ℝ × ℝ)‖ := (le_abs_self a).trans (norm_fst_le ((a, 0) : ℝ × ℝ))
    rw [e]
    linarith
  -- bounds
  obtain ⟨M₁, hM₁⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hK'.continuousOn
  have hM₁' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ‖deriv (K u) t‖ ≤ M₁ := fun u hu t => by
    rw [← Function.Periodic.sub_int_mul_eq (f := deriv (K u)) (hKd u) (n := ⌊t⌋), mul_one]
    exact hM₁ (u, t - ⌊t⌋) ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁' 0 (left_mem_Icc.2 zero_le_one) 0)
  have hd₀ := hθ₀.continuous_deriv (by simp)
  have hd₁ := hθ₁.continuous_deriv (by simp)
  have hdp : ∀ (θ : ℝ → ℝ), (∀ t, θ (t + 1) = θ t + 2 * π * m) → ∀ t,
      deriv θ (t + 1) = deriv θ t := fun θ hθ t => by
    rw [← deriv_comp_add_const, show (fun s => θ (s + 1)) = fun s => θ s + 2 * π * m from
      funext hθ, deriv_add_const]
  obtain ⟨A₀, hA₀, hA₀'⟩ := exists_bound hd₀ (hdp θ₀ hp₀)
  obtain ⟨A₁, hA₁, hA₁'⟩ := exists_bound hd₁ (hdp θ₁ hp₁)
  obtain ⟨ε₀, hε₀, hε₀'⟩ := exists_lower_bound
    ((hKs 0).continuous_deriv (by simp)).norm (fun t => by rw [hKd]) (hne hv₀)
  obtain ⟨ε₁, hε₁, hε₁'⟩ := exists_lower_bound
    ((hKs 1).continuous_deriv (by simp)).norm (fun t => by rw [hKd]) (hne hv₁)
  set ε := min 1 (min ε₀ ε₁) with hε
  have hεpos : 0 < ε := lt_min one_pos (lt_min hε₀ hε₁)
  set R := 10 * (M₁ + 2) with hR
  have hRpos : 0 < R := by positivity
  set B := 2 * R * (A₀ + A₁ + 1) with hB
  obtain ⟨N, hN⟩ := exists_nat_gt (max (B * (20 / ε)) (2 * R / δ + 1))
  have hN1 : B * (20 / ε) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : 2 * R / δ + 1 < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN2
  have hBN : B / N < ε / 20 := by
    rw [div_lt_div_iff₀ hNpos (by norm_num)]
    rw [mul_div_assoc', div_lt_iff₀ hεpos] at hN1
    linarith
  have hδN : 2 * R / N < δ := by
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hδ).1 (show 2 * R / δ < N by linarith)
    linarith
  -- the family
  let c : ℝ → ℝ := fun u => smoothTransition (3 * u - 1)
  let μ : ℝ → ℝ := fun u => smoothTransition (3 * u) * smoothTransition (3 * (1 - u))
  have hc (u) : c u ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hμ (u) : μ u ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  have hcs : ContDiff ℝ ∞ c := smoothTransition.contDiff.comp (by fun_prop)
  have hμs : ContDiff ℝ ∞ μ :=
    (smoothTransition.contDiff.comp (by fun_prop)).mul
      (smoothTransition.contDiff.comp (by fun_prop))
  have hcc := hcs.continuous
  have hμc := hμs.continuous
  let Θ : ℝ → ℝ → ℝ := fun u t => (1 - c u) * θ₀ t + c u * θ₁ t
  have hΘd : ∀ u t, HasDerivAt (Θ u) ((1 - c u) * deriv θ₀ t + c u * deriv θ₁ t) t := fun u t =>
    (((hθ₀.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul (1 - c u)).add
      (((hθ₁.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul (c u))
  let G : ℝ → ℝ → ℝ × ℝ := fun u t =>
    K (c u) t + (μ u * R / N) • rotate (Θ u t) (wiggle (N * t))
  have hGd : ∀ u t, HasDerivAt (G u) (deriv (K (c u)) t +
      (μ u * R / N) • (rotate (Θ u t) ((N : ℝ) • wiggleVelocity (N * t)) +
        ((1 - c u) * deriv θ₀ t + c u * deriv θ₁ t) •
          rotate (Θ u t) (-(wiggle (N * t)).2, (wiggle (N * t)).1))) t := fun u t =>
    (((hKs (c u)).differentiable (by simp)).differentiableAt.hasDerivAt).add
      ((hasDerivAt_rotate (hΘd u t) ((hasDerivAt_wiggle (N * t)).scomp t
        (by simpa using (hasDerivAt_id t).const_mul (N : ℝ)))).const_smul (μ u * R / N))
  have hosc : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      (μ x.1 * R / N) • rotate (Θ x.1 x.2) (wiggle (N * x.2)) := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => Θ x.1 x.2 :=
      ((contDiff_const.sub (hcs.comp contDiff_fst)).mul (hθ₀.comp contDiff_snd)).add
        ((hcs.comp contDiff_fst).mul (hθ₁.comp contDiff_snd))
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => wiggle (N * x.2) :=
      contDiff_wiggle.comp (contDiff_const.mul contDiff_snd)
    have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ => μ x.1 * R / N :=
      ((hμs.comp contDiff_fst).mul contDiff_const).div_const _
    refine h3.smul ?_
    unfold rotate
    exact (((contDiff_fst.comp h2).mul h1.cos).sub ((contDiff_snd.comp h2).mul h1.sin)).prodMk
      (((contDiff_fst.comp h2).mul h1.sin).add ((contDiff_snd.comp h2).mul h1.cos))
  refine ⟨c, G, hc, ?_, ?_, fun u => ?_, fun h => ?_, fun u t => ?_, fun u t => ?_, fun u t => ?_,
    funext fun t => ?_, funext fun t => ?_⟩
  · exact (hK.comp ((hcc.comp continuous_fst).prodMk continuous_snd)).add hosc.continuous
  · simp only [fun x : ℝ × ℝ => (hGd x.1 x.2).deriv]
    have h2 := hθ₀.continuous
    have h3 := hθ₁.continuous
    have h4 : Continuous fun x : ℝ × ℝ => Θ x.1 x.2 := by fun_prop
    have h5 : Continuous wiggle := contDiff_wiggle.continuous
    have h6 : Continuous wiggleVelocity := by unfold wiggleVelocity; fun_prop
    have h7 : Continuous fun x : ℝ × ℝ => deriv (K (c x.1)) x.2 :=
      hK'.comp ((hcc.comp continuous_fst).prodMk continuous_snd)
    have h8 : Continuous fun x : ℝ × ℝ =>
        rotate (Θ x.1 x.2) ((N : ℝ) • wiggleVelocity (N * x.2)) :=
      continuous_rotate.comp (h4.prodMk (by fun_prop))
    have h9 : Continuous fun x : ℝ × ℝ =>
        rotate (Θ x.1 x.2) (-(wiggle (N * x.2)).2, (wiggle (N * x.2)).1) :=
      continuous_rotate.comp (h4.prodMk (by fun_prop))
    have h10 : Continuous fun x : ℝ × ℝ =>
        (1 - c x.1) * deriv θ₀ x.2 + c x.1 * deriv θ₁ x.2 := by fun_prop
    exact h7.add ((((hμc.comp continuous_fst).mul continuous_const).div_const _).smul
      (h8.add (h10.smul h9)))
  · exact (hKs (c u)).add (hosc.comp (contDiff_const.prodMk contDiff_id))
  · exact (h.comp ((hcs.comp contDiff_fst).prodMk contDiff_snd)).add hosc
  · have e : Θ u (t + 1) = Θ u t + (m : ℤ) * (2 * π) := by simp only [Θ, hp₀, hp₁]; ring
    have e' : (N : ℝ) * (t + 1) = N * t + ((N : ℤ) : ℝ) := by push_cast; ring
    simp only [G, hKp, e, e', rotate_add_int_mul_two_pi, wiggle_add_intCast]
    abel
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
    have h3 : ‖rotate (Θ u t) (wiggle (N * t))‖ ≤ 2 :=
      (norm_rotate_le _ _).trans (by linarith [norm_wiggle_le (N * t)])
    have h4 : |μ u * R / N| ≤ R / N := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (hμ u).1 hRpos.le) hNpos.le)]
      gcongr
      exact mul_le_of_le_one_left hRpos.le (hμ u).2
    calc _ ≤ R / N * 2 := mul_le_mul h4 h3 (norm_nonneg _) (by positivity)
      _ = 2 * R / N := by ring
      _ < δ := hδN
  · rw [(hGd u t).deriv]
    have hw : |(1 - c u) * deriv θ₀ t + c u * deriv θ₁ t| ≤ A₀ + A₁ := by
      have a0 := hA₀' t
      have a1 := hA₁' t
      rw [Real.norm_eq_abs] at a0 a1
      calc |(1 - c u) * deriv θ₀ t + c u * deriv θ₁ t|
          ≤ |(1 - c u) * deriv θ₀ t| + |c u * deriv θ₁ t| := abs_add_le _ _
        _ ≤ A₀ + A₁ := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (hc u).2), abs_of_nonneg (hc u).1]
          exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _)
            (sub_le_self _ (hc u).1)).trans a0)
            ((mul_le_of_le_one_left (abs_nonneg _) (hc u).2).trans a1)
    set w := (1 - c u) * deriv θ₀ t + c u * deriv θ₁ t
    have herr : ‖(μ u * R / N * w) •
        rotate (Θ u t) (-(wiggle (N * t)).2, (wiggle (N * t)).1)‖ ≤ B / N := by
      have h3 : ‖rotate (Θ u t) (-(wiggle (N * t)).2, (wiggle (N * t)).1)‖ ≤ 2 := by
        refine (norm_rotate_le _ _).trans ?_
        have := norm_wiggle_le (N * t)
        rw [Prod.norm_def] at this ⊢
        simp only [norm_neg, max_comm ‖(wiggle (N * t)).2‖]
        linarith
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (mul_nonneg (hμ u).1 hRpos.le) hNpos.le)]
      calc μ u * R / N * |w| * _ ≤ 1 * R / N * (A₀ + A₁ + 1) * 2 := by
            have : μ u ≤ 1 := (hμ u).2
            gcongr
            linarith
        _ = B / N := by rw [hB]; ring
    intro e
    rw [smul_add, ← add_assoc, smul_smul, rotate_smul, smul_smul,
      div_mul_cancel₀ _ hNpos.ne'] at e
    have key : ‖deriv (K (c u)) t + (μ u * R) • rotate (Θ u t) (wiggleVelocity (N * t))‖ ≤
        B / N := by
      rw [eq_neg_of_add_eq_zero_left e, norm_neg]
      exact herr
    have hends : ∀ (v : ℝ) (θ : ℝ → ℝ) (e₀ : ℝ), ε ≤ e₀ → c u = v → Θ u t = θ t →
        e₀ ≤ ‖deriv (K v) t‖ →
        (∃ a : ℝ, 0 < a ∧ deriv (K v) t = rotate (θ t) (a, 0)) → False := by
      rintro v θ e₀ he hv hθ hlow ⟨a, ha, ea⟩
      rw [hv, hθ, ea, ← rotate_smul, ← rotate_add] at key
      have k1 := le_norm_add_smul_wiggleVelocity ha.le (mul_nonneg (hμ u).1 hRpos.le) (N * t)
      have k2 := norm_le_two_mul_norm_rotate (θ t)
        ((a, 0) + (μ u * R) • wiggleVelocity (N * t))
      have k3 : e₀ ≤ 2 * a := by
        refine hlow.trans ?_
        rw [ea]
        refine (norm_rotate_le _ _).trans (le_of_eq ?_)
        simp [Prod.norm_def, ha.le, abs_of_pos ha]
      have : 0 ≤ μ u * R := mul_nonneg (hμ u).1 hRpos.le
      linarith
    rcases le_or_gt u (1 / 3) with h3 | h3
    · have : c u = 0 := smoothTransition.zero_of_nonpos (by linarith)
      exact hends 0 θ₀ ε₀ ((min_le_right _ _).trans (min_le_left _ _)) this
        (by simp [Θ, this]) (hε₀' t) (hv₀ t)
    rcases le_or_gt (2 / 3) u with h4 | h4
    · have : c u = 1 := smoothTransition.one_of_one_le (by linarith)
      exact hends 1 θ₁ ε₁ ((min_le_right _ _).trans (min_le_right _ _)) this
        (by simp [Θ, this]) (hε₁' t) (hv₁ t)
    · have hμ1 : μ u = 1 := by
        simp only [μ]
        rw [smoothTransition.one_of_one_le (by linarith),
          smoothTransition.one_of_one_le (by linarith), mul_one]
      rw [hμ1, one_mul] at key
      have k1 := le_norm_add_smul_wiggleVelocity (a := 0) le_rfl zero_le_one (N * t)
      simp only [Prod.mk_zero_zero, zero_add, one_smul] at k1
      have k2 := norm_le_two_mul_norm_rotate (Θ u t) (wiggleVelocity (N * t))
      have k3 : R * ‖rotate (Θ u t) (wiggleVelocity (N * t))‖ ≤ M₁ + B / N := by
        have := norm_sub_le (deriv (K (c u)) t + R • rotate (Θ u t) (wiggleVelocity (N * t)))
          (deriv (K (c u)) t)
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos] at this
        linarith [hM₁' (c u) (hc u) t]
      have k4 : R * (1 / 10) ≤ R * ‖rotate (Θ u t) (wiggleVelocity (N * t))‖ :=
        mul_le_mul_of_nonneg_left (by linarith) hRpos.le
      have k5 : ε ≤ 1 := min_le_left _ _
      linarith
  · have e1 : c 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    have e2 : μ 0 = 0 := by simp [μ]
    simp [G, e1, e2]
  · have e1 : c 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
    have e2 : μ 1 = 0 := by simp [μ]
    simp [G, e1, e2]

end BorderedFloer.RegularHomotopy
