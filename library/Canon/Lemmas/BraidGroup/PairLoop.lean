import Canon.Lemmas.BraidGroup.LoopDegree

/-!
# Standard loops of pairs of points in a disc with real punctures

For punctures on the real axis and two base points on the unit circle below the real axis, this
file builds the loops of the configuration space of pairs that generate its fundamental group in
Bigelow's presentation, and computes the winding homomorphism on them:

* `BraidGroup.exists_lasso`: a loop of the first base point that runs below the real axis to a
  small circle about one puncture, once counterclockwise round it and back; with the second
  base point at rest it is sent to `q`;
* `BraidGroup.exists_exchange`: two arcs below the real axis along which the two base points
  change places, forming a simple closed curve run counterclockwise; the pair is sent to `t`;
* `BraidGroup.windingHom_fst_eq_zero_of_rays`: a loop of the first base point that meets no ray
  going straight up from a puncture is sent to a power of `t`.
-/

namespace BraidGroup

open unitInterval

/-- The point `(-3 - 4i)/5` lies on the unit circle. -/
theorem norm_mk_neg_three_fifths : ‖(⟨-3 / 5, -4 / 5⟩ : ℂ)‖ = 1 := by
  have h : ((-3 / 5 : ℝ) * (-3 / 5) + (-4 / 5) * (-4 / 5)) = 1 := by norm_num
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [h]

/-- The point `(3 - 4i)/5` lies on the unit circle. -/
theorem norm_mk_three_fifths : ‖(⟨3 / 5, -4 / 5⟩ : ℂ)‖ = 1 := by
  have h : ((3 / 5 : ℝ) * (3 / 5) + (-4 / 5) * (-4 / 5)) = 1 := by norm_num
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [h]

/-- A lasso about a puncture.  Let the punctures `P` be real, `p` one of them inside the open unit
disc, `r > 0` at most the distance from `p` to any other puncture, and `d₁ ≠ d₂` two points of the
unit circle that are not punctures, `d₁` below the real axis.  Then there is a loop `ξ` at `d₁` in
the punctured disc that avoids `d₂`, stays in the union of the open lower half plane and the open
disc of radius `r` about `p`, and for which the loop of pairs `{ξ, d₂}` is sent to `q` by the
winding homomorphism. -/
theorem exists_lasso (P : Finset ℂ) (hP : ∀ p ∈ P, p.im = 0) (p : ℂ) (hp : p ∈ P)
    (hp1 : ‖p‖ < 1) (r : ℝ) (hr : 0 < r) (hgap : ∀ p' ∈ P, p' ≠ p → r ≤ ‖p' - p‖)
    (d₁ d₂ : puncturedDisc P) (hd₁ : ‖(d₁ : ℂ)‖ = 1) (hd₂ : ‖(d₂ : ℂ)‖ = 1)
    (h₁ : (d₁ : ℂ).im < 0) (hne : d₁ ≠ d₂) :
    ∃ (ξ : Path d₁ d₁) (h : ∀ s, ξ s ≠ d₂),
      (∀ s, (ξ s : ℂ).im < 0 ∨ ‖(ξ s : ℂ) - p‖ < r) ∧
      ∀ (c₀ : UnorderedConfigTwo (puncturedDisc P)) (γ : Path c₀ c₀),
        (∀ s, γ s = pairPathPoint ξ.toContinuousMap d₂ h s) →
        windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
          LKMonomial.q := by
  classical
  obtain ⟨ε, hε0, hεr, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ε < 1 - ‖p‖ := by
    refine ⟨min r (1 - ‖p‖) / 2, half_pos (lt_min hr (sub_pos.2 hp1)), ?_, ?_⟩
    · have := min_le_left r (1 - ‖p‖)
      linarith
    · have := min_le_right r (1 - ‖p‖)
      linarith [sub_pos.2 hp1]
  set w : ℂ := -(ε : ℂ) * Complex.I with hw
  have hwn : ‖w‖ = ε := by
    rw [hw, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg hε0.le]
  have hpim : p.im = 0 := hP p hp
  have hcn : ∀ s : ℝ, ‖w * Complex.exp (2 * Real.pi * Complex.I * s)‖ = ε := fun s => by
    rw [norm_mul, norm_exp_two_pi_I_mul, mul_one, hwn]
  have hcn1 : ∀ s : ℝ, ‖p + w * Complex.exp (2 * Real.pi * Complex.I * s)‖ < 1 := fun s =>
    calc ‖p + w * Complex.exp (2 * Real.pi * Complex.I * s)‖
        ≤ ‖p‖ + ‖w * Complex.exp (2 * Real.pi * Complex.I * s)‖ := norm_add_le _ _
      _ = ‖p‖ + ε := by rw [hcn]
      _ < 1 := by linarith
  have hcmem : ∀ s : ℝ, p + w * Complex.exp (2 * Real.pi * Complex.I * s) ∈ puncturedDisc P := by
    intro s
    refine ⟨?_, fun hmem => ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (hcn1 s).le
    · have hmem' : p + w * Complex.exp (2 * Real.pi * Complex.I * s) ∈ P := Finset.mem_coe.1 hmem
      by_cases hq : p + w * Complex.exp (2 * Real.pi * Complex.I * s) = p
      · have h0 : w * Complex.exp (2 * Real.pi * Complex.I * s) = 0 := by
          simpa using hq
        have h1 := hcn s
        rw [h0, norm_zero] at h1
        linarith
      · have h1 := hgap _ hmem' hq
        rw [add_sub_cancel_left, hcn] at h1
        linarith
  let b : puncturedDisc P := ⟨p + w, by simpa using hcmem 0⟩
  let circ : Path b b :=
    { toFun := fun s => ⟨p + w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)), hcmem s⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by
        show p + w * Complex.exp (2 * Real.pi * Complex.I * (((0 : I) : ℝ) : ℂ)) = p + w
        simp)
      target' := Subtype.ext (by
        show p + w * Complex.exp (2 * Real.pi * Complex.I * (((1 : I) : ℝ) : ℂ)) = p + w
        simp [Complex.exp_two_pi_mul_I]) }
  have hbim : (p + w).im = -ε := by
    simp [hw, hpim]
  have hbn : ‖p + w‖ < 1 := by simpa using hcn1 0
  have hseg_im : ∀ s : I,
      ((((1 - (s : ℝ)) : ℝ) : ℂ) * (d₁ : ℂ) + ((s : ℝ) : ℂ) * (p + w)).im < 0 := by
    intro s
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hbim]
    have h0 := s.2.1
    have h1' := s.2.2
    have e1 : (1 - (s : ℝ)) * (d₁ : ℂ).im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) h₁.le
    by_cases hs : (s : ℝ) = 0
    · rw [hs]
      linarith
    · have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne h0 (Ne.symm hs)
      nlinarith [mul_pos hs0 hε0]
  have hseg_norm : ∀ s : I,
      ‖(((1 - (s : ℝ)) : ℝ) : ℂ) * (d₁ : ℂ) + ((s : ℝ) : ℂ) * (p + w)‖ ≤
        (1 - (s : ℝ)) + (s : ℝ) * ‖p + w‖ := by
    intro s
    have h0 := s.2.1
    have h1' := s.2.2
    calc _ ≤ ‖(((1 - (s : ℝ)) : ℝ) : ℂ) * (d₁ : ℂ)‖ + ‖((s : ℝ) : ℂ) * (p + w)‖ := norm_add_le _ _
      _ = (1 - (s : ℝ)) + (s : ℝ) * ‖p + w‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hd₁, mul_one,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
  have hseg_mem : ∀ s : I,
      (((1 - (s : ℝ)) : ℝ) : ℂ) * (d₁ : ℂ) + ((s : ℝ) : ℂ) * (p + w) ∈ puncturedDisc P := by
    intro s
    refine ⟨?_, fun hmem => ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have h0 := s.2.1
      have := hseg_norm s
      nlinarith
    · have := hP _ (Finset.mem_coe.1 hmem)
      have h2 := hseg_im s
      rw [this] at h2
      exact lt_irrefl _ h2
  let β : Path d₁ b :=
    { toFun := fun s => ⟨(((1 - (s : ℝ)) : ℝ) : ℂ) * (d₁ : ℂ) + ((s : ℝ) : ℂ) * (p + w), hseg_mem s⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by
        show (((1 - (((0 : I) : ℝ))) : ℝ) : ℂ) * (d₁ : ℂ) + ((((0 : I) : ℝ)) : ℂ) * (p + w) = d₁
        simp)
      target' := Subtype.ext (by
        show (((1 - (((1 : I) : ℝ))) : ℝ) : ℂ) * (d₁ : ℂ) + ((((1 : I) : ℝ)) : ℂ) * (p + w) = p + w
        simp) }
  let ξ : Path d₁ d₁ := (β.trans circ).trans β.symm
  have hrange : ∀ s, ξ s ∈ Set.range β ∪ Set.range circ := by
    intro s
    have h := Set.mem_range_self (f := ξ) s
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at h
    rcases h with (h | h) | h
    exacts [Or.inl h, Or.inr h, Or.inl h]
  have hβ1 : ∀ s, β s = d₁ ∨ ‖(β s : ℂ)‖ < 1 := by
    intro s
    by_cases hs : (s : ℝ) = 0
    · left
      have : s = 0 := Subtype.ext hs
      rw [this]
      exact β.source
    · right
      have h0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
      have := hseg_norm s
      show ‖(((1 - (s : ℝ)) : ℝ) : ℂ) * (d₁ : ℂ) + ((s : ℝ) : ℂ) * (p + w)‖ < 1
      nlinarith
  have hne2 : ∀ s, ξ s ≠ d₂ := by
    intro s hs
    rcases hrange s with ⟨u, hu⟩ | ⟨u, hu⟩
    · rcases hβ1 u with h | h
      · exact hne (h.symm.trans (hu.trans hs))
      · rw [hu, hs, hd₂] at h
        exact lt_irrefl _ h
    · have h := hcn1 (u : ℝ)
      have h' : ‖((circ u : puncturedDisc P) : ℂ)‖ < 1 := h
      rw [hu, hs, hd₂] at h'
      exact lt_irrefl _ h'
  refine ⟨ξ, hne2, fun s => ?_, fun c₀ γ hγ => ?_⟩
  · rcases hrange s with ⟨u, hu⟩ | ⟨u, hu⟩
    · left
      rw [← hu]
      exact hseg_im u
    · right
      rw [← hu]
      show ‖p + w * Complex.exp (2 * Real.pi * Complex.I * (u : ℝ)) - p‖ < r
      rw [add_sub_cancel_left, hcn]
      exact hεr
  · have hd₂P : ∀ p' ∈ P, (d₂ : ℂ) - p' ≠ 0 := fun p' hp' h0 =>
      d₂.2.2 (by rw [sub_eq_zero.1 h0]; exact hp')
    have hzP : ∀ (z : puncturedDisc P), ∀ p' ∈ P, (z : ℂ) - p' ≠ 0 := fun z p' hp' h0 =>
      z.2.2 (by rw [sub_eq_zero.1 h0]; exact hp')
    have hpd : ε < ‖p - (d₂ : ℂ)‖ := by
      have := norm_sub_norm_le (d₂ : ℂ) p
      rw [hd₂, norm_sub_rev] at this
      linarith
    -- the exponent of `q`
    obtain ⟨U, hU, hU1⟩ := exists_lift_conj
      (fun z : puncturedDisc P => ∏ p' ∈ P, ((z : ℂ) - p') * ((d₂ : ℂ) - p')) β circ 1
      (exists_lift_of_continuous
        ⟨fun s => ⟨∏ p' ∈ P, ((β s : ℂ) - p') * ((d₂ : ℂ) - p'),
          Finset.prod_ne_zero_iff.2 fun p' hp' => mul_ne_zero (hzP _ p' hp') (hd₂P p' hp')⟩,
          Continuous.subtype_mk (continuous_finsetProd _ fun p' _ => by fun_prop) _⟩)
      (by
        obtain ⟨L, hL, hL1⟩ := exists_lift_prod P
          (fun p' s => (p + w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) - p') *
            ((d₂ : ℂ) - p'))
          (fun p' => if p' = p then 1 else 0) (by
            intro p' hp'
            by_cases hpp' : p' = p
            · subst hpp'
              obtain ⟨L, hL, hL1⟩ := exists_lift_of_circle (w * ((d₂ : ℂ) - p'))
                (mul_ne_zero (by
                  intro h0
                  rw [h0, norm_zero] at hwn
                  linarith) (hd₂P p' hp'))
              exact ⟨L, fun s => by rw [hL s]; ring, by simpa using hL1⟩
            · obtain ⟨L, hL, hL1⟩ := exists_lift_of_norm_lt ((p - p') * ((d₂ : ℂ) - p'))
                (w * ((d₂ : ℂ) - p')) (by
                  rw [norm_mul, hwn, norm_mul]
                  have := hgap p' hp' hpp'
                  rw [norm_sub_rev] at this
                  exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hεr this)
                    (norm_pos_iff.2 (hd₂P p' hp')))
              exact ⟨L, fun s => by rw [hL s]; ring, by simp [hpp', hL1]⟩)
        refine ⟨L, fun s => hL s, ?_⟩
        rw [hL1, Finset.sum_ite_eq', if_pos hp])
    -- the exponent of `t`
    obtain ⟨V, hV, hV1⟩ := exists_lift_conj
      (fun z : puncturedDisc P => ((z : ℂ) - (d₂ : ℂ)) ^ 2) β circ 0
      (by
        have hβd : ∀ s, (β s : ℂ) - (d₂ : ℂ) ≠ 0 := fun s h0 => by
          have hs : β s = d₂ := Subtype.ext (sub_eq_zero.1 h0)
          rcases hβ1 s with h | h
          · exact hne (h.symm.trans hs)
          · rw [hs, hd₂] at h
            exact lt_irrefl _ h
        exact exists_lift_of_continuous
          ⟨fun s => ⟨((β s : ℂ) - (d₂ : ℂ)) ^ 2, pow_ne_zero 2 (hβd s)⟩,
            Continuous.subtype_mk (by fun_prop) _⟩)
      (by
        obtain ⟨L, hL, hL1⟩ := exists_lift_of_norm_lt (p - (d₂ : ℂ)) w (by rwa [hwn])
        refine ⟨⟨fun s => L s + L s, L.continuous.add L.continuous⟩, fun s => ?_, ?_⟩
        · show Complex.exp (L s + L s) =
            (p + w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) - (d₂ : ℂ)) ^ 2
          rw [Complex.exp_add, hL s]
          ring
        · simp only [ContinuousMap.coe_mk, hL1, Int.cast_zero, mul_zero, add_zero])
    exact windingHom_eq_ofAdd_of_lifts P c₀ γ ξ.toContinuousMap (ContinuousMap.const I d₂) hne2 hγ
      U V 1 0 hU hU1 hV hV1

/-- Two points of the unit circle below the real axis, the first to the left of the second, are
in counterclockwise order. -/
theorem cross_pos_of_lower_unit {x₁ y₁ x₂ y₂ : ℝ} (hn1 : x₁ ^ 2 + y₁ ^ 2 = 1)
    (hn2 : x₂ ^ 2 + y₂ ^ 2 = 1) (h₁ : y₁ < 0) (h₂ : y₂ < 0) (hre : x₁ < x₂) :
    0 < x₁ * y₂ - y₁ * x₂ := by
  have hD : (x₁ * y₂ - y₁ * x₂) * (y₁ + y₂) = (x₁ - x₂) * (1 + x₁ * x₂ + y₁ * y₂) := by
    linear_combination x₁ * hn2 - x₂ * hn1
  have hc : 0 < 1 + x₁ * x₂ + y₁ * y₂ := by
    nlinarith [sq_nonneg (x₁ + x₂), mul_pos (neg_pos.2 h₁) (neg_pos.2 h₂), sq_nonneg (y₁ + y₂)]
  by_contra hcon
  have h3 : 0 ≤ (x₁ * y₂ - y₁ * x₂) * (y₁ + y₂) :=
    mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hcon) (by linarith)
  have h4 : (x₁ - x₂) * (1 + x₁ * x₂ + y₁ * y₂) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hc
  linarith

/-- The exchange of the two base points.  Let the punctures `P` be real and `d₁`, `d₂` two points
of the unit circle below the real axis, `d₁` to the left of `d₂`.  Then there are arcs `τ₁` from
`d₁` to `d₂` and `τ₂` from `d₂` to `d₁` in the punctured disc, both in the open lower half plane
and never at the same point at the same time, such that the closed curve `τ₁` followed by `τ₂` is
simple, and such that the loop of pairs `{τ₁, τ₂}` is sent to `t` by the winding
homomorphism. -/
theorem exists_exchange (P : Finset ℂ) (hP : ∀ p ∈ P, p.im = 0) (d₁ d₂ : puncturedDisc P)
    (hd₁ : ‖(d₁ : ℂ)‖ = 1) (hd₂ : ‖(d₂ : ℂ)‖ = 1) (h₁ : (d₁ : ℂ).im < 0)
    (h₂ : (d₂ : ℂ).im < 0) (hre : (d₁ : ℂ).re < (d₂ : ℂ).re) :
    ∃ (τ₁ : Path d₁ d₂) (τ₂ : Path d₂ d₁) (h : ∀ s, τ₁ s ≠ τ₂ s),
      (∀ s, (τ₁ s : ℂ).im < 0 ∧ (τ₂ s : ℂ).im < 0) ∧ Set.InjOn (τ₁.trans τ₂) (Set.Iio 1) ∧
      ∀ (c₀ : UnorderedConfigTwo (puncturedDisc P)) (γ : Path c₀ c₀),
        (∀ s, γ s = pairPath τ₁.toContinuousMap τ₂.toContinuousMap h s) →
        windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
          LKMonomial.t := by
  classical
  have hn1 : (d₁ : ℂ).re ^ 2 + (d₁ : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (d₁ : ℂ)
    rw [hd₁, Complex.normSq_apply] at this
    nlinarith
  have hn2 : (d₂ : ℂ).re ^ 2 + (d₂ : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (d₂ : ℂ)
    rw [hd₂, Complex.normSq_apply] at this
    nlinarith
  have hD : 0 < (d₁ : ℂ).re * (d₂ : ℂ).im - (d₁ : ℂ).im * (d₂ : ℂ).re :=
    cross_pos_of_lower_unit hn1 hn2 h₁ h₂ hre
  -- points `a d₁ + b d₂` with real coefficients
  have hre_im : ∀ a b : ℝ, ((a : ℂ) * (d₁ : ℂ) + (b : ℂ) * (d₂ : ℂ)).re =
      a * (d₁ : ℂ).re + b * (d₂ : ℂ).re ∧ ((a : ℂ) * (d₁ : ℂ) + (b : ℂ) * (d₂ : ℂ)).im =
      a * (d₁ : ℂ).im + b * (d₂ : ℂ).im := fun a b => by
    rw [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨rfl, rfl⟩
  have him : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
      ((a : ℂ) * (d₁ : ℂ) + (b : ℂ) * (d₂ : ℂ)).im < 0 := by
    intro a b ha hb hab
    rw [(hre_im a b).2]
    have e1 := mul_le_mul_of_nonneg_left (le_max_left (d₁ : ℂ).im (d₂ : ℂ).im) ha
    have e2 := mul_le_mul_of_nonneg_left (le_max_right (d₁ : ℂ).im (d₂ : ℂ).im) hb
    have e3 := mul_neg_of_pos_of_neg hab (max_lt h₁ h₂)
    linarith
  have hmem : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → a + b ≤ 1 →
      (a : ℂ) * (d₁ : ℂ) + (b : ℂ) * (d₂ : ℂ) ∈ puncturedDisc P := by
    intro a b ha hb hab hab1
    refine ⟨?_, fun hm => ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      calc _ ≤ ‖(a : ℂ) * (d₁ : ℂ)‖ + ‖(b : ℂ) * (d₂ : ℂ)‖ := norm_add_le _ _
        _ = a + b := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hd₁, hd₂, mul_one,
            mul_one, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ 1 := hab1
    · have h0 := hP _ (Finset.mem_coe.1 hm)
      have h3 := him a b ha hb hab
      rw [h0] at h3
      exact lt_irrefl _ h3
  have hcoord : ∀ a b a' b' : ℝ, (a : ℂ) * (d₁ : ℂ) + (b : ℂ) * (d₂ : ℂ) =
      (a' : ℂ) * (d₁ : ℂ) + (b' : ℂ) * (d₂ : ℂ) → a = a' ∧ b = b' := by
    intro a b a' b' hab
    have e1 := congrArg Complex.re hab
    have e2 := congrArg Complex.im hab
    rw [(hre_im a b).1, (hre_im a' b').1] at e1
    rw [(hre_im a b).2, (hre_im a' b').2] at e2
    have ha : (a - a') * ((d₁ : ℂ).re * (d₂ : ℂ).im - (d₁ : ℂ).im * (d₂ : ℂ).re) = 0 := by
      linear_combination (d₂ : ℂ).im * e1 - (d₂ : ℂ).re * e2
    have hb : (b - b') * ((d₁ : ℂ).re * (d₂ : ℂ).im - (d₁ : ℂ).im * (d₂ : ℂ).re) = 0 := by
      linear_combination (d₁ : ℂ).re * e2 - (d₁ : ℂ).im * e1
    exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 ha).resolve_right hD.ne'),
      sub_eq_zero.1 ((mul_eq_zero.1 hb).resolve_right hD.ne')⟩
  -- the scaling factor of the second arc
  have hκ : ∀ s : I, 1 / 2 ≤ 1 - 2 * (s : ℝ) * (1 - (s : ℝ)) ∧
      1 - 2 * (s : ℝ) * (1 - (s : ℝ)) ≤ 1 := fun s => by
    have h0 := s.2.1
    have h1' := s.2.2
    constructor
    · nlinarith [sq_nonneg ((s : ℝ) - 1 / 2)]
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1')]
  let τ₁ : Path d₁ d₂ :=
    { toFun := fun s => ⟨(((1 - (s : ℝ)) : ℝ) : ℂ) * (d₁ : ℂ) + ((s : ℝ) : ℂ) * (d₂ : ℂ),
        hmem _ _ (sub_nonneg.2 s.2.2) s.2.1 (by linarith) (by linarith)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by
        show (((1 - (((0 : I) : ℝ))) : ℝ) : ℂ) * (d₁ : ℂ) + ((((0 : I) : ℝ)) : ℂ) * (d₂ : ℂ) = d₁
        simp)
      target' := Subtype.ext (by
        show (((1 - (((1 : I) : ℝ))) : ℝ) : ℂ) * (d₁ : ℂ) + ((((1 : I) : ℝ)) : ℂ) * (d₂ : ℂ) = d₂
        simp) }
  let τ₂ : Path d₂ d₁ :=
    { toFun := fun s => ⟨((((1 - 2 * (s : ℝ) * (1 - (s : ℝ))) * (s : ℝ)) : ℝ) : ℂ) * (d₁ : ℂ) +
          ((((1 - 2 * (s : ℝ) * (1 - (s : ℝ))) * (1 - (s : ℝ))) : ℝ) : ℂ) * (d₂ : ℂ),
        hmem _ _ (mul_nonneg (by linarith [(hκ s).1]) s.2.1)
          (mul_nonneg (by linarith [(hκ s).1]) (sub_nonneg.2 s.2.2))
          (by nlinarith [(hκ s).1]) (by nlinarith [(hκ s).2])⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by
        show ((((1 - 2 * ((0 : I) : ℝ) * (1 - ((0 : I) : ℝ))) * ((0 : I) : ℝ)) : ℝ) : ℂ) *
          (d₁ : ℂ) + ((((1 - 2 * ((0 : I) : ℝ) * (1 - ((0 : I) : ℝ))) * (1 - ((0 : I) : ℝ))) : ℝ)
            : ℂ) * (d₂ : ℂ) = d₂
        simp)
      target' := Subtype.ext (by
        show ((((1 - 2 * ((1 : I) : ℝ) * (1 - ((1 : I) : ℝ))) * ((1 : I) : ℝ)) : ℝ) : ℂ) *
          (d₁ : ℂ) + ((((1 - 2 * ((1 : I) : ℝ) * (1 - ((1 : I) : ℝ))) * (1 - ((1 : I) : ℝ))) : ℝ)
            : ℂ) * (d₂ : ℂ) = d₁
        simp) }
  have hτ₁ : ∀ s : I, (τ₁ s : ℂ) =
      (((1 - (s : ℝ)) : ℝ) : ℂ) * (d₁ : ℂ) + ((s : ℝ) : ℂ) * (d₂ : ℂ) := fun _ => rfl
  have hτ₂ : ∀ s : I, (τ₂ s : ℂ) =
      ((((1 - 2 * (s : ℝ) * (1 - (s : ℝ))) * (s : ℝ)) : ℝ) : ℂ) * (d₁ : ℂ) +
        ((((1 - 2 * (s : ℝ) * (1 - (s : ℝ))) * (1 - (s : ℝ))) : ℝ) : ℂ) * (d₂ : ℂ) := fun _ => rfl
  have hne : ∀ s, τ₁ s ≠ τ₂ s := by
    intro s hs
    have h := congrArg Subtype.val hs
    rw [hτ₁, hτ₂] at h
    obtain ⟨e1, e2⟩ := hcoord _ _ _ _ h
    have h0 := s.2.1
    have h1' := s.2.2
    have hk : (s : ℝ) * (1 - (s : ℝ)) = 0 := by nlinarith
    rcases mul_eq_zero.1 hk with h3 | h3
    · rw [h3] at e1
      norm_num at e1
    · have h4 : (s : ℝ) = 1 := by linarith
      rw [h4] at e2
      norm_num at e2
  have himτ₁ : ∀ s, (τ₁ s : ℂ).im < 0 := fun s =>
    him _ _ (sub_nonneg.2 s.2.2) s.2.1 (by linarith)
  have himτ₂ : ∀ s, (τ₂ s : ℂ).im < 0 := fun s =>
    him _ _ (mul_nonneg (by linarith [(hκ s).1]) s.2.1)
      (mul_nonneg (by linarith [(hκ s).1]) (sub_nonneg.2 s.2.2)) (by nlinarith [(hκ s).1])
  refine ⟨τ₁, τ₂, hne, fun s => ⟨himτ₁ s, himτ₂ s⟩, ?_, fun c₀ γ hγ => ?_⟩
  · -- the closed curve is simple
    intro t ht t' ht' htt
    have ht1 : (t : ℝ) < 1 := ht
    have ht1' : (t' : ℝ) < 1 := ht'
    rw [Path.trans_apply, Path.trans_apply] at htt
    apply Subtype.ext
    by_cases h : (t : ℝ) ≤ 1 / 2 <;> by_cases h' : (t' : ℝ) ≤ 1 / 2
    · rw [dif_pos h, dif_pos h'] at htt
      have e := congrArg Subtype.val htt
      rw [hτ₁, hτ₁] at e
      have := (hcoord _ _ _ _ e).2
      simp only at this
      linarith
    · rw [dif_pos h, dif_neg h'] at htt
      have e := congrArg Subtype.val htt
      rw [hτ₁, hτ₂] at e
      obtain ⟨e1, e2⟩ := hcoord _ _ _ _ e
      simp only at e1 e2
      have h3 : (2 * (t' : ℝ) - 1) * (1 - (2 * (t' : ℝ) - 1)) = 0 := by nlinarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd (by linarith : (t' : ℝ) ≤ 1 / 2) h'
      · linarith
    · rw [dif_neg h, dif_pos h'] at htt
      have e := congrArg Subtype.val htt
      rw [hτ₂, hτ₁] at e
      obtain ⟨e1, e2⟩ := hcoord _ _ _ _ e
      simp only at e1 e2
      have h3 : (2 * (t : ℝ) - 1) * (1 - (2 * (t : ℝ) - 1)) = 0 := by nlinarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd (by linarith : (t : ℝ) ≤ 1 / 2) h
      · linarith
    · rw [dif_neg h, dif_neg h'] at htt
      have e := congrArg Subtype.val htt
      rw [hτ₂, hτ₂] at e
      obtain ⟨e1, e2⟩ := hcoord _ _ _ _ e
      simp only at e1 e2
      have hk := (hκ ⟨2 * (t : ℝ) - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩).1
      simp only at hk
      have h5 : 1 - 2 * (2 * (t : ℝ) - 1) * (1 - (2 * (t : ℝ) - 1)) =
          1 - 2 * (2 * (t' : ℝ) - 1) * (1 - (2 * (t' : ℝ) - 1)) := by nlinarith
      rw [← h5] at e1
      have h6 := mul_left_cancel₀ (by linarith : 1 - 2 * (2 * (t : ℝ) - 1) *
        (1 - (2 * (t : ℝ) - 1)) ≠ 0) e1
      linarith
  · -- the winding homomorphism
    have hτP : ∀ (z : puncturedDisc P), ∀ p ∈ P, (z : ℂ) - p ≠ 0 := fun z p hp h0 =>
      z.2.2 (by rw [sub_eq_zero.1 h0]; exact hp)
    have hslit : ∀ (z : ℂ), z.im < 0 → ∀ p ∈ P, z - p ∈ Complex.slitPlane := fun z hz p hp =>
      Complex.mem_slitPlane_iff.2 (Or.inr (by
        rw [Complex.sub_im, hP p hp, sub_zero]
        exact hz.ne))
    let U : C(I, ℂ) := ⟨fun s => ∑ p ∈ P,
      (Complex.log ((τ₁ s : ℂ) - p) + Complex.log ((τ₂ s : ℂ) - p)),
      continuous_finsetSum _ fun p hp =>
        (Continuous.clog (by fun_prop) fun s => hslit _ (himτ₁ s) p hp).add
          (Continuous.clog (by fun_prop) fun s => hslit _ (himτ₂ s) p hp)⟩
    have hU : ∀ s, Complex.exp (U s) = ∏ p ∈ P, ((τ₁ s : ℂ) - p) * ((τ₂ s : ℂ) - p) := by
      intro s
      show Complex.exp (∑ p ∈ P,
        (Complex.log ((τ₁ s : ℂ) - p) + Complex.log ((τ₂ s : ℂ) - p))) = _
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Complex.exp_add, Complex.exp_log (hτP _ p hp), Complex.exp_log (hτP _ p hp)]
    have hU1 : U 1 = U 0 + 2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) := by
      show ∑ p ∈ P, (Complex.log ((τ₁ 1 : ℂ) - p) + Complex.log ((τ₂ 1 : ℂ) - p)) =
        ∑ p ∈ P, (Complex.log ((τ₁ 0 : ℂ) - p) + Complex.log ((τ₂ 0 : ℂ) - p)) + _
      rw [τ₁.target, τ₂.target, τ₁.source, τ₂.source, Int.cast_zero, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun p _ => add_comm _ _
    -- the difference of the two points, turned by `-i conj (d₁ - d₂)`
    set ce : ℂ := (starRingEnd ℂ) ((d₁ : ℂ) - (d₂ : ℂ)) with hce
    have hce0 : ce ≠ 0 := by
      rw [hce, Ne, map_eq_zero, sub_eq_zero]
      intro h0
      rw [h0] at hre
      exact lt_irrefl _ hre
    have hN : 0 < Complex.normSq ((d₁ : ℂ) - (d₂ : ℂ)) := by
      rw [Complex.normSq_pos, Ne, sub_eq_zero]
      intro h0
      rw [h0] at hre
      exact lt_irrefl _ hre
    have hωre : ∀ s : I, (-Complex.I * ((τ₁ s : ℂ) - (τ₂ s : ℂ)) * ce).re =
        2 * (s : ℝ) * (1 - (s : ℝ)) *
          ((d₁ : ℂ).re * (d₂ : ℂ).im - (d₁ : ℂ).im * (d₂ : ℂ).re) := by
      intro s
      have e1 := hre_im (1 - (s : ℝ)) (s : ℝ)
      have e2 := hre_im ((1 - 2 * (s : ℝ) * (1 - (s : ℝ))) * (s : ℝ))
        ((1 - 2 * (s : ℝ) * (1 - (s : ℝ))) * (1 - (s : ℝ)))
      rw [hτ₁, hτ₂, hce]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, e1.1,
        e1.2, e2.1, e2.2]
      ring
    have hω0 : -Complex.I * ((τ₁ 0 : ℂ) - (τ₂ 0 : ℂ)) * ce =
        ((Complex.normSq ((d₁ : ℂ) - (d₂ : ℂ)) : ℝ) : ℂ) * (-Complex.I) := by
      rw [τ₁.source, τ₂.source, hce, mul_assoc, Complex.mul_conj]
      ring
    have hω1 : -Complex.I * ((τ₁ 1 : ℂ) - (τ₂ 1 : ℂ)) * ce =
        ((Complex.normSq ((d₁ : ℂ) - (d₂ : ℂ)) : ℝ) : ℂ) * Complex.I := by
      rw [τ₁.target, τ₂.target, hce]
      have : -Complex.I * ((d₂ : ℂ) - (d₁ : ℂ)) * (starRingEnd ℂ) ((d₁ : ℂ) - (d₂ : ℂ)) =
          Complex.I * (((d₁ : ℂ) - (d₂ : ℂ)) * (starRingEnd ℂ) ((d₁ : ℂ) - (d₂ : ℂ))) := by ring
      rw [this, Complex.mul_conj]
      ring
    have hωslit : ∀ s : I, -Complex.I * ((τ₁ s : ℂ) - (τ₂ s : ℂ)) * ce ∈ Complex.slitPlane := by
      intro s
      rw [Complex.mem_slitPlane_iff]
      by_cases hs0 : (s : ℝ) = 0
      · right
        have : s = 0 := Subtype.ext hs0
        rw [this, hω0]
        simp [hN.ne']
      · by_cases hs1 : (s : ℝ) = 1
        · right
          have : s = 1 := Subtype.ext hs1
          rw [this, hω1]
          simp [hN.ne']
        · left
          rw [hωre]
          have h0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
          have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs1
          have := mul_pos (mul_pos h0 (sub_pos.2 h1')) hD
          nlinarith
    have hIce : Complex.I * ce ≠ 0 := mul_ne_zero Complex.I_ne_zero hce0
    let V : C(I, ℂ) := ⟨fun s =>
      2 * Complex.log (-Complex.I * ((τ₁ s : ℂ) - (τ₂ s : ℂ)) * ce) -
        2 * Complex.log (Complex.I * ce),
      (continuous_const.mul (Continuous.clog (by fun_prop) hωslit)).sub continuous_const⟩
    have hV : ∀ s, Complex.exp (V s) = ((τ₁ s : ℂ) - (τ₂ s : ℂ)) ^ 2 := by
      intro s
      show Complex.exp (2 * Complex.log (-Complex.I * ((τ₁ s : ℂ) - (τ₂ s : ℂ)) * ce) -
        2 * Complex.log (Complex.I * ce)) = _
      rw [Complex.exp_sub, two_mul, two_mul, Complex.exp_add, Complex.exp_add,
        Complex.exp_log (Complex.slitPlane_ne_zero (hωslit s)), Complex.exp_log hIce,
        div_eq_iff (mul_ne_zero hIce hIce)]
      ring
    have hV1 : V 1 = V 0 + 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) := by
      show 2 * Complex.log (-Complex.I * ((τ₁ 1 : ℂ) - (τ₂ 1 : ℂ)) * ce) -
          2 * Complex.log (Complex.I * ce) =
        2 * Complex.log (-Complex.I * ((τ₁ 0 : ℂ) - (τ₂ 0 : ℂ)) * ce) -
          2 * Complex.log (Complex.I * ce) + _
      rw [hω0, hω1, Complex.log_ofReal_mul hN Complex.I_ne_zero,
        Complex.log_ofReal_mul hN (neg_ne_zero.2 Complex.I_ne_zero), Complex.log_I,
        Complex.log_neg_I]
      push_cast
      ring
    exact windingHom_eq_ofAdd_of_lifts P c₀ γ τ₁.toContinuousMap τ₂.toContinuousMap hne hγ
      U V 0 1 hU hU1 hV hV1

/-- A loop that goes round no puncture.  Let `ξ` be a loop at `d₁` in the punctured disc that
avoids `d₂` and meets no ray going straight up from a puncture: whenever `ξ s` lies on the
vertical line through a puncture `p`, it lies strictly below `p`.  Then the loop of pairs
`{ξ, d₂}` is sent by the winding homomorphism to a power of `t`: its exponent of `q` is `0`. -/
theorem windingHom_fst_eq_zero_of_rays (P : Finset ℂ) (d₁ d₂ : puncturedDisc P) (ξ : Path d₁ d₁)
    (h : ∀ s, ξ s ≠ d₂)
    (hray : ∀ p ∈ P, ∀ s, ((ξ s : ℂ) - p).re = 0 → ((ξ s : ℂ) - p).im < 0)
    (c₀ : UnorderedConfigTwo (puncturedDisc P)) (γ : Path c₀ c₀)
    (hγ : ∀ s, γ s = pairPathPoint ξ.toContinuousMap d₂ h s) :
    (Multiplicative.toAdd (windingHom P c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).1 = 0 := by
  classical
  have hξc : Continuous fun s : I => (ξ s : ℂ) := continuous_subtype_val.comp ξ.continuous
  have hd₂ : ∀ p ∈ P, (d₂ : ℂ) - p ≠ 0 := fun p hp =>
    sub_ne_zero.2 fun e => (show (d₂ : ℂ) ∈ Metric.closedBall 0 1 \ ↑P from d₂.2).2
      (Finset.mem_coe.2 (e ▸ hp))
  have hL : ∀ p ∈ P, ∃ L : C(I, ℂ),
      (∀ s, Complex.exp (L s) = ((ξ s : ℂ) - p) * ((d₂ : ℂ) - p)) ∧
      L 1 = L 0 + 2 * Real.pi * Complex.I * ((0 : ℤ) : ℤ) := by
    intro p hp
    have hmem : ∀ s : I, Complex.I * ((ξ s : ℂ) - p) ∈ Complex.slitPlane := by
      intro s
      rw [Complex.mem_slitPlane_iff]
      by_cases h0 : ((ξ s : ℂ) - p).re = 0
      · left
        have := hray p hp s h0
        rw [Complex.I_mul_re]
        linarith
      · right
        rw [Complex.I_mul_im]
        exact h0
    refine ⟨⟨fun s => Complex.log (Complex.I * ((ξ s : ℂ) - p)) - Real.pi / 2 * Complex.I +
      Complex.log ((d₂ : ℂ) - p),
      ((Continuous.clog (continuous_const.mul (hξc.sub continuous_const)) hmem).sub
        continuous_const).add continuous_const⟩, fun s => ?_, ?_⟩
    · rw [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_sub,
        Complex.exp_log (Complex.slitPlane_ne_zero (hmem s)), Complex.exp_log (hd₂ p hp),
        Complex.exp_pi_div_two_mul_I, mul_div_cancel_left₀ _ Complex.I_ne_zero]
    · simp only [ContinuousMap.coe_mk, ξ.source, ξ.target, Int.cast_zero, mul_zero, add_zero]
  obtain ⟨U, hU, hU1⟩ := exists_lift_prod P (fun p s => ((ξ s : ℂ) - p) * ((d₂ : ℂ) - p))
    (fun _ => 0) hL
  obtain ⟨V, hV⟩ := exists_lift_of_continuous
    ((discriminant P).comp (pairPathPoint ξ.toContinuousMap d₂ h))
  have hV' : ∀ s, Complex.exp (V s) = ((ξ s : ℂ) - (d₂ : ℂ)) ^ 2 := fun s => hV s
  obtain ⟨b, hb⟩ : ∃ b : ℤ, V 1 = V 0 + b * (2 * Real.pi * Complex.I) := by
    apply Complex.exp_eq_exp_iff_exists_int.1
    rw [hV' 1, hV' 0, ξ.source, ξ.target]
  have key := windingHom_eq_ofAdd_of_lifts P c₀ γ ξ.toContinuousMap (.const I d₂) h hγ U V
    (∑ _p ∈ P, (0 : ℤ)) b hU hU1 hV' (by rw [hb]; ring)
  rw [key, Finset.sum_const_zero]
  rfl

end BraidGroup
