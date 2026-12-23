/-
The disc under the saddles of a pair of like parallels.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.SaddleDisc
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Turned

/-!
# The disc under two saddles

In narrow model tubes a point over a small disc about a place away from the crossings lies in one
tube, at almost one angle.  About such a place there is a disc that is small for a given link and
whose rim the link crosses transversally.  The two saddles of a pair of like parallels at this place
move over a still smaller disc only, if they are narrow.

## Main definitions

* `StatementNotions.LikePair.IsSaddleDisc`: the discs.

## Main results

* `StatementNotions.LikePair.exists_isSaddleDisc`: there is one.
* `StatementNotions.LikePair.eventually_mem_roundDisc`: narrow saddles move close to the centre only.
-/

open scoped Topology
open Set Filter Real Canon Lasagna.CableBraid Diagram Braid.ClosedBraid

noncomputable section

namespace StatementNotions.LikePair

variable {m : ℕ} {W : Winding m} {ε η σ γ C κ r s b d A : ℝ} {j : Fin m} {c : ℝ × ℝ}

/-! ### Points over a small disc -/

/-- **Over a small disc.**  Points of narrow model tubes over a small disc about a place away from
the crossings lie in one tube, at almost one angle. -/
theorem eventually_near (hN : Strings.IsNarrow W ε σ γ C) (hW : W.IsWindows η σ γ)
    (hb : ∀ i s₀ t₀, W.Meets j i s₀ t₀ → η ≤ |b - s₀|) (z₀ : ℂ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i θ z, (W.tubePoint ε i (θ, z) 0, W.tubePoint ε i (θ, z) 1) ∈
      roundDisc (W.tubePoint ε j (b, z₀) 0, W.tubePoint ε j (b, z₀) 1) r →
        i = j ∧ ∃ k : ℤ, |θ - b - k * (2 * π)| < κ := by
  have hε := hN.pos
  set c : ℝ × ℝ := (W.tubePoint ε j (b, z₀) 0, W.tubePoint ε j (b, z₀) 1) with hc
  let g : Fin m → ℝ × ℝ → ℝ := fun i p =>
    ((W.radius i p.1 + ε * p.2) * cos (W.turns i * p.1) - c.1) ^ 2 +
      ((W.radius i p.1 + ε * p.2) * sin (W.turns i * p.1) - c.2) ^ 2
  let A : Fin m → Set (ℝ × ℝ) := fun i =>
    Icc (b - π) (b + π) ×ˢ Icc (-(π / 2)) (π / 2) ∩ ({_p | i ≠ j} ∪ {p | κ ≤ |p.1 - b|})
  have hg : ∀ i, Continuous (g i) := fun i => by
    have := (W.contDiff_radius i).continuous
    fun_prop
  have hA : ∀ i, IsCompact (A i) := fun i => (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_const.union (isClosed_le continuous_const (by fun_prop)))
  have hpos : ∀ i, ∀ p ∈ A i, 0 < g i p := by
    rintro i ⟨θ, α⟩ ⟨⟨hθ, hα⟩, hsep⟩
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h => ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
    rw [sq_eq_zero_iff, sub_eq_zero] at h1 h2
    have hr1 := hN.lt_radius i θ
    have hr2 := hN.lt_radius j b
    have hα' : |ε * α| ≤ ε * (π / 2) := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (abs_le.2 hα) hε.le
    have hx := Strings.abs_mul_arctan_lt hε z₀.re
    obtain ⟨hr, k, hk⟩ := (vertProj_cyl_eq_iff (p := (W.radius i θ + ε * α, 0))
      (p' := (W.radius j b + ε * arctan z₀.re, 0)) (θ := W.turns i * θ) (θ' := W.turns j * b)
      (show 0 < W.radius i θ + ε * α by linarith [neg_abs_le (ε * α)])
      (show 0 < W.radius j b + ε * arctan z₀.re by linarith [neg_abs_le (ε * arctan z₀.re)])).1 (by
        ext l
        fin_cases l
        · simpa [vertProj, cyl, hc, Winding.tubePoint, Winding.tubeOffset] using h1
        · simpa [vertProj, cyl, hc, Winding.tubePoint, Winding.tubeOffset] using h2)
    dsimp only at hr hsep hθ
    rcases hW.gap i j θ b ⟨k, hk⟩ (by
      rw [show W.radius i θ - W.radius j b = ε * arctan z₀.re - ε * α by linarith]
      refine (abs_sub _ _).trans_lt ?_
      linarith [hN.le_gap]) with ⟨rfl, n, hn⟩ | ⟨s₀, t₀, hm, -, h3, -⟩
    · have hn0 : n = 0 := by
        have h4 := pi_pos
        have h5 : (-1 : ℝ) < n := by nlinarith [hθ.1]
        have h6 : (n : ℝ) < 1 := by nlinarith [hθ.2]
        have h7 : -1 < n := by exact_mod_cast h5
        have h8 : n < 1 := by exact_mod_cast h6
        omega
      rw [hn0, Int.cast_zero, zero_mul] at hn
      rcases hsep with h | h
      · exact h rfl
      · rw [mem_ofPred_eq, hn, abs_zero] at h
        exact h.not_gt hκ
    · exact (hb _ _ _ hm.symm).not_gt h3
  choose a ha hga using fun i => (hA i).exists_forall_le' (hg i).continuousOn (hpos i)
  have hsmall : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (continuous_pow 2) 0 0 (by simp))
  filter_upwards [eventually_all.2 fun i => hsmall.eventually (gt_mem_nhds (ha i))]
    with r hr i θ z h
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ (b - π)
  rw [zsmul_eq_mul] at hn
  by_contra hcon
  refine (hr i).not_ge ((hga i (θ - n * (2 * π), arctan z.re) ⟨⟨⟨hn.1, by linarith [hn.2]⟩,
    (neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩, ?_⟩).trans ?_)
  · by_contra hcon'
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hcon'
    exact hcon ⟨hcon'.1, n, by rw [sub_right_comm]; exact hcon'.2⟩
  · have e : ∀ u : ℝ, W.turns i * (u - n * (2 * π)) =
        W.turns i * u - (W.turns i * n : ℤ) * (2 * π) := fun u => by push_cast; ring
    simp only [g, (W.periodic_radius i).sub_int_mul_eq, e, cos_sub_int_mul_two_pi,
      sin_sub_int_mul_two_pi]
    simpa [roundDisc, Winding.tubePoint, Winding.tubeOffset, cyl] using h

/-- Points of a model tube with almost the angle and the real part of a given one lie over a disc
about its place. -/
theorem exists_forall_mem_roundDisc (W : Winding m) (ε : ℝ) (j : Fin m) (b : ℝ) (z₀ : ℂ) {r : ℝ}
    (hr : 0 < r) : ∃ κ > 0, ∀ θ z, (∃ k : ℤ, |θ - b - k * (2 * π)| < κ) → |z.re - z₀.re| < κ →
      (W.tubePoint ε j (θ, z) 0, W.tubePoint ε j (θ, z) 1) ∈
        roundDisc (W.tubePoint ε j (b, z₀) 0, W.tubePoint ε j (b, z₀) 1) r := by
  set c : ℝ × ℝ := (W.tubePoint ε j (b, z₀) 0, W.tubePoint ε j (b, z₀) 1) with hc
  let g : ℝ × ℝ → ℝ := fun p =>
    ((W.radius j p.1 + ε * arctan p.2) * cos (W.turns j * p.1) - c.1) ^ 2 +
      ((W.radius j p.1 + ε * arctan p.2) * sin (W.turns j * p.1) - c.2) ^ 2
  have hg : Continuous g := by
    have := (W.contDiff_radius j).continuous
    fun_prop
  have h0 : g (b, z₀.re) < r ^ 2 := by
    simp only [g, hc, Winding.tubePoint, Winding.tubeOffset, cyl]
    simp
    positivity
  obtain ⟨κ, hκ, h⟩ := Metric.eventually_nhds_iff.1 (hg.continuousAt.eventually (gt_mem_nhds h0))
  refine ⟨κ, hκ, fun θ z ⟨k, hk⟩ hz => ?_⟩
  have h1 := h (y := (θ - k * (2 * π), z.re)) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_right_comm]
    exact ⟨hk, hz⟩)
  have e : W.turns j * (θ - k * (2 * π)) = W.turns j * θ - (W.turns j * k : ℤ) * (2 * π) := by
    push_cast; ring
  simp only [g, (W.periodic_radius j).sub_int_mul_eq, e, cos_sub_int_mul_two_pi,
    sin_sub_int_mul_two_pi] at h1
  simpa [roundDisc, Winding.tubePoint, Winding.tubeOffset, cyl] using h1.le

/-- **A disc for two saddles** at the angle `b` of a model tube.  Above it there are points of the
tube alone, almost at this angle, the link has at most one double point, at the centre, and the rim
is crossed transversally and at no double point. -/
structure IsSaddleDisc (W : Winding m) (ε : ℝ) (j : Fin m) (b κ : ℝ) (L : Canon.Link) (c : ℝ × ℝ)
    (r : ℝ) : Prop where
  pos : 0 < r
  centre : (W.tubePoint ε j (b, 7 / 12) 0, W.tubePoint ε j (b, 7 / 12) 1) = c
  near : ∀ i θ z, (W.tubePoint ε i (θ, z) 0, W.tubePoint ε i (θ, z) 1) ∈ roundDisc c r →
    i = j ∧ ∃ k : ℤ, |θ - b - k * (2 * π)| < κ
  small : IsSmallDisc L c r
  eq_centre : ∀ i s j u, L.shadow i s ∈ roundDisc c r → L.shadow i s = L.shadow j u →
    L.curve i s ≠ L.curve j u → L.shadow i s = c
  rim : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
    L.radialSpeed c i s ≠ 0 ∧ ∀ j t, L.shadow i s = L.shadow j t → L.curve i s = L.curve j t

/-- There is such a disc. -/
theorem exists_isSaddleDisc (hN : Strings.IsNarrow W ε σ γ C) (hW : W.IsWindows η σ γ)
    (hb : ∀ i s₀ t₀, W.Meets j i s₀ t₀ → η ≤ |b - s₀|) (hκ : 0 < κ) {L : Canon.Link}
    (hL : L.IsGeneric) : ∃ c r, IsSaddleDisc W ε j b κ L c r := by
  obtain ⟨δ, hδ, hnear⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (eventually_near hN hW hb (7 / 12) hκ)
  obtain ⟨r, hr, hrδ, hs, hc, hrim⟩ := exists_isSmallDisc hL
    (W.tubePoint ε j (b, 7 / 12) 0, W.tubePoint ε j (b, 7 / 12) 1) hδ
  exact ⟨_, r, hr, rfl, hnear ⟨hr, hrδ⟩, hs, hc, hrim⟩

/-! ### Narrow saddles -/

/-- Where the second function is not zero, the angle is almost `b`, and the places between the two
parallels during both saddles have small real parts. -/
theorem eventually_abs_re_lt (b d A : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ θ, bump s b θ ≠ 0 → (∃ k : ℤ, |θ - b - k * (2 * π)| < κ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, 144 * w ^ 2 = τ * bump s b θ -
        Complex.exp ((2 * A * tilt b d θ : ℝ) * Complex.I) → |w.re| < κ) ∧
      ∀ y : ℝ, 144 * y ^ 2 ≤ 1 → |(y * slant b d A θ).re| < κ := by
  let B : ℝ × ℝ → ℝ := fun p => (1 - p.1 ^ 2)⁻¹ - cos (2 * A * tilt b d p.2) +
    |sin (2 * A * tilt b d p.2)|
  have ht : Continuous (tilt b d) := (contDiff_tilt b d).continuous
  have htb : tilt b d b = 0 := tilt_eq_zero_iff.2 (.inl ⟨0, by simp⟩)
  have hB : ContinuousAt B (0, b) := by
    refine ContinuousAt.add (ContinuousAt.sub (ContinuousAt.inv₀ (by fun_prop) (by simp)) ?_) ?_ <;>
      exact Continuous.continuousAt (by fun_prop)
  have hB0 : B (0, b) < 144 * κ ^ 2 := by
    simp only [B, htb]
    simp
    positivity
  have hS : ContinuousAt (fun θ => |sin (A * tilt b d θ)|) b := by fun_prop
  obtain ⟨κ₁, hκ₁, h1⟩ := Metric.eventually_nhds_iff.1 (hB.eventually (gt_mem_nhds hB0))
  obtain ⟨κ₂, hκ₂, h2⟩ := Metric.eventually_nhds_iff.1 (hS.eventually (gt_mem_nhds
    (show |sin (A * tilt b d b)| < κ by simpa [htb] using hκ)))
  obtain ⟨s₀, hs₀, hs⟩ := exists_bump_eq_zero (lt_min (lt_min hκ hκ₁) hκ₂)
  filter_upwards [Ioo_mem_nhdsGT hs₀.1, Ioo_mem_nhdsGT hκ₁] with s hs1 hs2 θ hθ
  have hex : ∃ k : ℤ, |θ - b - k * (2 * π)| < min (min κ κ₁) κ₂ := by
    by_contra! hcon
    exact hθ (hs s hs1 b θ hcon)
  obtain ⟨k, hk⟩ := hex
  have hk1 := hk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hk2 := hk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hk3 := hk.trans_le (min_le_right _ _)
  have e : tilt b d (θ - k * (2 * π)) = tilt b d θ := (periodic_tilt b d).sub_int_mul_eq k
  have hsmall : B (s, θ - k * (2 * π)) < 144 * κ ^ 2 := h1 (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_right_comm,
      abs_of_pos hs2.1]
    exact ⟨hs2.2, hk2⟩)
  have hsmall' : |sin (A * tilt b d (θ - k * (2 * π)))| < κ :=
    h2 (by rwa [Real.dist_eq, sub_right_comm])
  simp only [B, e] at hsmall hsmall'
  refine ⟨⟨k, hk1⟩, fun τ hτ w hw => ?_, fun y hy => ?_⟩
  · have hs01 : s < 1 := by linarith [hs1.2, hs₀.2]
    have h3 := bump_le hs1.1 hs01 b θ
    have h4 := bump_nonneg hs1.1 hs01 b θ
    have h5 : τ * bump s b θ ≤ (1 - s ^ 2)⁻¹ := (mul_le_of_le_one_left h4 hτ.2).trans h3
    have hre := congrArg Complex.re hw
    have him := congrArg Complex.im hw
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at hre
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at him
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im] at hre him
    set v := sin (2 * A * tilt b d θ)
    have h6 := cos_le_one (2 * A * tilt b d θ)
    have h7 : 1 ≤ (1 - s ^ 2)⁻¹ :=
      (one_le_inv₀ (by nlinarith [hs1.1])).2 (by nlinarith [sq_nonneg s])
    by_contra! hcon
    have h8 : κ ^ 2 ≤ w.re ^ 2 := by
      rw [← sq_abs w.re]
      gcongr
    have h9 : |v| < 144 * w.re ^ 2 := by linarith
    have h10 : |v| < 144 * w.im ^ 2 := by linarith
    have h11 := mul_lt_mul'' h9 h10 (abs_nonneg v) (abs_nonneg v)
    rw [abs_mul_abs_self, show v = -(144 * (w.re * w.im + w.im * w.re)) by linarith] at h11
    nlinarith [sq_nonneg (w.re * w.im)]
  · rw [Complex.re_ofReal_mul, slant_re, mul_neg, abs_neg, abs_mul]
    have h3 : |y| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      linarith
    exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans_lt hsmall'

/-- **The saddles move close to the centre only.**  Where the second function is not zero, the
points of a turned tube that both saddles pass lie over a given disc. -/
theorem eventually_mem_roundDisc (W : Winding m) (ε : ℝ) (j : Fin m) (b d A : ℝ) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ {T : Fin m → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)},
      IsTurned W ε j b d A T → ∀ θ z, bump s b θ ≠ 0 →
        ((∃ t, (z - 7 / 12) ^ 2 = saddleCover s b d A (t, θ)) ∨
          ∃ y : ℝ, z = 7 / 12 + y ∧ 144 * y ^ 2 ≤ 1) → (T j (θ, z) 0, T j (θ, z) 1) ∈
            roundDisc (W.tubePoint ε j (b, 7 / 12) 0, W.tubePoint ε j (b, 7 / 12) 1) r := by
  obtain ⟨κ, hκ, hmem⟩ := exists_forall_mem_roundDisc W ε j b (7 / 12) hr
  filter_upwards [eventually_abs_re_lt b d A hκ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs hs2 T hT θ z hθ hz
  obtain ⟨hk, hcover, hribbon⟩ := hs θ hθ
  have key : ‖z‖ ≤ 1 ∧ |(slant b d A θ * (z - 7 / 12)).re| < κ := by
    rcases hz with ⟨t, ht⟩ | ⟨y, rfl, hy⟩
    · have hψ := bump_nonneg hs2.1 (by linarith [hs2.2]) b θ
      have hτ := Lasagna.GlTwo.restProfile_mem_Icc t
      constructor
      · have h1 := congrArg norm ht
        rw [norm_pow, saddleCover, norm_div, Complex.norm_ofNat] at h1
        have h2 := norm_sub_le (1 : ℂ) (Lasagna.GlTwo.restProfile t * bump s b θ *
          Complex.exp ((-(2 * A * tilt b d θ) : ℝ) * Complex.I))
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one, norm_mul, Complex.norm_real,
          Complex.norm_real, norm_of_nonneg hτ.1, norm_of_nonneg hψ] at h2
        have h3 : bump s b θ ≤ 2 := (bump_le hs2.1 (by linarith [hs2.2]) b θ).trans
          ((inv_le_comm₀ (by nlinarith [hs2.1, hs2.2]) two_pos).2 (by nlinarith [hs2.1, hs2.2]))
        have h4 : ‖z - 7 / 12‖ ≤ 5 / 12 := by
          rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), h1]
          rw [div_le_iff₀ (by norm_num)]
          nlinarith [hτ.2]
        have h5 := norm_add_le (z - 7 / 12) (7 / 12)
        rw [sub_add_cancel] at h5
        norm_num at h5
        linarith
      · refine hcover _ hτ _ ?_
        rw [mul_pow, ht, saddleCover, slant, mul_pow, Complex.I_sq, ← Complex.exp_nat_mul]
        have e1 : Complex.exp ((2 : ℕ) * (((A * tilt b d θ : ℝ) : ℂ) * Complex.I)) =
            Complex.exp ((2 * A * tilt b d θ : ℝ) * Complex.I) := by
          congr 1
          push_cast
          ring
        have e2 : Complex.exp ((-(2 * A * tilt b d θ) : ℝ) * Complex.I) *
            Complex.exp ((2 * A * tilt b d θ : ℝ) * Complex.I) = 1 := by
          rw [← Complex.exp_add, ← Complex.exp_zero]
          congr 1
          push_cast
          ring
        rw [e1]
        push_cast at e2 ⊢
        linear_combination (Lasagna.GlTwo.restProfile t * bump s b θ : ℂ) * e2
    · constructor
      · have h1 : |y| ≤ 1 / 12 := by
          rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
          linarith
        have h2 := norm_add_le (7 / 12 : ℂ) y
        rw [Complex.norm_real, norm_eq_abs] at h2
        norm_num at h2
        linarith
      · rw [add_sub_cancel_left, mul_comm]
        exact hribbon y hy
  rw [hT.self θ z key.1, exp_turn]
  exact hmem θ _ hk (by simpa using key.2)

end StatementNotions.LikePair
