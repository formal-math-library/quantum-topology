/-
Closed curves over the arcs of Schubert's normal form with a given height.
-/
import Canon.Lemmas.Knot.PillowLink.Curve

/-!
# Changing the height of the curves over Schubert's normal form

The curves of `Canon.Lemmas.Knot.PillowLink.Curve` have the height `sin t` over the pillowcase.
Multiplying the height by a positive function changes neither that they are nowhere tangent to the
rays from the origin nor that they meet every ray at most once.

## Main results

* `ComplementaryLemmas.TwoBridge.exists_deriv_lift_ne`
* `ComplementaryLemmas.TwoBridge.exists_of_lift_eq_smul`
* `ComplementaryLemmas.TwoBridge.sq_cos_mul_sin_lt_one`
-/

open Real Set Knot.PillowLink

namespace ComplementaryLemmas.TwoBridge

variable {p : ℕ} {q : ℤ}

/-- If the height is the sine times a positive function, then the velocity of a curve over the arcs
is nowhere a multiple of its position. -/
theorem exists_deriv_lift_ne (hc : IsCoprime (p : ℤ) q) (hq : Odd q) (c : ℤ) {κ : ℝ → ℝ}
    (hκ : Differentiable ℝ κ) (hpos : ∀ t, 0 < κ t) (t μ : ℝ) :
    ∃ k, deriv (fun s => lift (across q s) (along p c s) (sin s * κ s) k) t ≠
      μ * lift (across q t) (along p c t) (sin t * κ t) k := by
  by_contra! h
  set X := across q t with hX
  set Y := along p c t with hY
  set x' := total⁻¹ * speed t - q * (total⁻¹ * speed (t - π)) with hx'
  set y' := -(p * (total⁻¹ * speed (t - π))) with hy'
  have hd : HasDerivAt (fun s => clock (s - π)) (total⁻¹ * speed (t - π)) t := by
    simpa using (hasDerivAt_clock (t - π)).comp_sub_const t π
  have dx : HasDerivAt (fun s => π * across q s) (π * x') t :=
    ((hasDerivAt_clock t).sub (hd.const_mul _)).const_mul π
  have dy : HasDerivAt (fun s => π * along p c s) (π * y') t :=
    ((hd.const_mul _).const_sub _).const_mul π
  have h0 : -sin (π * X) * (π * x') = μ * cos (π * X) := dx.cos.deriv.symm.trans (h 0)
  have h1 : -sin (π * Y) * (π * y') = μ * cos (π * Y) := dy.cos.deriv.symm.trans (h 1)
  have h2 : cos t * κ t + sin t * deriv κ t = μ * (sin t * κ t) :=
    ((hasDerivAt_sin t).mul (hκ t).hasDerivAt).deriv.symm.trans (h 2)
  have h3 : cos (π * X) * (π * x') * sin (π * Y) + sin (π * X) * (cos (π * Y) * (π * y')) =
      μ * (sin (π * X) * sin (π * Y)) := (dx.sin.mul dy.sin).deriv.symm.trans (h 3)
  have ht : sin t ≠ 0 := fun e => by
    have h4 := sin_sq_add_cos_sq t
    rw [e, zero_mul, zero_mul, mul_zero, add_zero] at h2
    simp [e, (mul_eq_zero.1 h2).resolve_right (hpos t).ne'] at h4
  have hx0 : π * x' ≠ 0 := by
    refine mul_ne_zero pi_ne_zero ?_
    rw [hx', mul_left_comm, ← mul_sub]
    exact mul_ne_zero (inv_ne_zero total_pos.ne') (speed_sub_ne_zero hq ht)
  have hcor := sin_ne_zero_or (p := p) (c := c) hc ht
  rw [← hX, ← hY] at hcor
  have sx := sin_sq_add_cos_sq (π * X)
  have sy := sin_sq_add_cos_sq (π * Y)
  generalize π * x' = a at *
  generalize π * y' = b at *
  generalize sin (π * X) = S at *
  generalize sin (π * Y) = T at *
  generalize cos (π * X) = C at *
  generalize cos (π * Y) = D at *
  have key : S * T * (μ ^ 2 + a ^ 2 + b ^ 2) = 0 := by
    linear_combination (-μ) * h3 - T * a * h0 - S * b * h1
  have hne : μ ^ 2 + a ^ 2 + b ^ 2 ≠ 0 := by positivity
  rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hne) with rfl | rfl
  · have hC : C ≠ 0 := by rintro rfl; simp at sx
    obtain rfl : μ = 0 := (mul_eq_zero.1 (show μ * C = 0 by linarith)).resolve_right hC
    have hT := hcor.resolve_left (by simp)
    exact mul_ne_zero (mul_ne_zero hC hx0) hT (by linarith)
  · have hD : D ≠ 0 := by rintro rfl; simp at sy
    obtain rfl : μ = 0 := (mul_eq_zero.1 (show μ * D = 0 by linarith)).resolve_right hD
    exact mul_ne_zero (hcor.resolve_right (by simp)) hx0 (by linarith)

/-- If the heights are positive multiples of the sine, then the curves over the arcs meet every ray
at most once: two times with the same ray differ by `k` whole periods, and the bridges differ by
`k p` modulo two. -/
theorem exists_of_lift_eq_smul (hc : IsCoprime (p : ℤ) q) (hq : Odd q) {c c' : ℤ}
    {t t' μ κ κ' : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hκ' : 0 < κ')
    (h : lift (across q t) (along p c t) (sin t * κ) =
      μ • lift (across q t') (along p c' t') (sin t' * κ')) :
    ∃ k : ℤ, t' = t + k * (2 * π) ∧ (2 : ℤ) ∣ c' - c - k * p := by
  obtain rfl := eq_one_of_lift_eq_smul hμ h
  rw [one_smul] at h
  obtain ⟨m, s, hs, rfl⟩ := exists_add_int_mul_two_pi t
  obtain ⟨m', s', hs', rfl⟩ := exists_add_int_mul_two_pi t'
  have hper : ∀ (c m : ℤ) (s h : ℝ), lift (across q (s + m * (2 * π)))
      (along p c (s + m * (2 * π))) h = lift (across q s) (along p (c - m * p) s) h :=
    fun c m s h => by
      obtain ⟨r, rfl⟩ := hq
      refine lift_eq_iff.2 ⟨rfl, m * r, 0, .inl ⟨?_, ?_⟩⟩
      · rw [across_add_int_mul_two_pi]
        push_cast
        ring
      · rw [along_add_int_mul_two_pi, along, along]
        push_cast
        ring
  rw [hper, hper, sin_add_int_mul_two_pi, sin_add_int_mul_two_pi] at h
  have hsin := (lift_eq_iff.1 h).1
  have hneg : ∀ {s : ℝ}, s ∈ Ico 0 (2 * π) → (s ≤ π ↔ 0 ≤ sin s) := fun {s} hs => by
    refine ⟨sin_nonneg_of_nonneg_of_le_pi hs.1, fun h => ?_⟩
    by_contra! h1
    have := sin_pos_of_pos_of_lt_pi (x := s - π) (by linarith) (by linarith [hs.2])
    rw [sin_sub_pi] at this
    linarith
  have hside : s ≤ π ↔ s' ≤ π := by
    rw [hneg hs, hneg hs', ← mul_nonneg_iff_of_pos_right hκ, hsin, mul_nonneg_iff_of_pos_right hκ']
  obtain ⟨rfl, n, hn⟩ := eq_of_lift_eq hc hq (t := s) (t' := s') (by
    rcases le_or_gt s π with h1 | h1
    · exact .inl ⟨⟨hs.1, h1⟩, hs'.1, hside.1 h1⟩
    · exact .inr ⟨⟨h1.le, hs.2.le⟩, (not_le.1 fun h2 => h1.not_ge (hside.2 h2)).le, hs'.2.le⟩) h
  exact ⟨m' - m, by push_cast; ring, n, by rw [← hn]; ring⟩

/-- The curves over the arcs do not run over the points of the pillowcase on the axis of the first
coordinate, for which the first coordinate is an integer and the second half an odd integer. -/
theorem sq_cos_mul_sin_lt_one (hc : IsCoprime (p : ℤ) q) (hq : Odd q) (c : ℤ) (t : ℝ) :
    (cos (π * across q t) * sin (π * along p c t)) ^ 2 < 1 := by
  have hC := cos_sq_le_one (π * across q t)
  have hT := sin_sq_le_one (π * along p c t)
  rw [mul_pow]
  refine lt_of_le_of_ne (mul_le_one₀ hC (sq_nonneg _) hT) fun h => ?_
  have hC1 : cos (π * across q t) ^ 2 = 1 := by nlinarith [sq_nonneg (cos (π * across q t))]
  have hT1 : sin (π * along p c t) ^ 2 = 1 := by rwa [hC1, one_mul] at h
  -- the first coordinate is an integer and the second is half an odd integer
  obtain ⟨m, hm⟩ := exists_intCast_eq (x := across q t) (by
    rw [← sq_eq_zero_iff]
    linarith [sin_sq_add_cos_sq (π * across q t)])
  obtain ⟨n, hn⟩ := cos_eq_zero_iff.1 (show cos (π * along p c t) = 0 by
    rw [← sq_eq_zero_iff]
    linarith [sin_sq_add_cos_sq (π * along p c t)])
  have hn2 : 2 * along p c t = 2 * n + 1 :=
    mul_left_cancel₀ pi_ne_zero (by linarith)
  obtain ⟨k, s, hs, rfl⟩ := exists_add_int_mul_two_pi t
  rw [across_add_int_mul_two_pi] at hm
  rw [along_add_int_mul_two_pi] at hn2
  rcases le_or_gt s π with h1 | h1
  · rw [along_of_mem ⟨hs.1, h1⟩] at hn2
    have : 2 * (c - k * p) = 2 * n + 1 := by exact_mod_cast hn2
    omega
  · obtain ⟨r, rfl⟩ : ∃ r, r + π = s := ⟨s - π, by ring⟩
    rw [across_add_pi ⟨by linarith, by linarith [hs.2]⟩] at hm
    rw [along_add_pi] at hn2
    obtain ⟨u, v, huv⟩ := hc
    obtain ⟨i, rfl⟩ := hq
    have huv' : (u * p + v * (2 * i + 1) : ℝ) = 1 := by exact_mod_cast huv
    push_cast at hm
    obtain ⟨w, hw⟩ : ∃ w : ℤ, clock r = w := by
      refine ⟨1 - 2 * i * k - m - i * (u * (2 * c - 2 * k * p - 2 * n - 1) +
        2 * v * (1 - 2 * i * k - m)), ?_⟩
      push_cast
      linear_combination (2 * i * clock r) * huv' + i * u * hn2 + (1 - 2 * i * v) * hm
    rw [hw] at hn2
    have : 2 * (c - p * w - k * p) = 2 * n + 1 := by exact_mod_cast hn2
    omega

end ComplementaryLemmas.TwoBridge
