/-
The size of a neck is determined by the neck.
-/
import Canon.Lemmas.BareCurves.Node.Necks

/-!
# The size of a neck

The square of a function without zeros, times a quadratic polynomial with small zeros, determines
both factors.  So near a node a smoothing is determined by its size.

## Main results

* `BareCurves.Series.eq_of_sq_mul_quadratic_eq`
* `BareCurves.Series.exists_necks_unique`
-/

open Filter Function Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Series

/-- **A neck has one size**: near a square with a double zero, a square times a quadratic polynomial
determines the factors. -/
theorem eq_of_sq_mul_quadratic_eq {V V' : Series} {m m' ρ ρ' : ℝ} (hV : ‖V - monomial 0‖ ≤ 1 / 2)
    (hV' : ‖V' - monomial 0‖ ≤ 1 / 2) (hm : 2 * |m| + |m ^ 2 + 4 * ρ| < 1)
    (h : mulInner (mulInner V V) (quadratic m ρ) = mulInner (mulInner V' V') (quadratic m' ρ')) :
    V = V' ∧ m = m' ∧ ρ = ρ' := by
  have hb : Bijective (mulInner V') := bijective_mulInner (hV'.trans_lt (by norm_num))
  obtain ⟨W, hW⟩ : ∃ W, mulInner (mulInner V' V') W = mulInner V V := by
    obtain ⟨W₁, hW₁⟩ := hb.2 (mulInner V V)
    obtain ⟨W₂, hW₂⟩ := hb.2 W₁
    exact ⟨W₂, by rw [mulInner_assoc, hW₂, hW₁]⟩
  have h1 : mulInner W (quadratic m ρ) = quadratic m' ρ' := by
    refine hb.1 (hb.1 ?_)
    rw [← mulInner_assoc V', ← mulInner_assoc _ W, hW, h, mulInner_assoc]
  -- division by `s ^ 2` with a remainder
  set f := W - monomial 0 with hf
  have h2 (m ρ : ℝ) : shift (shift (quadratic m ρ)) = monomial 0 := by
    simp [quadratic, shift_monomial]
  have h3 : f = (2 * m) • shift f - (m ^ 2 + 4 * ρ) • shift (shift f) := by
    have h4 : shift (shift (mulInner f (quadratic m ρ))) = 0 := by
      rw [hf, map_sub, sub_apply, h1, mulInner_monomial_zero, map_sub, map_sub, h2, h2, sub_self]
    have h5 : mulInner f (monomial 2) = mulInner (monomial 1) (mulInner (monomial 1) f) := by
      rw [← mulInner_assoc, mulInner_monomial, mulInner_comm]
    rw [quadratic, map_add, map_sub, map_smul, map_smul, h5, mulInner_comm f, mulInner_comm f,
      mulInner_monomial_zero, map_add, map_sub, map_smul, map_smul, shift_mulInner, shift_mulInner,
      map_add, map_sub, map_smul, map_smul, shift_mulInner] at h4
    rw [← sub_eq_zero, ← h4]
    abel
  have hs (a : Series) : ‖shift a‖ ≤ ‖a‖ := (shift.le_of_opNorm_le norm_shift_le a).trans_eq
    (one_mul _)
  have h4 : f = 0 := by
    have h5 : ‖f‖ ≤ (2 * |m| + |m ^ 2 + 4 * ρ|) * ‖f‖ := by
      nth_rw 1 [h3]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, add_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two]
      gcongr
      · exact hs f
      · exact (hs _).trans (hs f)
    by_contra h0
    nlinarith [norm_pos_iff.2 h0]
  obtain rfl : W = monomial 0 := sub_eq_zero.1 h4
  rw [mulInner_monomial_zero] at h1
  rw [mulInner_comm, mulInner_monomial_zero] at hW
  have h5 : Injective (mulInner ((2 : ℝ)⁻¹ • (V + V'))) := by
    refine (bijective_mulInner ?_).1
    have h6 : (2 : ℝ)⁻¹ • (V + V') - monomial 0 =
        (2 : ℝ)⁻¹ • ((V - monomial 0) + (V' - monomial 0)) := by module
    rw [h6, norm_smul, norm_inv, Real.norm_two]
    linarith [norm_add_le (V - monomial 0) (V' - monomial 0)]
  refine ⟨h5 ?_, ?_⟩
  · rw [map_smul, smul_apply, smul_apply, map_add, add_apply, add_apply, hW, mulInner_comm V' V,
      add_comm]
  have h6 : m = m' := by
    have h7 := congrArg (fun a => constantTerm (shift a)) h1
    simpa [quadratic, shift_monomial, constantTerm_monomial] using h7
  subst h6
  have h7 := quadratic_apply_zero m ρ
  rw [h1, quadratic_apply_zero] at h7
  exact ⟨rfl, by linarith⟩

variable {F : ℝ × Series × Series → Series × Series} {t₀ : ℝ} {β : Series}

/-- **The smoothings of a node, as necks**: near the node a neck is determined by its size. -/
theorem exists_necks_unique (hF : ∀ᶠ x in 𝓝 (t₀, 0, 0), ContDiffAt ℝ ∞ F x)
    (hP : ‖(F (t₀, 0, 0)).1 - monomial 1‖ ≤ 1 / 8) (hP0 : (F (t₀, 0, 0)).1 0 = 0)
    (hQ : (F (t₀, 0, 0)).2 = mulInner β (F (t₀, 0, 0)).1)
    (hk : (fderiv ℝ F (t₀, 0, 0) (1, 0, 0)).2 0 ≠ β 0 * (fderiv ℝ F (t₀, 0, 0) (1, 0, 0)).1 0) :
    ∃ δ > 0, ∃ (e : ℝ → ℝ × Series × Series) (m : ℝ → ℝ) (U B : ℝ → Series),
      ContDiffOn ℝ ∞ (fun r => (e r, m r, U r, B r)) (ball 0 δ) ∧ e 0 = (t₀, 0, 0) ∧ m 0 = 0 ∧
      mulInner (U 0) (monomial 1) = (F (t₀, 0, 0)).1 ∧ B 0 = β ∧
      (∀ r ∈ ball 0 δ, ‖U r - monomial 0‖ ≤ 1 / 2) ∧
      (∀ r ∈ ball 0 δ, ∀ s : ℂ, 1 / 2 ≤ ‖s‖ → ‖s‖ ≤ 1 →
        ((F (e r)).1.inner s + (e r).2.1.outer s) ^ 2 =
          (U r).inner s ^ 2 * ((s - m r) ^ 2 + 4 * r) ∧
        (F (e r)).2.inner s + (e r).2.2.outer s =
          (B r).inner s * ((F (e r)).1.inner s + (e r).2.1.outer s)) ∧
      ∀ η > 0, ∀ᶠ x in 𝓝 (t₀, 0, 0), ∀ (V B' : Series) (m' ρ : ℝ), ‖V - monomial 0‖ ≤ 1 / 2 →
        (∀ s : ℂ, 1 / 2 ≤ ‖s‖ → ‖s‖ ≤ 1 → ((F x).1.inner s + x.2.1.outer s) ^ 2 =
            V.inner s ^ 2 * ((s - m') ^ 2 + 4 * ρ) ∧
          (F x).2.inner s + x.2.2.outer s =
            B'.inner s * ((F x).1.inner s + x.2.1.outer s)) →
          |ρ| < δ ∧ |ρ| < η ∧ x = e ρ ∧ m' = m ρ ∧ V = U ρ ∧ B' = B ρ := by
  obtain ⟨δ, hδ, e, m, U, B, hs, he0, hm0, hU0, hB0, heq, hu⟩ := exists_necks hF hP hP0 hQ hk
  have hs0 := hs.contDiffAt (ball_mem_nhds 0 hδ)
  have hc := hs0.continuousAt
  have hU1 : ‖U 0 - monomial 0‖ ≤ 1 / 8 := by
    have h1 : U 0 - monomial 0 = shift ((F (t₀, 0, 0)).1 - monomial 1) := by
      rw [← hU0, map_sub, mulInner_comm, shift_mulInner, shift_monomial, if_neg one_ne_zero]
    rw [h1]
    exact (shift.le_of_opNorm_le norm_shift_le _).trans (by rwa [one_mul])
  have hF1 : ContinuousAt (fun r => F (e r)) 0 := by
    refine ContinuousAt.comp (g := F) ?_ hc.fst
    rw [he0]
    exact hF.self_of_nhds.continuousAt
  have hsmall : ∀ᶠ r in 𝓝 0, ‖U r - monomial 0‖ < 1 / 2 ∧
      2 * |m r| + |m r ^ 2 + 4 * r| < 1 ∧ ‖(F (e r)).1 - monomial 1‖ < 1 / 4 ∧
        ‖(e r).2.1‖ < 1 / 4 := by
    have hm : ContinuousAt m 0 := hc.snd.fst
    refine ((hc.snd.snd.fst.sub continuousAt_const).norm.eventually_lt_const
      (hU1.trans_lt (by norm_num))).and (((?_ : ContinuousAt (fun r =>
        2 * |m r| + |m r ^ 2 + 4 * r|) 0).eventually_lt_const (by simp [hm0])).and
          (((hF1.fst.sub continuousAt_const).norm.eventually_lt_const ?_).and
            (hc.fst.snd.fst.norm.eventually_lt_const (by simp [he0]))))
    · exact (hm.abs.const_mul 2).add ((hm.pow 2).add (continuousAt_id.const_mul 4)).abs
    · change ‖(F (e 0)).1 - monomial 1‖ < 1 / 4
      rw [he0]
      exact hP.trans_lt (by norm_num)
  obtain ⟨δ', hδ', h⟩ := eventually_nhds_iff_ball.1 (hsmall.and (ball_mem_nhds 0 hδ))
  have hb := ball_subset_ball (x := (0 : ℝ)) (min_le_left δ' δ)
  have hb' := ball_subset_ball (x := (0 : ℝ)) (min_le_right δ' δ)
  refine ⟨min δ' δ, lt_min hδ' hδ, e, m, U, B, hs.mono hb', he0, hm0, hU0, hB0,
    fun r hr => (h r (hb hr)).1.1.le, fun r hr => heq r (hb' hr), fun η hη => ?_⟩
  filter_upwards [hu (min (min δ' δ) η) ⟨lt_min (lt_min hδ' hδ) hη,
    (min_le_left _ _).trans (min_le_right _ _)⟩] with x hx V B' m' ρ hV hρ
  obtain ⟨r, hr, rfl⟩ := hx (mulInner (mulInner V V) (quadratic m' ρ)) B' fun s hs hs' => by
    rw [inner_mulInner hs', inner_mulInner hs', inner_quadratic hs', ← sq]
    exact hρ s hs hs'
  have hr0 := lt_min_iff.1 (mem_ball_zero_iff.1 hr)
  have hr1 : r ∈ ball 0 (min δ' δ) := mem_ball_zero_iff.2 hr0.1
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := h r (hb hr1)
  obtain ⟨h5, -⟩ := eq_of_inner_add_outer_eq (b := 0) (b' := 0)
    (a := mulInner (mulInner (U r) (U r)) (quadratic (m r) r))
    (a' := mulInner (mulInner V V) (quadratic m' ρ)) fun s hs hs' => by
      rw [inner_mulInner hs', inner_mulInner hs', inner_quadratic hs', inner_mulInner hs',
        inner_mulInner hs', inner_quadratic hs', ← sq, ← sq, ← (hρ s hs hs').1,
        (heq r (hb' hr1) s hs hs').1]
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_sq_mul_quadratic_eq h1.le hV h2 h5
  refine ⟨hr0.1, hr0.2, rfl, rfl, rfl, ?_⟩
  obtain ⟨h6, -⟩ := eq_of_inner_add_outer_eq fun s hs hs' =>
    (inner_mul_inner_add_outer hs hs' B' (F (e r)).1 (e r).2.1).symm.trans
      ((hρ s hs hs').2.symm.trans ((heq r (hb' hr1) s hs hs').2.trans
        (inner_mul_inner_add_outer hs hs' (B r) (F (e r)).1 (e r).2.1)))
  have h7 := norm_le_mulInner_add_crossInner h3.le h4.le (B' - B r)
  rw [map_sub, map_sub, sub_apply, sub_apply, sub_add_sub_comm, h6, sub_self, norm_zero,
    mul_zero] at h7
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h7)

end BareCurves.Series
