/-
Alexander's trick at infinity for smooth embeddings of the plane.
-/
import Canon.Lemmas.FactorizationHomology.SmoothPaths.Proofs.RadialStretch

/-!
# Alexander's trick at infinity

A continuous family of smooth embeddings of the plane in itself that extend to the circle at
infinity by the identity is joined to the identity by a homotopy through smooth embeddings. In a
radial coordinate that grows slowly enough the embeddings move the points less and less in
proportion to their distance from the origin, and so they tend to the identity when they are
conjugated with larger and larger multiplications. The homotopy is continuous as one of maps; the
derivatives need not converge.

## Main results

* `FactorizationHomology.Bridge.exists_homotopy_id`
-/

open Filter Metric Set Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

variable {T : Type*}

/-- A family of maps of the plane conjugated with the multiplication by `c`. -/
def dilate (k : T → ℂ → ℂ) (c : ℝ) (t : T) (w : ℂ) : ℂ :=
  w + c • (k t (c⁻¹ • w) - c⁻¹ • w)

theorem dilate_of_ne_zero (k : T → ℂ → ℂ) {c : ℝ} (hc : c ≠ 0) (t : T) (w : ℂ) :
    dilate k c t w = c • k t (c⁻¹ • w) := by
  rw [dilate, smul_sub, smul_inv_smul₀ hc, add_sub_cancel]

theorem dilate_zero (k : T → ℂ → ℂ) (t : T) (w : ℂ) : dilate k 0 t w = w := by
  simp [dilate]

/-- Maps that move the points less and less in proportion tend to the identity. -/
theorem continuous_dilate [TopologicalSpace T] {k : T → ℂ → ℂ}
    (hk : Continuous fun p : T × ℂ => k p.1 p.2)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t w, ‖k t w - w‖ ≤ ε * ‖w‖ + C) :
    Continuous fun p : (ℝ × T) × ℂ => dilate k p.1.1 p.1.2 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨⟨c, t⟩, w⟩ => ?_
  by_cases hc : c = 0
  · subst hc
    refine ContinuousAt.add (f := fun p : (ℝ × T) × ℂ => p.2) continuousAt_snd ?_
    rw [ContinuousAt, zero_smul, tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (norm_nonneg _),
      fun ε hε => ?_⟩
    obtain ⟨C, hC⟩ := hb (ε / (2 * (‖w‖ + 1))) (by positivity)
    have h1 : ∀ᶠ p : (ℝ × T) × ℂ in 𝓝 ((0, t), w), ‖p.2‖ < ‖w‖ + 1 ∧ |p.1.1| * |C| < ε / 2 := by
      refine (continuous_snd.norm.tendsto' _ _ rfl |>.eventually (gt_mem_nhds (by simp))).and ?_
      exact ((continuous_fst.fst.abs.mul continuous_const).tendsto' (((0 : ℝ), t), w) 0
        (by simp)).eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [h1] with ⟨⟨c, t'⟩, w'⟩ ⟨h2, h3⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using hε
    have h4 := mul_le_mul_of_nonneg_left (hC t' (c⁻¹ • w')) (abs_nonneg c)
    have h5 : |c| * ‖c⁻¹ • w'‖ = ‖w'‖ := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, mul_inv_cancel_left₀ (abs_ne_zero.2 hc)]
    rw [norm_smul, Real.norm_eq_abs]
    refine h4.trans_lt ?_
    rw [mul_add, mul_left_comm, h5]
    have h6 : ε / (2 * (‖w‖ + 1)) * ‖w'‖ ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg w]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self C) (abs_nonneg c)]
  · have h1 : ContinuousAt (fun p : (ℝ × T) × ℂ => p.1.1⁻¹ • p.2) ((c, t), w) :=
      (continuousAt_fst.fst.inv₀ hc).smul continuousAt_snd
    exact continuousAt_snd.add (continuousAt_fst.fst.smul
      ((hk.continuousAt.comp (f := fun p : (ℝ × T) × ℂ => (p.1.2, p.1.1⁻¹ • p.2))
        (continuousAt_fst.snd.prodMk h1)).sub h1))

theorem exists_squeeze_eq (v : ℂ) : ∃ μ : ℝ, 0 < μ ∧ squeeze 1 v = μ • v :=
  ⟨(√(1 + ‖(1 : ℝ) • v‖ ^ 2))⁻¹, by positivity, rfl⟩

theorem half_le_norm_squeeze {v : ℂ} (hv : 1 ≤ ‖v‖) : 1 / 2 ≤ ‖squeeze 1 v‖ := by
  rw [squeeze, one_smul, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_eq_div, div_le_div_iff₀ two_pos (by positivity), one_mul]
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

theorem norm_squeeze_sq (v : ℂ) : ‖squeeze 1 v‖ ^ 2 * (1 + ‖v‖ ^ 2) = ‖v‖ ^ 2 := by
  rw [squeeze, one_smul, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    inv_pow, Real.sq_sqrt (by positivity), mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul]

/-- In a coordinate in which the radius moves by a bounded amount, maps that are the identity on
the circle at infinity move the points less and less in proportion. -/
theorem norm_sub_le_of_stretch {k : T → ℂ → ℂ} {l : ℝ → ℝ} (h0 : ∀ x, 0 ≤ x → 0 ≤ l x)
    (hl : ∀ t w w', stretch l w' = k t (stretch l w) → |‖w'‖ ^ 2 - ‖w‖ ^ 2| ≤ 2)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ t v, R ≤ ‖v‖ → ‖squeeze 1 (k t v) - squeeze 1 v‖ < ε) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, ∀ t w w', stretch l w' = k t (stretch l w) →
      ‖w' - w‖ ≤ ε * ‖w‖ + C := by
  obtain ⟨R, hR⟩ := hb (ε / 4) (by positivity)
  refine ⟨2 * max R 1 + 2, fun t w w' h => ?_⟩
  have h1 : |‖w'‖ - ‖w‖| ≤ 2 := by
    have h2 := hl t w w' h
    have h3 : |‖w'‖ ^ 2 - ‖w‖ ^ 2| = |‖w'‖ - ‖w‖| * (‖w'‖ + ‖w‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    have h4 : |‖w'‖ - ‖w‖| ≤ ‖w'‖ + ‖w‖ :=
      abs_le.2 ⟨by linarith [norm_nonneg w'], by linarith [norm_nonneg w]⟩
    rw [h3] at h2
    nlinarith [abs_nonneg (‖w'‖ - ‖w‖)]
  have h2 := (abs_le.1 h1).2
  have h3 : ‖w‖ ≤ ‖stretch l w‖ := by
    rw [norm_stretch h0]
    nlinarith [h0 _ (sq_nonneg ‖w‖), norm_nonneg w]
  rcases lt_or_ge ‖stretch l w‖ (max R 1) with h4 | h4
  · have := norm_sub_le w' w
    have := mul_nonneg hε.le (norm_nonneg w)
    linarith
  obtain ⟨μ, hμ, e⟩ := exists_squeeze_eq (stretch l w)
  obtain ⟨μ', hμ', e'⟩ := exists_squeeze_eq (stretch l w')
  have h5 := half_le_norm_squeeze ((le_max_right _ _).trans h4)
  have h6 := hR t _ ((le_max_left _ _).trans h4)
  rw [← h] at h6
  replace e := e.trans (smul_smul _ _ w)
  replace e' := e'.trans (smul_smul _ _ w')
  have hm : 0 < μ * (1 + l (‖w‖ ^ 2)) := mul_pos hμ (by linarith [h0 _ (sq_nonneg ‖w‖)])
  have hm' : 0 < μ' * (1 + l (‖w'‖ ^ 2)) := mul_pos hμ' (by linarith [h0 _ (sq_nonneg ‖w'‖)])
  generalize μ * (1 + l (‖w‖ ^ 2)) = m at e hm
  generalize μ' * (1 + l (‖w'‖ ^ 2)) = m' at e' hm'
  rw [e, norm_smul, Real.norm_of_nonneg hm.le] at h5
  rw [e, e'] at h6
  have h7 : m • (w' - w) = (m' • w' - m • w) + (m - m') • w' := by
    rw [smul_sub, sub_smul]
    abel
  have h8 : m * ‖w' - w‖ ≤ ‖m' • w' - m • w‖ + |m - m'| * ‖w'‖ := by
    rw [← Real.norm_of_nonneg hm.le, ← norm_smul, Real.norm_of_nonneg hm.le, h7, ← Real.norm_eq_abs,
      ← norm_smul]
    exact norm_add_le _ _
  have h9 : |m - m'| * ‖w'‖ ≤ m * 2 + ‖m' • w' - m • w‖ := by
    have h10 := abs_norm_sub_norm_le (m' • w') (m • w)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hm.le, Real.norm_of_nonneg hm'.le] at h10
    have h11 : |m - m'| * ‖w'‖ = |m * (‖w'‖ - ‖w‖) - (m' * ‖w'‖ - m * ‖w‖)| := by
      rw [← abs_of_nonneg (norm_nonneg w'), ← abs_mul, abs_of_nonneg (norm_nonneg w')]
      congr 1
      ring
    rw [h11]
    refine (abs_sub _ _).trans (add_le_add ?_ h10)
    rw [abs_mul, abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left h1 hm.le
  have h10 : m * ‖w' - w‖ ≤ m * (ε * ‖w‖ + 2) := by nlinarith
  have h11 := le_of_mul_le_mul_left h10 hm
  linarith [le_max_right R 1]

/-- Maps that are the identity on the circle at infinity are proper together. -/
theorem exists_norm_le_of_norm_le {k : T → ℂ → ℂ}
    (hb : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ t v, R ≤ ‖v‖ → ‖squeeze 1 (k t v) - squeeze 1 v‖ < ε) (R : ℝ) :
    ∃ R' : ℝ, ∀ t v, ‖k t v‖ ≤ R → ‖v‖ ≤ R' := by
  obtain ⟨R₁, hR₁⟩ := hb (1 / (4 * (1 + R ^ 2))) (by positivity)
  refine ⟨max R₁ (2 * (1 + |R|)), fun t v hv => ?_⟩
  by_contra! h
  have h1 := hR₁ t v ((le_max_left _ _).trans h.le)
  rw [norm_sub_rev] at h1
  have h2 := (le_max_right _ _).trans_lt h
  have h3 := norm_squeeze_sq v
  have h4 := norm_squeeze_sq (k t v)
  have h5 := (norm_sub_norm_le _ _).trans_lt h1
  have h6 := norm_squeeze_one_lt v
  have h7 := norm_squeeze_one_lt (k t v)
  have h8 := norm_nonneg (squeeze 1 v)
  have h9 := norm_nonneg (squeeze 1 (k t v))
  rw [lt_div_iff₀ (by positivity)] at h5
  have h10 : ‖k t v‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have h11 : 4 * (1 + R ^ 2) ≤ 1 + ‖v‖ ^ 2 := by
    rw [← sq_abs R]
    nlinarith [abs_nonneg R]
  generalize ‖squeeze 1 v‖ = a at *
  generalize ‖squeeze 1 (k t v)‖ = b at *
  have h12 : 1 ≤ (1 - b ^ 2) * (1 + R ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h10 (show 0 ≤ 1 - b ^ 2 by nlinarith)]
  have h13 : (1 - a ^ 2) * (4 * (1 + R ^ 2)) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left h11 (show 0 ≤ 1 - a ^ 2 by nlinarith)]
  have h14 : (a - b) * (4 * (1 + R ^ 2)) * (a + b) ≤ 1 * (a + b) :=
    mul_le_mul_of_nonneg_right h5.le (by positivity)
  linarith [show (a - b) * (4 * (1 + R ^ 2)) * (a + b) =
    4 * ((1 - b ^ 2) * (1 + R ^ 2)) - (1 - a ^ 2) * (4 * (1 + R ^ 2)) by ring]

variable [TopologicalSpace T] [CompactSpace T]

theorem exists_norm_le {k : T → ℂ → ℂ} (hk : Continuous fun p : T × ℂ => k p.1 p.2) (R : ℝ) :
    ∃ R' : ℝ, ∀ t v, ‖v‖ ≤ R → ‖k t v‖ ≤ R' := by
  obtain ⟨C, hC⟩ := ((isCompact_univ (X := T)).prod
    (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn hk.continuousOn
  exact ⟨C, fun t v hv => hC (t, v) ⟨mem_univ _, mem_closedBall_zero_iff.2 hv⟩⟩

/-- **Alexander's trick at infinity**: a family of embeddings of the plane in itself that are the
identity on the circle at infinity is joined to the identity through embeddings. -/
theorem exists_homotopy_id {k : T → ℂ → ℂ} (hk : Continuous fun p : T × ℂ => k p.1 p.2)
    (he : ∀ t, IsPlaneEmbedding (k t))
    (hb : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ t v, R ≤ ‖v‖ → ‖squeeze 1 (k t v) - squeeze 1 v‖ < ε) :
    ∃ H : I × T → ℂ → ℂ, Continuous (fun p : (I × T) × ℂ => H p.1 p.2) ∧
      (∀ p, IsPlaneEmbedding (H p)) ∧ (∀ t, H (0, t) = k t) ∧ (∀ t, H (1, t) = id) ∧
        ∀ s t, k t = id → H (s, t) = id := by
  obtain ⟨l, hl, hlm, h0, hr⟩ := exists_stretch (exists_norm_le hk) (exists_norm_le_of_norm_le hb)
  have h0' : ∀ x, 0 ≤ x → 0 ≤ l x := fun x hx => h0.trans (hlm hx)
  have hS := isPlaneEmbedding_stretch hl hlm h0
  let e : ℂ ≃ₜ ℂ := hS.isOpenEmbedding.toHomeomorphOfSurjective (surjective_stretch hl h0')
  have he' : ∀ z, stretch l (e.symm z) = z := e.apply_symm_apply
  have hes : IsPlaneEmbedding e.symm := isPlaneEmbedding_id.of_comp_eq hS he'
  let κ : T → ℂ → ℂ := fun t w => e.symm (k t (e w))
  have hκ : Continuous fun p : T × ℂ => κ p.1 p.2 :=
    e.symm.continuous.comp (hk.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  have hd := continuous_dilate hκ fun ε hε => by
    obtain ⟨C, hC⟩ := norm_sub_le_of_stretch h0' hr hb hε
    exact ⟨C, fun t w => hC t w _ (he' _)⟩
  refine ⟨fun p v => e (dilate κ (1 - p.1) p.2 (e.symm v)), ?_, fun p => ?_, fun t => ?_,
    fun t => ?_, fun s t h => ?_⟩
  · exact e.continuous.comp (hd.comp (((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst.fst)).prodMk continuous_fst.snd).prodMk (e.symm.continuous.comp
        continuous_snd)))
  · refine hS.comp (IsPlaneEmbedding.comp (g := dilate κ (1 - p.1) p.2) ?_ hes)
    by_cases hp : 1 - (p.1 : ℝ) = 0
    · rw [hp, funext (dilate_zero κ p.2)]
      exact isPlaneEmbedding_id
    · rw [funext (dilate_of_ne_zero κ hp p.2)]
      exact (isPlaneEmbedding_real_smul hp).comp ((hes.comp ((he p.2).comp hS)).comp
        (isPlaneEmbedding_real_smul (inv_ne_zero hp)))
  · funext v
    simp [dilate, κ]
  · funext v
    simp [dilate, κ]
  · funext v
    simp [dilate, κ, h]

end FactorizationHomology.Bridge

end
