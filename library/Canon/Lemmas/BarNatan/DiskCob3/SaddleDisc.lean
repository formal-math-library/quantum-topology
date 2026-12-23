/-
The saddle between the two smoothings of a crossing is a disc.
-/
import Canon.BarNatan.CylinderCobordism
import Canon.Lemmas.BarNatan.DiskCob3.CrossingFunction
import Canon.Lemmas.Topology.BallCuts
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The saddle is a disc

Let `Σ` be the surface in the cylinder over the disc that joins the two smoothings of a crossing.  A
point `(z, t)` of `Σ` is known by its level `t`, by the imaginary part of `z ^ 2` and by the choice
of a square root.  So `Σ` is the double cover of a rectangle that is branched over one point, and a
disc.

## Main results

* `BarNatan.DiskCob3.isBallPair_saddle`
-/

open Set Metric Topology Real

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)

/-- The surface between the two smoothings of a crossing: the level `0` is the one for `a`. -/
def saddle (a : ℝ) : Set (ℂ × ℝ) :=
  {p | p ∈ solidCylinder ∧ crossingFun (ramp a (-a) p.2) p.1 = 0}

variable {a : ℝ} {p q : ℂ × ℝ}

/-- The square of a point of the saddle, with its real part replaced by a function of the level that
has the same sign. -/
def saddleSq (a : ℝ) (p : ℂ × ℝ) : ℂ := ⟨a * (1 - 2 * p.2), (p.1 ^ 2).im⟩

theorem re_sq_eq (hp : p ∈ saddle a) : (p.1 ^ 2).re =
    a * (1 - 2 * smoothTransition (3 * p.2 - 1)) * smoothTransition (1 - 2 * ‖p.1‖ ^ 2) := by
  have h := sub_eq_zero.1 hp.2
  rw [h, ramp]
  ring

/-- The sign of the function that runs with the level. -/
theorem level_mul_pos {t : ℝ} (ht : t ≠ 1 / 2) :
    0 < (1 - 2 * t) * (1 - 2 * smoothTransition (3 * t - 1)) := by
  rcases lt_or_gt_of_ne ht with h | h
  · have := smoothTransition_lt_half (x := 3 * t - 1) (by linarith)
    exact mul_pos (by linarith) (by linarith)
  · have := half_lt_smoothTransition (x := 3 * t - 1) (by linarith)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem saddleSq_div_re_pos (ha : a ^ 2 = 1) (hp : p ∈ saddle a) (h0 : p.1 ≠ 0) :
    0 < (saddleSq a p / p.1 ^ 2).re := by
  have hz : p.1 ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have hu := re_sq_eq hp
  have hβ := smoothTransition.nonneg (1 - 2 * ‖p.1‖ ^ 2)
  have e : (saddleSq a p).re * (p.1 ^ 2).re = (1 - 2 * p.2) *
      (1 - 2 * smoothTransition (3 * p.2 - 1)) * smoothTransition (1 - 2 * ‖p.1‖ ^ 2) := by
    rw [hu]
    show a * _ * _ = _
    linear_combination (1 - 2 * p.2) * (1 - 2 * smoothTransition (3 * p.2 - 1)) *
      smoothTransition (1 - 2 * ‖p.1‖ ^ 2) * ha
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ (Complex.normSq_pos.2 hz)
  show 0 < _ + (p.1 ^ 2).im * (p.1 ^ 2).im
  rw [e]
  by_cases ht : p.2 = 1 / 2
  · have h1 : (p.1 ^ 2).re = 0 := by
      rw [hu, ht]
      norm_num [smoothTransition_half]
    have h2 : (p.1 ^ 2).im ≠ 0 := fun h => hz (Complex.ext h1 h)
    rw [ht]
    norm_num
    exact h2
  · by_cases hv : (p.1 ^ 2).im = 0
    · have h1 : (p.1 ^ 2).re ≠ 0 := fun h => hz (Complex.ext h hv)
      have h2 : smoothTransition (1 - 2 * ‖p.1‖ ^ 2) ≠ 0 := fun h => h1 (by rw [hu, h, mul_zero])
      rw [hv, mul_zero, add_zero]
      exact mul_pos (level_mul_pos ht) (lt_of_le_of_ne hβ h2.symm)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (level_mul_pos ht).le hβ) (mul_self_pos.2 hv)

/-- The points of the saddle in one fibre have the same square. -/
theorem sq_eq_of_saddleSq_eq (ha : a ^ 2 = 1) (hp : p ∈ saddle a) (hq : q ∈ saddle a)
    (h : saddleSq a p = saddleSq a q) : p.2 = q.2 ∧ p.1 ^ 2 = q.1 ^ 2 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  have ht : p.2 = q.2 := by
    have := mul_left_cancel₀ ha0 (congrArg Complex.re h)
    linarith
  have hv : (p.1 ^ 2).im = (q.1 ^ 2).im :=
    (congrArg Complex.im h : (saddleSq a p).im = (saddleSq a q).im)
  have hn : ∀ z : ℂ, (‖z‖ ^ 2) ^ 2 = (z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 := fun z => by
    rw [← norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have key : ∀ {p q : ℂ × ℝ}, p ∈ saddle a → q ∈ saddle a → p.2 = q.2 →
      (p.1 ^ 2).im = (q.1 ^ 2).im → smoothTransition (1 - 2 * ‖p.1‖ ^ 2) ≤
        smoothTransition (1 - 2 * ‖q.1‖ ^ 2) := by
    intro p q hp hq ht hv
    by_contra! h1
    have h2 : ‖p.1‖ ^ 2 < ‖q.1‖ ^ 2 := by
      by_contra! h3
      exact h1.not_ge (smoothTransition.monotone (by linarith))
    have h4 : (q.1 ^ 2).re ^ 2 ≤ (p.1 ^ 2).re ^ 2 := by
      rw [re_sq_eq hp, re_sq_eq hq, ht, mul_pow, mul_pow _ (smoothTransition _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (smoothTransition.nonneg _) h1.le 2)
        (sq_nonneg _)
    have h5 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
    rw [hn, hn, hv] at h5
    linarith
  refine ⟨ht, Complex.ext ?_ hv⟩
  rw [re_sq_eq hp, re_sq_eq hq, ht, (key hp hq ht hv).antisymm (key hq hp ht.symm hv.symm)]

/-- A homeomorphism of the plane that carries a square to the disc and stretches radii. -/
theorem exists_square_to_disc : ∃ G : ℂ ≃ₜ ℂ, G '' (Icc (-1) 1 ×ℂ Icc (-1) 1) = closedBall 0 1 ∧
    G '' (Ioo (-1) 1 ×ℂ Ioo (-1) 1) = ball 0 1 ∧ ∀ w, ∃ c : ℝ, 0 < c ∧ G w = c * w := by
  set s : Set ℂ := Icc (-1) 1 ×ℂ Icc (-1) 1
  have hs : Convex ℝ s := ((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.imLm)
  have hs0 : s ∈ 𝓝 (0 : ℂ) := by
    rw [← mem_interior_iff_mem_nhds, Complex.interior_reProdIm, interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  have hsc : IsCompact s := isCompact_Icc.reProdIm isCompact_Icc
  have hsb := NormedSpace.isVonNBounded_of_isBounded ℝ hsc.isBounded
  have ht0 : closedBall (0 : ℂ) 1 ∈ 𝓝 0 := closedBall_mem_nhds 0 one_pos
  have htb := NormedSpace.isVonNBounded_of_isBounded ℝ
    (isBounded_closedBall (x := (0 : ℂ)) (r := 1))
  refine ⟨gaugeRescaleHomeomorph s _ hs hs0 hsb (convex_closedBall 0 1) ht0 htb, ?_, ?_,
    fun w => ?_⟩
  · have := image_gaugeRescaleHomeomorph_closure hs hs0 hsb (convex_closedBall 0 1) ht0 htb
    rwa [hsc.isClosed.closure_eq, isClosed_closedBall.closure_eq] at this
  · have := image_gaugeRescaleHomeomorph_interior hs hs0 hsb (convex_closedBall 0 1) ht0 htb
    rwa [Complex.interior_reProdIm, interior_Icc, interior_closedBall _ one_ne_zero] at this
  · rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨1, one_pos, (gaugeRescale_zero _ _).trans (mul_zero _).symm⟩
    exact ⟨_, div_pos ((gauge_pos (absorbent_nhds_zero hs0) hsb).2 hw)
      ((gauge_pos (absorbent_nhds_zero ht0) htb).2 hw), Complex.real_smul⟩

theorem saddleSq_eq_zero_iff (ha : a ^ 2 = 1) (hp : p ∈ saddle a) :
    saddleSq a p = 0 ↔ p.1 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h0
    have := saddleSq_div_re_pos ha hp h0
    rw [h, zero_div] at this
    exact this.ne rfl
  · have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha
    have h1 := re_sq_eq hp
    rw [h] at h1
    norm_num [ha0] at h1
    have h2 : smoothTransition (3 * p.2 - 1) = 1 / 2 := by linarith
    rw [smoothTransition_eq_half_iff] at h2
    refine Complex.ext ?_ ?_
    · show a * _ = 0
      rw [show p.2 = 1 / 2 by linarith]
      norm_num
    · show (p.1 ^ 2).im = 0
      rw [h]
      norm_num

theorem isCompact_saddle (a : ℝ) : IsCompact (saddle a) := by
  refine ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right ?_
  exact isClosed_eq (contDiff_crossingFun.continuous.comp (((contDiff_ramp a (-a)).continuous.comp
    continuous_snd).prodMk continuous_fst)) continuous_const

/-- The saddle covers a square. -/
theorem image_saddleSq (ha : a ^ 2 = 1) : saddleSq a '' saddle a = Icc (-1) 1 ×ℂ Icc (-1) 1 := by
  have ha' : |a| = 1 := by rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs, ha, one_pow]
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, hp, rfl⟩
    have h1 := mem_closedBall_zero_iff.1 hp.1.1
    have h2 : |(p.1 ^ 2).im| ≤ 1 := (Complex.abs_im_le_norm _).trans
      ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) h1))
    have h3 : |a * (1 - 2 * p.2)| ≤ 1 := by
      rw [abs_mul, ha', one_mul, abs_le]
      exact ⟨by linarith [hp.1.2.2], by linarith [hp.1.2.1]⟩
    exact ⟨abs_le.1 h3, abs_le.1 h2⟩
  · have h1 : |a * x.re| ≤ 1 := by
      rw [abs_mul, ha', one_mul]
      exact abs_le.2 hx.1
    rw [abs_le] at h1
    set t := (1 - a * x.re) / 2 with ht
    set m := a * (1 - 2 * smoothTransition (3 * t - 1)) with hm
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Icc (0 : ℝ) 1,
        y - smoothTransition (1 - 2 * ‖(⟨m * y, x.im⟩ : ℂ)‖) = 0 := by
      have hc : Continuous fun y : ℝ => (⟨m * y, x.im⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_const.mul continuous_id).prodMk continuous_const)
      refine intermediate_value_Icc zero_le_one (continuous_id.sub
        (smoothTransition.continuous.comp (continuous_const.sub
          (continuous_const.mul hc.norm)))).continuousOn ⟨?_, ?_⟩
      · exact sub_nonpos.2 (smoothTransition.nonneg _)
      · exact sub_nonneg.2 (smoothTransition.le_one _)
    set z : ℂ := (⟨m * y, x.im⟩ : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹)
    have hz : z ^ 2 = ⟨m * y, x.im⟩ := Complex.cpow_nat_inv_pow _ two_ne_zero
    rw [← hz, norm_pow, sub_eq_zero] at hy'
    refine ⟨(z, t), ⟨⟨mem_closedBall_zero_iff.2 ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · show ‖z‖ ≤ 1
      by_contra! h
      have h2 : 1 < ‖z‖ ^ 2 := one_lt_pow₀ h two_ne_zero
      rw [smoothTransition.zero_of_nonpos (by linarith)] at hy'
      rw [← norm_pow, hz, hy', mul_zero] at h2
      have h3 : ‖(⟨0, x.im⟩ : ℂ)‖ ≤ 1 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simpa using abs_le.2 hx.2
      exact h2.not_ge h3
    · show 0 ≤ t
      linarith
    · show t ≤ 1
      linarith
    · show (z ^ 2).re - ramp a (-a) t * smoothTransition (1 - 2 * ‖z‖ ^ 2) = 0
      rw [← hy', hz, ramp]
      show m * y - _ = 0
      rw [hm]
      ring
    · refine Complex.ext ?_ (show (z ^ 2).im = x.im by rw [hz])
      show a * (1 - 2 * t) = x.re
      rw [ht]
      linear_combination x.re * ha

/-- The boundary of the saddle covers the boundary of the square. -/
theorem saddleSq_notMem_iff (ha : a ^ 2 = 1) (hp : p ∈ saddle a) :
    saddleSq a p ∉ Ioo (-1) 1 ×ℂ Ioo (-1) 1 ↔ ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  have ha' : |a| = 1 := by rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs, ha, one_pow]
  have h0 := hp.1.2.1
  have h1 := hp.1.2.2
  have hz := mem_closedBall_zero_iff.1 hp.1.1
  have h2 : a * (1 - 2 * p.2) ∈ Ioo (-1) 1 ↔ ¬(p.2 = 0 ∨ p.2 = 1) := by
    rw [mem_Ioo, ← abs_lt, abs_mul, ha', one_mul, abs_lt, not_or]
    exact ⟨fun h => ⟨fun h' => by linarith, fun h' => by linarith⟩, fun h =>
      ⟨by linarith [lt_of_le_of_ne h1 h.2], by linarith [lt_of_le_of_ne h0 (Ne.symm h.1)]⟩⟩
  have h3 : (p.1 ^ 2).im ∈ Ioo (-1) 1 ↔ ¬‖p.1‖ = 1 := by
    rw [mem_Ioo, ← abs_lt]
    refine ⟨fun h h' => ?_, fun h => (Complex.abs_im_le_norm _).trans_lt ?_⟩
    · have h4 : (p.1 ^ 2).re = 0 := by
        rw [re_sq_eq hp, h', smoothTransition.zero_of_nonpos (x := 1 - 2 * 1 ^ 2) (by norm_num),
          mul_zero]
      have h5 : ‖p.1 ^ 2‖ = 1 := by rw [norm_pow, h', one_pow]
      rw [Complex.abs_im_eq_norm.2 h4, h5] at h
      exact h.false
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (lt_of_le_of_ne hz h) two_ne_zero
  show ¬(a * (1 - 2 * p.2) ∈ Ioo (-1) 1 ∧ (p.1 ^ 2).im ∈ Ioo (-1) 1) ↔ _
  rw [h2, h3]
  tauto

/-- **The saddle between the two smoothings of a crossing is a disc.** -/
theorem isBallPair_saddle (ha : a ^ 2 = 1) :
    BallCut.IsBallPair ℂ (saddle a) {p | ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by
  obtain ⟨G, hG, hG', hc⟩ := exists_square_to_disc
  have hG0 : G 0 = 0 := by
    obtain ⟨c, -, h⟩ := hc 0
    rw [h, mul_zero]
  let f : ℂ × ℝ → ℂ := fun p => p.1 * (G (saddleSq a p) / p.1 ^ 2) ^ (((2 : ℕ) : ℂ)⁻¹)
  have hf2 : ∀ p ∈ saddle a, f p ^ 2 = G (saddleSq a p) := by
    intro p hp
    by_cases h0 : p.1 = 0
    · simp [f, h0, (saddleSq_eq_zero_iff ha hp).2 h0, hG0]
    · rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero, mul_div_cancel₀ _ (pow_ne_zero 2 h0)]
  have hsq : Continuous (saddleSq a) := Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun p : ℂ × ℝ => (a * (1 - 2 * p.2), (p.1 ^ 2).im))
  have hcont : ContinuousOn f (saddle a) := by
    intro p hp
    by_cases h0 : p.1 = 0
    · have h1 : f p = 0 := by simp [f, h0]
      have h2 : Filter.Tendsto (fun q => √‖G (saddleSq a q)‖) (𝓝[saddle a] p) (𝓝 0) := by
        have : Continuous fun q => √‖G (saddleSq a q)‖ := by fun_prop
        simpa [(saddleSq_eq_zero_iff ha hp).2 h0, hG0] using
          this.continuousWithinAt.tendsto (x := p)
      rw [ContinuousWithinAt, h1, tendsto_zero_iff_norm_tendsto_zero]
      refine h2.congr' (eventually_nhdsWithin_of_forall fun q hq => ?_)
      rw [← hf2 q hq, norm_pow, sqrt_sq (norm_nonneg _)]
    · obtain ⟨c, hc0, hc'⟩ := hc (saddleSq a p)
      have h1 : G (saddleSq a p) / p.1 ^ 2 ∈ Complex.slitPlane := by
        refine Or.inl ?_
        rw [hc', mul_div_assoc, Complex.re_ofReal_mul]
        exact mul_pos hc0 (saddleSq_div_re_pos ha hp h0)
      refine (continuousAt_fst.mul (ContinuousAt.cpow ?_ continuousAt_const h1)).continuousWithinAt
      exact (G.continuous.comp hsq).continuousAt.div (continuousAt_fst.pow 2) (pow_ne_zero 2 h0)
  have hinj : InjOn f (saddle a) := by
    intro p hp q hq h
    have h1 : saddleSq a p = saddleSq a q := G.injective (by rw [← hf2 p hp, ← hf2 q hq, h])
    obtain ⟨ht, hz⟩ := sq_eq_of_saddleSq_eq ha hp hq h1
    refine Prod.ext ?_ ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz with h2 | h2
    · exact h2
    have h3 : f p = -f q := by simp only [f, h1, h2, neg_mul, neg_sq]
    have h4 : f q = 0 := self_eq_neg.1 (h.symm.trans h3)
    have h5 := hf2 q hq
    rw [h4, zero_pow two_ne_zero, ← hG0] at h5
    rw [h2, (saddleSq_eq_zero_iff ha hq).1 (G.injective h5).symm, neg_zero]
  have himg : f '' saddle a = closedBall 0 1 := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨p, hp, rfl⟩
      have h1 : G (saddleSq a p) ∈ closedBall (0 : ℂ) 1 := by
        rw [← hG, ← image_saddleSq ha]
        exact mem_image_of_mem _ (mem_image_of_mem _ hp)
      rw [← hf2 p hp, mem_closedBall_zero_iff, norm_pow] at h1
      exact mem_closedBall_zero_iff.2 ((pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1)
    · have h1 : w ^ 2 ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw)
      rw [← hG, ← image_saddleSq ha] at h1
      obtain ⟨_, ⟨p, hp, rfl⟩, hxw⟩ := h1
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hf2 p hp).trans hxw) with h | h
      · exact ⟨p, hp, h⟩
      · refine ⟨(-p.1, p.2), ?_, ?_⟩
        · refine ⟨⟨?_, hp.1.2⟩, ?_⟩
          · simpa using hp.1.1
          · simpa [crossingFun] using hp.2
        · rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero] at h
          simp only [f, saddleSq, neg_sq, neg_mul]
          exact h.symm
  have := isCompact_iff_compactSpace.1 (isCompact_saddle a)
  have hc' : Continuous (Equiv.Set.imageOfInjOn f _ hinj) := hcont.domRestrict.subtype_mk _
  refine ⟨hc'.homeoOfEquivCompactToT2.trans (Homeomorph.setCongr himg), fun ⟨p, hp⟩ => ?_⟩
  have h1 : ‖f p‖ ≤ 1 := mem_closedBall_zero_iff.1 (himg ▸ mem_image_of_mem f hp)
  have h2 : saddleSq a p ∈ Ioo (-1) 1 ×ℂ Ioo (-1) 1 ↔ ‖f p‖ < 1 := by
    rw [← G.injective.mem_set_image, hG', ← hf2 p hp, mem_ball_zero_iff, norm_pow,
      pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  exact (saddleSq_notMem_iff ha hp).symm.trans ((not_congr h2).trans
    (not_lt.trans ⟨fun h => h1.antisymm h, fun h => h.ge⟩))

end BarNatan.DiskCob3
