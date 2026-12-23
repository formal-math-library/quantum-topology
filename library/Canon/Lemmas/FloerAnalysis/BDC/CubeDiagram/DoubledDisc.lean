/-
Discs in the double cover of the plane branched at the origin.
-/
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Two convex sets on the two halves of a double cover

For two bounded convex neighbourhoods of the origin which meet the positive axis in the same
interval, the points whose square lies in one of them, on the upper half plane, or in the other,
on the lower half plane, form a star about the origin.  It is the image of a disc, also when the
square is followed by an embedding of the plane which keeps rays.

## Main definitions

* `FloerAnalysis.BDC.StripModel.doubledGauge`: the square, rescaled to the two gauges.

## Main results

* `FloerAnalysis.BDC.StripModel.exists_rayEmbedding`: the plane as a convex set.
* `FloerAnalysis.BDC.StripModel.exists_doubledDisc`: the disc.
-/

open Set Metric Topology Bornology Filter

noncomputable section

namespace FloerAnalysis.BDC.StripModel

variable {A B K : Set ℂ}

/-- The square of a point, moved along its ray so that its gauge in the set of the half plane of
the point is the square of the norm. -/
def doubledGauge (A B : Set ℂ) (v : ℂ) : ℂ :=
  if 0 ≤ v.im then gaugeRescale (ball 0 1) A (v ^ 2) else gaugeRescale (ball 0 1) B (v ^ 2)

theorem gauge_ball_one (z : ℂ) : gauge (ball (0 : ℂ) 1) z = ‖z‖ := by
  simpa using gauge_ball (r := (1 : ℝ)) zero_le_one z

/-- The plane is carried onto a bounded open convex neighbourhood of the origin along rays. -/
theorem exists_rayEmbedding (hc : Convex ℝ K) (ho : IsOpen K) (h0 : (0 : ℂ) ∈ K)
    (hb : IsBounded K) :
    ∃ k : ℂ → ℂ, IsEmbedding k ∧ range k = K ∧ ∀ u, ∃ a : ℝ, 0 < a ∧ k u = a • u := by
  have hvb := NormedSpace.isVonNBounded_of_isBounded ℝ hb
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  let R := gaugeRescaleHomeomorph (ball (0 : ℂ) 1) K (convex_ball _ _) hball
    (NormedSpace.isVonNBounded_ball _ _ _) hc (ho.mem_nhds h0) hvb
  have hR : R '' ball 0 1 = K := by
    have := image_gaugeRescaleHomeomorph_interior (s := ball (0 : ℂ) 1) (convex_ball _ _) hball
      (NormedSpace.isVonNBounded_ball _ _ _) hc (ho.mem_nhds h0) hvb
    rwa [isOpen_ball.interior_eq, ho.interior_eq] at this
  refine ⟨fun u => R (Homeomorph.unitBall u),
    R.isEmbedding.comp (IsEmbedding.subtypeVal.comp Homeomorph.unitBall.isEmbedding), ?_,
    fun u => ?_⟩
  · rw [← hR]
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact mem_image_of_mem R (Homeomorph.unitBall u).2
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Homeomorph.unitBall.symm ⟨z, hz⟩, by simp⟩
  · rcases eq_or_ne u 0 with rfl | hu
    · exact ⟨1, one_pos, by simp [R, gaugeRescaleHomeomorph, gaugeRescaleEquiv]⟩
    set b := (√(1 + ‖u‖ ^ 2))⁻¹
    have hb0 : 0 < b := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    have hub : (Homeomorph.unitBall u : ℂ) = b • u := rfl
    refine ⟨b * (gauge (ball (0 : ℂ) 1) u / gauge K u), mul_pos hb0 (div_pos ?_ ?_), ?_⟩
    · rw [gauge_ball_one]
      exact norm_pos_iff.2 hu
    · exact (gauge_pos (absorbent_nhds_zero (ho.mem_nhds h0)) hvb).2 hu
    · show gaugeRescale _ K _ = _
      rw [hub, gaugeRescale_smul _ _ hb0.le, gaugeRescale_def, smul_smul]

variable (hA : Convex ℝ A) (hAo : IsOpen A) (hA0 : (0 : ℂ) ∈ A) (hAb : IsBounded A)
  (hB : Convex ℝ B) (hBo : IsOpen B) (hB0 : (0 : ℂ) ∈ B) (hBb : IsBounded B)

include hAo hA0 hAb in
theorem gauge_rescaled (z : ℂ) : gauge A (gaugeRescale (ball 0 1) A z) = ‖z‖ := by
  rw [gauge_gaugeRescale _ (absorbent_nhds_zero (hAo.mem_nhds hA0))
    (NormedSpace.isVonNBounded_of_isBounded ℝ hAb), gauge_ball_one]

include hAo hA0 hAb hBo hB0 hBb in
/-- The gauge of the rescaled square is the square of the norm. -/
theorem gauge_doubledGauge (v : ℂ) :
    gauge (if 0 ≤ v.im then A else B) (doubledGauge A B v) = ‖v‖ ^ 2 := by
  rw [doubledGauge]
  split_ifs
  · rw [gauge_rescaled hAo hA0 hAb, norm_pow]
  · rw [gauge_rescaled hBo hB0 hBb, norm_pow]

include hA hAo hA0 hAb hB hBo hB0 hBb in
theorem doubledGauge_mem {v : ℂ} (hv : ‖v‖ < 1) :
    doubledGauge A B v ∈ if 0 ≤ v.im then A else B := by
  have h := gauge_doubledGauge hAo hA0 hAb hBo hB0 hBb v
  have h1 : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
  rw [← h] at h1
  split_ifs with hi
  · rw [if_pos hi] at h1
    exact interior_subset ((gauge_lt_one_iff_mem_interior hA (hAo.mem_nhds hA0)).1 h1)
  · rw [if_neg hi] at h1
    exact interior_subset ((gauge_lt_one_iff_mem_interior hB (hBo.mem_nhds hB0)).1 h1)

include hA hAo hA0 hAb hB hBo hB0 hBb in
theorem doubledGauge_mem_closure {v : ℂ} (hv : ‖v‖ ≤ 1) :
    doubledGauge A B v ∈ closure (if 0 ≤ v.im then A else B) := by
  have h := gauge_doubledGauge hAo hA0 hAb hBo hB0 hBb v
  have h1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  rw [← h] at h1
  split_ifs with hi
  · rw [if_pos hi] at h1
    exact (gauge_le_one_iff_mem_closure hA (hAo.mem_nhds hA0)).1 h1
  · rw [if_neg hi] at h1
    exact (gauge_le_one_iff_mem_closure hB (hBo.mem_nhds hB0)).1 h1

/-- The square root of `u` on the ray of `v`. -/
def rayRoot (v u : ℂ) : ℂ :=
  (√‖u‖ / ‖v‖) • v

theorem norm_rayRoot_le (v u : ℂ) : ‖rayRoot v u‖ ≤ √‖u‖ := by
  rw [rayRoot, norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

theorem rayRoot_sq {v u : ℂ} {c : ℝ} (hc : 0 ≤ c) (hu : u = c • v ^ 2) :
    rayRoot v u ^ 2 = u := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [rayRoot, hu]
  subst hu
  rw [rayRoot, smul_pow, div_pow, Real.sq_sqrt (norm_nonneg _), norm_smul, norm_pow,
    Real.norm_of_nonneg hc, mul_div_assoc, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hv)),
    mul_one]

theorem im_smul_nonneg_iff {t : ℝ} (ht : 0 < t) (v : ℂ) : 0 ≤ (t • v).im ↔ 0 ≤ v.im := by
  rw [Complex.smul_im, smul_eq_mul, mul_nonneg_iff_of_pos_left ht]

include hA hAo hA0 hAb hB hBo hB0 hBb in
/-- **The doubled disc.** -/
theorem exists_doubledDisc (hAK : closure A ⊆ K) (hBK : closure B ⊆ K)
    (hab : gauge A 1 = gauge B 1) {k : ℂ → ℂ} (hk : IsEmbedding k) (hkr : range k = K)
    (hray : ∀ u, ∃ a : ℝ, 0 < a ∧ k u = a • u) :
    ∃ W : ℂ → ℂ, ContinuousOn W (closedBall 0 1) ∧ InjOn W (closedBall 0 1) ∧
      (∀ v ∈ closedBall (0 : ℂ) 1, k (W v ^ 2) = doubledGauge A B v ∧
        (0 ≤ (W v).im ↔ 0 ≤ v.im)) ∧
      ∀ w : ℂ, k (w ^ 2) ∈ (if 0 ≤ w.im then A else B) → w ∈ W '' ball 0 1 := by
  have hAn := hAo.mem_nhds hA0
  have hBn := hBo.mem_nhds hB0
  have hAv := NormedSpace.isVonNBounded_of_isBounded ℝ hAb
  have hBv := NormedSpace.isVonNBounded_of_isBounded ℝ hBb
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  have hDc : Continuous (doubledGauge A B) := by
    refine Continuous.if_le
      ((continuous_gaugeRescale (convex_ball _ _) hball hA hAn hAv).comp (continuous_pow 2))
      ((continuous_gaugeRescale (convex_ball _ _) hball hB hBn hBv).comp (continuous_pow 2))
      continuous_const Complex.continuous_im fun v hv => ?_
    have hv2 : v ^ 2 = (v.re ^ 2) • (1 : ℂ) :=
      Complex.ext (by simp [pow_two, ← hv]) (by simp [pow_two, ← hv])
    show gaugeRescale _ A (v ^ 2) = gaugeRescale _ B (v ^ 2)
    rw [hv2, gaugeRescale_smul _ _ (sq_nonneg _), gaugeRescale_smul _ _ (sq_nonneg _),
      gaugeRescale_def, gaugeRescale_def, hab]
  let q : ℂ → ℂ := Function.invFun k
  have hkq : ∀ p ∈ K, k (q p) = p := fun p hp => Function.invFun_eq (hkr ▸ hp : p ∈ range k)
  have hqc : ContinuousOn q K := by
    rw [← hkr, continuousOn_iff_continuous_domRestrict]
    refine hk.toHomeomorph.symm.continuous.congr fun p => hk.injective ?_
    rw [Set.domRestrict_apply, hkq _ (hkr ▸ p.2)]
    exact congrArg Subtype.val (hk.toHomeomorph.apply_symm_apply p)
  have hDK : ∀ v ∈ closedBall (0 : ℂ) 1, doubledGauge A B v ∈ K := fun v hv => by
    have h := doubledGauge_mem_closure hA hAo hA0 hAb hB hBo hB0 hBb (mem_closedBall_zero_iff.1 hv)
    split_ifs at h
    exacts [hAK h, hBK h]
  have hDray : ∀ v : ℂ, ∃ c : ℝ, 0 ≤ c ∧ doubledGauge A B v = c • v ^ 2 := fun v => by
    rw [doubledGauge]
    split_ifs <;> exact ⟨_, div_nonneg (gauge_nonneg _) (gauge_nonneg _), gaugeRescale_def _ _ _⟩
  have hu : ∀ v ∈ closedBall (0 : ℂ) 1,
      ∃ c : ℝ, 0 ≤ c ∧ q (doubledGauge A B v) = c • v ^ 2 := fun v hv => by
    obtain ⟨c, hc, e⟩ := hDray v
    obtain ⟨a, ha, e'⟩ := hray (q (doubledGauge A B v))
    rw [hkq _ (hDK v hv)] at e'
    refine ⟨a⁻¹ * c, mul_nonneg (inv_nonneg.2 ha.le) hc, ?_⟩
    rw [mul_smul, ← e]
    conv_rhs => rw [e']
    rw [inv_smul_smul₀ ha.ne']
  let W : ℂ → ℂ := fun v => rayRoot v (q (doubledGauge A B v))
  have hW2 : ∀ v ∈ closedBall (0 : ℂ) 1, k (W v ^ 2) = doubledGauge A B v := fun v hv => by
    obtain ⟨c, hc, e⟩ := hu v hv
    rw [rayRoot_sq hc e, hkq _ (hDK v hv)]
  have hk0 : k 0 = 0 := by
    obtain ⟨a, -, e⟩ := hray 0
    rw [e, smul_zero]
  have hW0 : W 0 = 0 := by simp [W, rayRoot]
  have hpos : ∀ v ∈ closedBall (0 : ℂ) 1, v ≠ 0 → ∃ t : ℝ, 0 < t ∧ W v = t • v := fun v hv hv0 => by
    refine ⟨_, div_pos (Real.sqrt_pos.2 (norm_pos_iff.2 fun h => hv0 ?_)) (norm_pos_iff.2 hv0), rfl⟩
    have h' := hkq _ (hDK v hv)
    rw [h, hk0] at h'
    have hg := gauge_doubledGauge hAo hA0 hAb hBo hB0 hBb v
    rw [← h', gauge_zero] at hg
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hg.symm)
  refine ⟨W, ?_, ?_, fun v hv => ⟨hW2 v hv, ?_⟩, fun w hw => ?_⟩
  · have hWn : ContinuousOn (fun v => √‖q (doubledGauge A B v)‖) (closedBall 0 1) :=
      ((hqc.comp hDc.continuousOn hDK).norm).sqrt
    intro v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · show Tendsto W _ _
      rw [hW0]
      refine squeeze_zero_norm (fun v => norm_rayRoot_le v _) ?_
      have h := hWn 0 hv
      have h00 : doubledGauge A B 0 = 0 := by simp [doubledGauge]
      have hq0 : q 0 = 0 := hk.injective (by
        rw [hkq 0 (h00 ▸ hDK 0 hv), hk0])
      simpa [ContinuousWithinAt, h00, hq0] using h
    · exact ((hWn v hv).div continuous_norm.continuousWithinAt
        (norm_ne_zero_iff.2 hv0)).smul continuousWithinAt_id
  · intro v hv v' hv' e
    rcases eq_or_ne v 0 with rfl | hv0
    · by_contra hne
      obtain ⟨t, ht, e'⟩ := hpos v' hv' (Ne.symm hne)
      rw [hW0, e'] at e
      exact hne ((smul_eq_zero.1 e.symm).resolve_left ht.ne').symm
    have hv0' : v' ≠ 0 := fun h => by
      obtain ⟨t, ht, e'⟩ := hpos v hv hv0
      rw [h, hW0, e'] at e
      exact hv0 ((smul_eq_zero.1 e).resolve_left ht.ne')
    obtain ⟨t, ht, et⟩ := hpos v hv hv0
    obtain ⟨t', ht', et'⟩ := hpos v' hv' hv0'
    have hsign : (0 ≤ v.im) = (0 ≤ v'.im) :=
      propext (by rw [← im_smul_nonneg_iff ht v, ← et, e, et', im_smul_nonneg_iff ht'])
    have hn : ‖v‖ ^ 2 = ‖v'‖ ^ 2 := by
      rw [← gauge_doubledGauge hAo hA0 hAb hBo hB0 hBb v,
        ← gauge_doubledGauge hAo hA0 hAb hBo hB0 hBb v', ← hW2 v hv, ← hW2 v' hv', e]
      simp only [hsign]
    have hn' : ‖v‖ = ‖v'‖ := by nlinarith [norm_nonneg v, norm_nonneg v', norm_pos_iff.2 hv0]
    rw [et, et'] at e
    have htt : t = t' := by
      have h := congrArg norm e
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg ht'.le, ← hn'] at h
      exact mul_right_cancel₀ (norm_ne_zero_iff.2 hv0) h
    exact smul_right_injective ℂ ht.ne' (htt ▸ e)
  · rcases eq_or_ne v 0 with rfl | hv0
    · rw [hW0]
    · obtain ⟨t, ht, e⟩ := hpos v hv hv0
      rw [e, im_smul_nonneg_iff ht]
  · rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, mem_ball_self one_pos, hW0⟩
    set S := if 0 ≤ w.im then A else B with hS
    have hSo : IsOpen S ∧ S ∈ 𝓝 (0 : ℂ) ∧ IsVonNBounded ℝ S := by
      rw [hS]; split_ifs
      exacts [⟨hAo, hAn, hAv⟩, ⟨hBo, hBn, hBv⟩]
    set p := k (w ^ 2)
    obtain ⟨a, ha, hp⟩ := hray (w ^ 2)
    have hp0 : p ≠ 0 := fun h => pow_ne_zero 2 hw0 (hk.injective (h.trans hk0.symm))
    let c : ℝ := gauge S p / gauge (ball (0 : ℂ) 1) p * a
    have hc : 0 < c := mul_pos (div_pos
      ((gauge_pos (absorbent_nhds_zero hSo.2.1) hSo.2.2).2 hp0)
      (by rw [gauge_ball_one]; exact norm_pos_iff.2 hp0)) ha
    have hg : gaugeRescale S (ball 0 1) p = c • w ^ 2 := by
      rw [gaugeRescale_def, mul_smul, ← hp]
    set v := rayRoot w (gaugeRescale S (ball 0 1) p)
    have hv2 : v ^ 2 = gaugeRescale S (ball 0 1) p := rayRoot_sq hc.le hg
    obtain ⟨t, ht, hvt⟩ : ∃ t : ℝ, 0 < t ∧ v = t • w :=
      ⟨_, div_pos (Real.sqrt_pos.2 (norm_pos_iff.2 (by
        rw [hg]; exact smul_ne_zero hc.ne' (pow_ne_zero 2 hw0)))) (norm_pos_iff.2 hw0), rfl⟩
    have hvball : v ∈ ball (0 : ℂ) 1 := by
      have h : ‖v‖ ^ 2 = gauge S p := by
        rw [← norm_pow, hv2, ← gauge_ball_one, gauge_gaugeRescale _
          (absorbent_nhds_zero hball) (NormedSpace.isVonNBounded_ball _ _ _)]
      have := gauge_lt_one_of_mem_of_isOpen hSo.1 hw
      rw [mem_ball_zero_iff]
      nlinarith [norm_nonneg v]
    have hD : doubledGauge A B v = p := by
      have : gaugeRescale (ball 0 1) S (v ^ 2) = p := by
        rw [hv2, gaugeRescale_gaugeRescale (absorbent_nhds_zero hball)
          (NormedSpace.isVonNBounded_ball _ _ _),
          gaugeRescale_self_apply (absorbent_nhds_zero hSo.2.1) hSo.2.2]
      have hsign : 0 ≤ v.im ↔ 0 ≤ w.im := by rw [hvt, im_smul_nonneg_iff ht]
      rw [hS] at this
      simp only [doubledGauge, hsign]
      split_ifs with hi <;> simpa only [hi, if_true, if_false] using this
    have hv0 : v ≠ 0 := hvt ▸ smul_ne_zero ht.ne' hw0
    obtain ⟨t', ht', hWv⟩ := hpos v (ball_subset_closedBall hvball) hv0
    have he := hk.injective ((hW2 v (ball_subset_closedBall hvball)).trans hD)
    rw [hWv, hvt, smul_smul, smul_pow] at he
    have htt : (t' * t) ^ 2 = 1 :=
      smul_left_injective ℝ (pow_ne_zero 2 hw0) (he.trans (one_smul ℝ _).symm)
    refine ⟨v, hvball, ?_⟩
    rw [hWv, hvt, smul_smul, show t' * t = 1 by nlinarith [mul_pos ht' ht], one_smul]

end FloerAnalysis.BDC.StripModel

end
