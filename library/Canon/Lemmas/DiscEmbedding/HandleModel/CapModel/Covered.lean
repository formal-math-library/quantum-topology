/-
The sweep and the kinky handle cover the places behind the front of the corner.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.BodyOnto
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Cover
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Fronts

/-!
# What is covered behind the front

A real place of the chart behind the front of the corner and in the quadrant is on a front of the
sweep, or behind the front of the face that is not pushed.  In the latter case it is a place of
the kinky handle: near the double point a place of its box, elsewhere of its band.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_covered`: every such place is covered.
-/

open Set Metric Complex
open scoped Manifold

noncomputable section

namespace DiscEmbedding

open StageHandle CapModel

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {e R p q : ℝ}

/-- A real fibre in the chart is that of a place over any point of the row. -/
theorem exists_rowFibre_eq (he : 0 < e) (r : Bool) (x : ℂ) (c : ℝ) :
    ∃ v : ℂ, e * ‖v‖ = |c| ∧ P.rowFibre e r (x, v) = c := by
  set τ := rowCoord P.scale P.len e x.re / P.scale
  refine ⟨sheetFlip r ((rowTwist r τ)⁻¹ * (turnPhase τ * ((c / e : ℝ) : ℂ))), ?_, ?_⟩
  · rw [norm_sheetFlip, norm_mul, norm_mul, norm_inv, norm_rowTwist, norm_turnPhase, inv_one,
      one_mul, one_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos he]
    field_simp
  · rw [rowFibre, sheetFlip_sheetFlip, ← mul_assoc (rowTwist r _),
      mul_inv_cancel₀ (rowTwist_ne_zero r _), one_mul, real_smul]
    have h := turnPhase_ne_zero τ
    simp only [τ] at h ⊢
    push_cast
    field_simp [ofReal_ne_zero.2 he.ne']

/-- **Near the double point** a real place of the chart is one of the box. -/
theorem exists_covered_box (he : 0 < e) (h6 : 6 * e ≤ P.scale) (h : pq ∈ C.pairs) (r : Bool)
    (hp : p ∈ Icc 0 e) (hq : q ∈ Icc 0 e) (hpq : p * q ≤ boxWidth * e ^ 2) :
    ∃ w ∈ kinkBody (rowSense (C.sign pq) r),
      P.rowPlumbing pq e r (kinkPlace (rowSense (C.sign pq) r) w) =
        P.quadrant pq ((p, q), 0) := by
  have hu : p / e ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hp.1 he.le, (div_le_one he).2 hp.2⟩
  have hv : q / e ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hq.1 he.le, (div_le_one he).2 hq.2⟩
  set a : ℂ × ℂ := (((p / e : ℝ) : ℂ), ((-(q / e) : ℝ) : ℂ)) with ha
  have n1 : ‖a.1‖ = p / e := by simp [ha, abs_of_nonneg hp.1, abs_of_pos he]
  have n2 : ‖a.2‖ = q / e := by simp [ha, abs_of_nonneg hq.1, abs_of_pos he]
  obtain ⟨w, hw, hwe⟩ := exists_kinkPlace_eq_boxPlace (rowSense_eq (C.sign pq) r) (a := a)
    (n1 ▸ hu.2) (n2 ▸ hv.2)
    (by rw [n1, n2, div_mul_div_comm, div_le_iff₀ (mul_pos he he)]; linarith)
  have hd : boxPlace a ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 := by
    refine ⟨mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_),
      mem_closedBall_zero_iff.2 (n2 ▸ hv.2)⟩
    rw [norm_neg, n1]
    norm_num
    linarith [hu.2]
  refine ⟨w, hw, ?_⟩
  rw [hwe, ← P.quadrant_rowChart he h6 r h hd]
  have hl : (boxPlace a).1.re ≤ -3 := by simp [boxPlace, ha]; linarith [hu.2]
  congr 1
  rw [rowChart, if_pos (by linarith), P.rowFibre_left he r h6 hl, rowCoord_of_le (by linarith)]
  refine Prod.ext (Prod.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    cases r <;> simp [boxPlace, ha, sheetFlip] <;> field_simp

/-- **On the band**, a place over the middle of a fibre. -/
theorem exists_covered_band (he : 0 < e) (h6 : 6 * e ≤ R) (hR : R ≤ P.scale) (hrow : P.RowsIn R)
    (h : pq ∈ C.pairs) (r : Bool) {l : ℝ} (hl : l ∈ Icc (-3 : ℝ) 3) {c : ℝ}
    (hc : |c| ≤ e * bandScale l) :
    ∃ w ∈ kinkBody (rowSense (C.sign pq) r), ∃ z : ℂ × ℂ, z.1 = bandPoint l 0 ∧
      P.rowFibre e r z = c ∧ z ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 ∧
      P.rowPlumbing pq e r (kinkPlace (rowSense (C.sign pq) r) w) = P.rowPlumbing pq e r z := by
  obtain ⟨v, hv, hvc⟩ := P.exists_rowFibre_eq he r (bandPoint l 0) c
  have hb : ‖v‖ ≤ bandScale l := le_of_mul_le_mul_left (hv.trans_le hc) he
  have hs := bandScale_pos hl
  set n := rowSense (C.sign pq) r
  have ht : bandTurn n l 0 ≠ 0 := exp_ne_zero _
  obtain ⟨w, hw, hwe⟩ := exists_kinkPlace_eq_bandMap (rowSense_eq _ _)
    (P.isPlumbed_rowPlumbing he h6 hR hrow h r) hl (φ := 0)
    (by rw [abs_zero]; exact arctan_four_pos.le)
    (e := (bandTurn n l 0)⁻¹ * (bandScale l)⁻¹ • v) (by
      rw [norm_mul, norm_inv, bandTurn, norm_exp_ofReal_mul_I, inv_one, one_mul, norm_smul,
        norm_inv, Real.norm_of_nonneg hs.le, ← div_eq_inv_mul]
      exact (div_le_one hs).2 hb)
  have e2 : bandMap n ((l, 0), (bandTurn n l 0)⁻¹ * (bandScale l)⁻¹ • v) = (bandPoint l 0, v) := by
    simp only [bandMap]
    rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul, smul_inv_smul₀ hs.ne']
  refine ⟨w, hw, (bandPoint l 0, v), rfl, hvc, ⟨?_, ?_⟩, by rw [hwe, e2]⟩
  · exact mem_closedBall_zero_iff.2 (norm_bandPoint_le hl (by simp))
  · exact mem_closedBall_zero_iff.2 (hb.trans ((bandScale_le (abs_le.2 hl))))

/-- **Behind the face that is not pushed** the kinky handle covers. -/
theorem exists_covered_face (he : 0 < e) (h6 : 6 * e ≤ R) (hR : R ≤ P.scale) (hrow : P.RowsIn R)
    (h : pq ∈ C.pairs) (r : Bool) (hp : 0 ≤ p) (hq : 0 ≤ q) {a : ℝ}
    (ha : a ∈ Icc (-Real.pi) Real.pi) (hpa : p ≤ (loopFront P.scale P.len e 0 a (0, 0)).1)
    (hqa : q ≤ (loopFront P.scale P.len e 0 a (0, 0)).2) :
    ∃ w ∈ kinkBody (rowSense (C.sign pq) r),
      P.rowPlumbing pq e r (kinkPlace (rowSense (C.sign pq) r) w) =
        P.quadrant pq ((p, q), 0) := by
  obtain ⟨ht, -, hL⟩ := P.scale_pos
  have h6' : 6 * e ≤ P.scale := h6.trans hR
  obtain ⟨hρ, hρ'⟩ := rowCoord_ends (t := P.scale) (L := P.len) (e := e)
  have h4 := arctan_four_pos
  have hπ := pi_sub_arctan_four_pos
  have hpush : ∀ x, pushRadius 0 x = x := fun x => by simp [pushRadius]
  have hw := boxWidth_pos
  have hw1 : boxWidth ≤ 1 := by norm_num [boxWidth]
  rw [loopFront_eq] at hpa hqa
  dsimp only at hpa hqa
  -- along a half of the band, the place along the row between the double point and the face
  have key : ∀ ρ : ℝ → ℝ, (∀ y ≤ -(5 / 2 : ℝ), ρ y = e * (y + 4)) → Continuous ρ →
      ∀ b ∈ Icc (Real.arctan 4) Real.pi, ∀ x, e < x → x ≤ sideFront ρ e 0 b 0 →
        ∃ l ∈ Icc (-3 : ℝ) 0, ρ (bandPlace l 0) = x ∧
          bandScale (rightLevel b) ≤ bandScale l := by
    intro ρ hρ0 hρc b hb x hx1 hx2
    obtain ⟨l1, l2⟩ := rightLevel_mem hb
    have hg : 0 ≤ bandGrowth (rightLevel b) := by
      linarith [one_le_bandRadius l1, (bandGrowth_mem l1 l2).1]
    have hend : ρ (bandPlace (-3) 0) = e := by
      rw [show bandPlace (-3) 0 = -3 by
        rw [bandPlace, bandShift_neg_three, bandGrowth_neg_three, Real.cos_zero]; norm_num,
        hρ0 _ (by norm_num)]
      ring
    have htop : sideFront ρ e 0 b 0 = ρ (bandPlace (rightLevel b) 0) := by
      rw [sideFront_near hρ0 hb, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hg, bandPlace,
        Real.cos_zero, mul_one]
      rfl
    have hbc : Continuous fun l => ρ (bandPlace l 0) := by
      have h1 := continuous_bandGrowth
      have h2 : Continuous bandShift := Real.smoothTransition.continuous.comp (by fun_prop)
      unfold bandPlace
      fun_prop
    obtain ⟨l, hl, hle⟩ := intermediate_value_Icc l1 hbc.continuousOn
      (show x ∈ Icc (ρ (bandPlace (-3) 0)) (ρ (bandPlace (rightLevel b) 0)) from
        ⟨hend.trans_le hx1.le, htop ▸ hx2⟩)
    refine ⟨l, ⟨hl.1, hl.2.trans l2⟩, hle, ?_⟩
    have := bandScale_mono (show 0 ≤ -rightLevel b by linarith) (neg_le_neg hl.2)
      (show -l ≤ 3 by linarith [hl.1])
    simpa [bandScale] using this
  rcases circle_cases ha with hb | hb | hb
  · -- over the box
    obtain ⟨a1, a2⟩ := abs_le.1 hb
    have hY : |a / Real.arctan 4| ≤ 1 := by
      rw [abs_div, abs_of_pos h4, div_le_one h4]; exact hb
    have hR1 := boxRadius_pos (a / Real.arctan 4)
    have hR2 := boxRadius_pos (-(a / Real.arctan 4))
    rw [sideFront_box ⟨a1, a2⟩, hpush, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_sq hR1.le] at hpa
    rw [sideFront_box ⟨by linarith, by linarith⟩, neg_div, hpush, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_sq hR2.le] at hqa
    refine P.exists_covered_box he h6' h r
      ⟨hp, hpa.trans (mul_le_of_le_one_right he.le (boxRadius_mem hY).2)⟩
      ⟨hq, hqa.trans (mul_le_of_le_one_right he.le (boxRadius_mem (by rwa [abs_neg])).2)⟩ ?_
    calc p * q ≤ e * boxRadius (a / Real.arctan 4) * (e * boxRadius (-(a / Real.arctan 4))) :=
          mul_le_mul hpa hqa hq (by positivity)
      _ = boxWidth * e ^ 2 := by
          linear_combination e ^ 2 * boxRadius_mul_neg (a / Real.arctan 4)
  · -- along the near half
    obtain ⟨l1, l2⟩ := rightLevel_mem hb
    have hll : leftLevel (-a) = -rightLevel a := by
      rw [leftLevel, rightLevel, ← sub_eq_add_neg, neg_div, neg_neg]
    have hs : 0 < bandScale (rightLevel a) := bandScale_pos ⟨l1, by linarith⟩
    have hq' : q ≤ e * bandScale (rightLevel a) := by
      rw [sideFront_far ⟨by linarith [hb.2], by linarith [hb.1]⟩, hpush, zero_pow two_ne_zero,
        sub_zero, hll,
        show bandScale (-rightLevel a) = bandScale (rightLevel a) by simp [bandScale],
        Real.sqrt_sq hs.le] at hqa
      exact hqa
    have hsw : bandScale (rightLevel a) ≤ boxWidth := by
      have := bandScale_mono (show 0 ≤ -rightLevel a by linarith)
        (show -rightLevel a ≤ 3 by linarith)
        le_rfl
      rw [bandScale_three.1] at this
      simpa [bandScale] using this
    rcases le_or_gt p e with hpe | hpe
    · exact P.exists_covered_box he h6' h r ⟨hp, hpe⟩
        ⟨hq, hq'.trans (mul_le_of_le_one_right he.le (hsw.trans hw1))⟩
        (by nlinarith [mul_le_mul hpe hq' hq he.le, mul_le_mul_of_nonneg_left hsw (sq_nonneg e)])
    obtain ⟨l, ⟨m1, m2⟩, hlp, hls⟩ := key _ hρ continuous_rowCoord a hb p hpe hpa
    obtain ⟨w, hw', z, hz1, hzf, hzd, hwz⟩ := P.exists_covered_band he h6 hR hrow h r
      (l := l) ⟨m1, by linarith⟩ (c := -q) (by
        rw [abs_neg, abs_of_nonneg hq]
        exact hq'.trans (mul_le_mul_of_nonneg_left hls he.le))
    refine ⟨w, hw', ?_⟩
    rw [hwz, ← P.quadrant_rowChart he h6' r h hzd]
    congr 1
    have hre : z.1.re = bandPlace l 0 := by rw [hz1]; simp [bandPoint, m2]
    have hre0 : z.1.re ≤ 0 := by
      have := radial_le_straight (φ := 0) m1 m2
      rw [hre, bandPlace]
      nlinarith [(bandShift_mem l).2]
    rw [rowChart, if_pos hre0, hzf, hre, hlp]
    refine Prod.ext (Prod.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [hz1, bandPoint]
  · -- along the far half
    obtain ⟨l1, l2⟩ := leftLevel_mem hb
    have hb' : -a ∈ Icc (Real.arctan 4) Real.pi := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    have hrl : rightLevel (-a) = -leftLevel a := by
      rw [rightLevel, leftLevel, sub_neg_eq_add, neg_div]
    have hs : 0 < bandScale (leftLevel a) := bandScale_pos ⟨by linarith, l2⟩
    have hp' : p ≤ e * bandScale (leftLevel a) := by
      rw [sideFront_far hb, hpush, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hs.le] at hpa
      exact hpa
    have hsw : bandScale (leftLevel a) ≤ boxWidth :=
      bandScale_three.1 ▸ bandScale_mono l1 l2 le_rfl
    rcases le_or_gt q e with hqe | hqe
    · exact P.exists_covered_box he h6' h r
        ⟨hp, hp'.trans (mul_le_of_le_one_right he.le (hsw.trans hw1))⟩ ⟨hq, hqe⟩
        (by nlinarith [mul_le_mul hp' hqe hq (by positivity),
          mul_le_mul_of_nonneg_left hsw (sq_nonneg e)])
    obtain ⟨l, ⟨m1, m2⟩, hlq, hls⟩ :=
      key _ hρ' (by have := continuous_rowCoord (t := P.scale) (L := P.len) (e := e); fun_prop)
        (-a) hb' q hqe hqa
    obtain ⟨w, hw', z, hz1, hzf, hzd, hwz⟩ := P.exists_covered_band he h6 hR hrow h r
      (l := -l) ⟨by linarith, by linarith⟩ (c := -p) (by
        rw [abs_neg, abs_of_nonneg hp]
        refine hp'.trans (mul_le_mul_of_nonneg_left ?_ he.le)
        rw [hrl] at hls
        simpa [bandScale] using hls)
    refine ⟨w, hw', ?_⟩
    rw [hwz, ← P.quadrant_rowChart he h6' r h hzd]
    rcases m2.eq_or_lt with rfl | m2'
    · -- the glued ends
      have hre : z.1.re = 0 := by rw [hz1]; simp [bandPoint, bandPlace_zero]
      rw [bandPlace_zero, neg_zero, rowCoord_zero] at hlq
      rw [rowChart, if_pos hre.le, hzf, hre, rowCoord_zero]
      have hp4 : p ≤ 4 * P.scale := by nlinarith
      refine P.quadrant_glue (by simpa using hp4) h (by simp [hz1, bandPoint]; positivity)
        ⟨by simp [middle], by simp [middle, ← hlq], by simp, ?_⟩
      apply Complex.ext <;> simp [hz1, bandPoint]
    congr 1
    have hre : z.1.re = -bandPlace l 0 := by
      rw [hz1, bandPoint_re_of_pos (by linarith), neg_neg]
    have hre0 : ¬z.1.re ≤ 0 := by
      linarith [bandPlace_neg (φ := 0) m1 m2' (by simp)]
    rw [rowChart, if_neg hre0, hzf, hre, hlq]
    refine Prod.ext (Prod.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [hz1, bandPoint]

/-- **The places behind the front are covered.** -/
theorem exists_covered : ∃ c > (0 : ℝ), c ≤ P.scale ∧ ∀ X₀ ∈ Ioc (0 : ℝ) c, ∀ e, 0 < e →
    16 * e ≤ X₀ → ∀ R, 6 * e ≤ R → R ≤ P.scale → P.RowsIn R → ∀ pq ∈ C.pairs, ∀ r : Bool,
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → ∀ s ∈ Icc (-13 / 64 : ℝ) (51 / 64),
        p ≤ (P.cornerPlaces s X₀).1 → q ≤ (P.cornerPlaces s X₀).2 →
        (∃ w ∈ levelBody (rowSense (C.sign pq) r), ‖w.2‖ ≤ 1 / 2 ∧
          P.rowPlumbing pq e r (levelPlace (rowSense (C.sign pq) r) w) =
            P.quadrant pq ((p, q), 0)) ∨
          ∃ u ∈ Icc (-1 : ℝ) 2, ∃ a ∈ Icc (-Real.pi) Real.pi,
            P.stretch e X₀ u a (0, 0) = (p, q) := by
  obtain ⟨ht, -, -⟩ := P.scale_pos
  obtain ⟨c, hc, hct, hrise⟩ := P.exists_isRising_stretch
  refine ⟨min c (P.scale / 8), lt_min hc (by linarith), (min_le_left _ _).trans hct,
    fun X₀ hX e he h16 R h6 hR hrow pq hpq r p q hp hq s hs hps hqs => ?_⟩
  obtain ⟨hX0, hXc⟩ := hX
  obtain ⟨hXc', hX8⟩ := le_min_iff.1 hXc
  obtain ⟨hr, -⟩ := hrise X₀ ⟨hX0, hXc'⟩ e he h16 (0, 0) (by norm_num) (by norm_num)
  obtain ⟨-, b1, -, b2, -⟩ := P.cornerPlaces_mem (b := r) (R := X₀) (by linarith) hs
    (show |X₀| ≤ X₀ by rw [abs_of_pos hX0]) (h := 0) (by simpa using hX0.le) (Y := 0)
    (by simpa using hX0.le)
  have hends : ∀ u, (P.stretch e X₀ u Real.pi (0, 0)).1 = P.middle ∧
      (P.stretch e X₀ u (-Real.pi) (0, 0)).2 = P.len - P.middle := fun u =>
    let h := P.stretch_ends (n := 1) (one_mul 1) he (h6.trans hR) u (0, 0)
    ⟨h.1, h.2.1⟩
  obtain ⟨a, ha, hsa⟩ := intermediate_value_Icc (by linarith [Real.pi_pos]) continuousOn_socketParam
    (show s ∈ Icc (socketParam (-Real.pi)) (socketParam Real.pi) by
      rwa [socketParam_pi, socketParam_neg_pi])
  rcases exists_front_eq (x := (p, q)) ((P.continuousOn_stretch (e := e) (X₀ := X₀)).comp
      (f := fun v : ℝ × ℝ => (v.1, v.2, ((0 : ℝ), (0 : ℝ)))) (by fun_prop)
      fun v hv => ⟨hv.1, hv.2, mem_univ _⟩)
      (fun u hu x hx y hy hxy => (hr.isFront u hu).fst_le x hx y hy hxy)
      (fun u hu x hx y hy hxy => (hr.isFront u hu).snd_le x hx y hy hxy)
      (fun u _ => (hqs.trans b2).trans (hends u).2.ge)
      (fun u _ => (hps.trans b1).trans (hends u).1.ge)
      ⟨by norm_num, a, ha, by rw [P.stretch_two, hsa]; exact ⟨hps, hqs⟩⟩ with
    ⟨a', ha', h1, h2⟩ | h'
  · rw [P.stretch_push (by norm_num), show ((-1 : ℝ) + 1) / 4 = 0 by norm_num] at h1 h2
    obtain ⟨w, hw, hwe⟩ := P.exists_covered_face he h6 hR hrow hpq r hp hq ha' h1 h2
    obtain ⟨w', hw', hhalf, e'⟩ := exists_levelPlace_eq_kinkPlace hw
    exact Or.inl ⟨w', hw', hhalf, by rw [e', hwe]⟩
  · exact Or.inr h'

end PlumbedDiscs.CornerPlan

end DiscEmbedding
