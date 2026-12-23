/-
Moving the fibres of the face onto the frames of the socket.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.FaceCoords
import Canon.Lemmas.Port.Analysis.SmoothTransition

/-!
# The fibres of the face made linear

Near the core of the twisted child, the imaginary coordinates of the face over the square are a
composite of the turn of the circle, the square, the two angles and their sines.  Each is moved
through injective maps onto its linear part, the turn first along the angle, and the linear map
then straight onto the frame of the socket: the determinant stays positive, as both frames are
positive and the mixed term is not negative.

## Main results

* `DiscEmbedding.CapModel.exists_radialFibre`: turns of the circle coned off.
* `DiscEmbedding.CapModel.exists_fibreSweep`: the move of the fibres.
-/

open Set Real Filter Function Topology

namespace DiscEmbedding

namespace CapModel

open StageHandle

noncomputable section

/-! ### Turns of the circle coned off -/

/-- A family of changes of the time on the circle gives maps of the plane which keep the norm,
jointly continuous, and injective where the time increases strictly. -/
theorem exists_radialFibre {X : Type*} [TopologicalSpace X] {τ : X → ℝ → ℝ}
    (hτ : Continuous fun p : X × ℝ => τ p.1 p.2) (h0 : ∀ x, τ x 0 = 0) (h1 : ∀ x, τ x 1 = 1) :
    ∃ F : X → ℂ → ℂ, Continuous (fun p : X × ℂ => F p.1 p.2) ∧ (∀ x b, ‖F x b‖ = ‖b‖) ∧
      (∀ x, StrictMonoOn (τ x) (Icc 0 1) → Injective (F x)) ∧
      ∀ x b, ∀ t ∈ Icc (0 : ℝ) 1, (t : UnitAddCircle) = angleOf b →
        F x b = ‖b‖ • unitPoint (τ x t) := by
  set C : X → UnitAddCircle → ℂ := fun x => AddCircle.liftIco 1 0 fun t => unitPoint (τ x t)
    with hC
  have hCt : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, C x (t : UnitAddCircle) = unitPoint (τ x t) :=
    fun x t ht => by
      rcases ht.2.lt_or_eq with h | rfl
      · simp only [hC]
        rw [AddCircle.liftIco_coe_apply ⟨ht.1, by linarith⟩]
      · simp only [hC]
        rw [AddCircle.coe_period, ← AddCircle.coe_zero,
          AddCircle.liftIco_coe_apply ⟨le_rfl, by norm_num⟩, h0, h1,
          show (1 : ℝ) = 0 + (1 : ℤ) by norm_num, unitPoint_add_int]
  have hCc : Continuous fun p : X × UnitAddCircle => C p.1 p.2 := by
    have h : Continuous fun p : X × ℝ => unitPoint (τ p.1 (Int.fract p.2)) :=
      ContinuousOn.comp_fract' (f := fun x t => unitPoint (τ x t))
        (continuous_unitPoint.comp hτ).continuousOn
        fun x => by rw [h0, h1, show (1 : ℝ) = 0 + (1 : ℤ) by norm_num, unitPoint_add_int]
    rw [← (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff]
    refine h.congr fun p => ?_
    show _ = C p.1 ((p.2 : ℝ) : UnitAddCircle)
    rw [← hCt p.1 _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
    refine congrArg (C p.1) ?_
    rw [Int.fract, AddCircle.coe_sub, show (((⌊p.2⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 from
      (AddCircle.coe_eq_zero_iff 1).2 ⟨⌊p.2⌋, zsmul_one _⟩, sub_zero]
  have hrep : ∀ θ : UnitAddCircle, ∃ t ∈ Ico (0 : ℝ) 1, (t : UnitAddCircle) = θ := fun θ =>
    ⟨_, by simpa using (AddCircle.equivIco 1 0 θ).2, AddCircle.coe_equivIco⟩
  have hCn : ∀ x θ, ‖C x θ‖ = 1 := fun x θ => by
    obtain ⟨t, ht, rfl⟩ := hrep θ
    rw [hCt x t (Ico_subset_Icc_self ht), norm_unitPoint]
  refine ⟨fun x b => ‖b‖ • C x (angleOf b), ?_, fun x b => ?_, fun x hm => ?_,
    fun x b t ht he => ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨x, b⟩
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [ContinuousAt, norm_zero, zero_smul]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_smul, norm_norm, hCn, mul_one]
      simpa using (continuous_snd.norm).tendsto ((x, 0) : X × ℂ)
    · have ha : ContinuousAt (fun p : X × ℂ => angleOf p.2) (x, b) :=
        ContinuousAt.comp (g := angleOf) (f := fun p : X × ℂ => p.2)
          (continuousOn_angleOf.continuousAt (isOpen_compl_singleton.mem_nhds hb))
          continuous_snd.continuousAt
      exact continuous_snd.norm.continuousAt.smul
        (ContinuousAt.comp (g := fun q : X × UnitAddCircle => C q.1 q.2) hCc.continuousAt
          (continuous_fst.continuousAt.prodMk ha))
  · rw [norm_smul, norm_norm, hCn, mul_one]
  · intro b b' h
    replace h : ‖b‖ • C x (angleOf b) = ‖b'‖ • C x (angleOf b') := h
    have hn : ‖b‖ = ‖b'‖ := by
      have := congrArg norm h
      rwa [norm_smul, norm_smul, norm_norm, norm_norm, hCn, hCn, mul_one, mul_one] at this
    rcases eq_or_ne b 0 with rfl | hb
    · exact (norm_eq_zero.1 (by rw [← hn, norm_zero])).symm
    have hb' : b' ≠ 0 := fun e => hb (norm_eq_zero.1 (by rw [hn, e, norm_zero]))
    rw [hn] at h
    have hcc := smul_right_injective ℂ (norm_ne_zero_iff.2 hb') h
    have key : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → τ x t ∈ Ico (0 : ℝ) 1 := fun {t} ht => by
      refine ⟨?_, ?_⟩
      · rw [← h0 x]
        exact hm.monotoneOn ⟨le_rfl, zero_le_one⟩ (Ico_subset_Icc_self ht) ht.1
      · rw [← h1 x]
        exact hm (Ico_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ ht.2
    obtain ⟨t, ht, hte⟩ := hrep (angleOf b)
    obtain ⟨t', ht', hte'⟩ := hrep (angleOf b')
    rw [← hte, ← hte', hCt x t (Ico_subset_Icc_self ht),
      hCt x t' (Ico_subset_Icc_self ht')] at hcc
    have htt := hm.injOn (Ico_subset_Icc_self ht) (Ico_subset_Icc_self ht')
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using key ht)
        (by simpa using key ht')).1 (AddCircle.injective_toCircle one_ne_zero (Subtype.ext hcc)))
    subst htt
    rw [← smul_inv_smul₀ (norm_ne_zero_iff.2 hb) b, ← toCircle_angleOf hb, ← hte, hte', hn,
      toCircle_angleOf hb', smul_inv_smul₀ (norm_ne_zero_iff.2 hb')]
  · show ‖b‖ • C x (angleOf b) = ‖b‖ • unitPoint (τ x t)
    rw [← he, hCt x t ht]

/-- The fibre square on the way to the coordinates `(im, re)`, jointly with the turn of the circle
undone: `Q 0 d = square ∘ kinkFibre d` and `Q 1 d = imRe`. -/
theorem exists_squarePath :
    ∃ Q : ℝ → ℝ → ℂ → ℝ × ℝ, Continuous (fun p : ℝ × ℝ × ℂ => Q p.1 p.2.1 p.2.2) ∧
      (∀ d b, Q 0 d b = square (kinkFibre d b)) ∧ (∀ d b, Q 1 d b = (b.im, b.re)) ∧
      (∀ μ d, μ ∈ Icc (0 : ℝ) 1 → |d| ≤ 1 / 4 → Injective (Q μ d)) ∧
      ∀ μ d b, μ ∈ Icc (0 : ℝ) 1 → ‖Q μ d b‖ ≤ ‖b‖ := by
  obtain ⟨F, hFc, hFn, hFi, hFe⟩ := exists_radialFibre
    (τ := fun (x : ℝ × ℝ) t => (1 - x.1) * kinkTime x.2 t + x.1 * t)
    (((continuous_const.sub continuous_fst.fst).mul (continuous_kinkTime.comp
        (continuous_fst.snd.prodMk continuous_snd))).add (continuous_fst.fst.mul continuous_snd))
    (fun x => by simp [kinkTime_zero]) (fun x => by simp [kinkTime_one])
  have hrep : ∀ θ : UnitAddCircle, ∃ t ∈ Icc (0 : ℝ) 1, (t : UnitAddCircle) = θ := fun θ =>
    ⟨_, Ico_subset_Icc_self (by simpa using (AddCircle.equivIco 1 0 θ).2), AddCircle.coe_equivIco⟩
  have hF0 : ∀ d b, F (0, d) b = kinkFibre d b := fun d b => by
    obtain ⟨t, ht, he⟩ := hrep (angleOf b)
    rw [hFe _ b t ht he, kinkFibre, ← he, kinkCircle_coe d ht]
    simp
  have hF1 : ∀ d b, F (1, d) b = b := fun d b => by
    obtain ⟨t, ht, he⟩ := hrep (angleOf b)
    rw [hFe _ b t ht he]
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · simp only [sub_self, zero_mul, zero_add, one_mul, unitPoint, he]
      rw [toCircle_angleOf hb, smul_inv_smul₀ (norm_ne_zero_iff.2 hb)]
  refine ⟨fun μ d b => (1 - μ) • square (F (μ, d) b) + μ • imRe (F (μ, d) b), ?_, fun d b => ?_,
    fun d b => ?_, fun μ d hμ hd => ?_, fun μ d b hμ => ?_⟩
  · have h : Continuous fun p : ℝ × ℝ × ℂ => F (p.1, p.2.1) p.2.2 :=
      hFc.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
    exact ((continuous_const.sub continuous_fst).smul (continuous_square.comp h)).add
      (continuous_fst.smul (imRe.continuous.comp h))
  · simp [hF0]
  · simp [hF1, imRe_apply]
  · have hm : StrictMonoOn (fun t => (1 - μ) * kinkTime d t + μ * t) (Icc 0 1) :=
      fun s hs t ht hst => by
        have := strictMonoOn_kinkTime hd hs ht hst
        show (1 - μ) * kinkTime d s + μ * s < (1 - μ) * kinkTime d t + μ * t
        rcases hμ.1.eq_or_lt with h | h
        · subst h; linarith
        · nlinarith [hμ.2]
    intro b b' h
    refine hFi (μ, d) hm ?_
    set w := F (μ, d) b
    set w' := F (μ, d) b'
    replace h : (1 - μ) • square w + μ • imRe w = (1 - μ) • square w' + μ • imRe w' := h
    have hk : ∀ z : ℂ, z ≠ 0 → ∃ c : ℝ, 0 < c ∧ (1 - μ) • square z + μ • imRe z = c • imRe z :=
      fun z hz => by
      have hz' : 0 < ‖imRe z‖ := norm_pos_iff.2 fun e => hz (imRe.map_eq_zero_iff.1 e)
      refine ⟨(1 - μ) * (‖z‖ / ‖imRe z‖) + μ, ?_, ?_⟩
      · have : 0 < ‖z‖ / ‖imRe z‖ := div_pos (norm_pos_iff.2 hz) hz'
        rcases hμ.1.eq_or_lt with e | e
        · subst e; linarith
        · nlinarith [hμ.2]
      · rw [add_smul, mul_smul]
        rfl
    rcases eq_or_ne w 0 with hw | hw
    · by_contra hne
      obtain ⟨c, hc, hce⟩ := hk w' fun e => hne (hw.trans e.symm)
      simp only [hw, square, rescale_zero, map_zero, smul_zero, add_zero] at h
      rw [← square, hce, eq_comm, smul_eq_zero] at h
      exact hne (hw.trans (imRe.map_eq_zero_iff.1 (h.resolve_left hc.ne')).symm)
    obtain ⟨c, hc, hce⟩ := hk w hw
    have hw' : w' ≠ 0 := fun e => by
      simp only [e, square, rescale_zero, map_zero, smul_zero, add_zero] at h
      rw [← square, hce, smul_eq_zero] at h
      exact hw (imRe.map_eq_zero_iff.1 (h.resolve_left hc.ne'))
    obtain ⟨c', hc', hce'⟩ := hk w' hw'
    have hr : w' = (c / c') • w := by
      refine imRe.injective ?_
      rw [map_smul, div_eq_inv_mul, ← smul_smul, ← hce, h, hce', inv_smul_smul₀ hc'.ne']
    have hr0 : 0 ≤ c / c' := (div_pos hc hc').le
    have he : (c / c' - 1) • ((1 - μ) • square w + μ • imRe w) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      conv_rhs => rw [h, hr, square_smul hr0, map_smul]
      module
    rw [hce, smul_eq_zero, smul_eq_zero, sub_eq_zero] at he
    rcases he with e | e | e
    · rw [hr, e, one_smul]
    · exact absurd e hc.ne'
    · exact absurd (imRe.map_eq_zero_iff.1 e) hw
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hμ.2), Real.norm_of_nonneg hμ.1,
      norm_square, hFn]
    have : ‖imRe (F (μ, d) b)‖ ≤ ‖b‖ := by
      rw [imRe_apply, ← hFn (μ, d) b]
      exact max_le (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _)
    nlinarith [hμ.1]

/-! ### The radii and angles on the three parts of the circle -/

/-- The slope of the lag at the phase `0`. -/
def lagSlope (a : ℝ) : ℝ :=
  if |a| ≤ arctan 4 then
    (1 - boxWeight (a / arctan 4)) * boxRadius (-(a / arctan 4)) /
      (boxWeight (a / arctan 4) * boxRadius (a / arctan 4) +
        (1 - boxWeight (a / arctan 4)) * boxRadius (-(a / arctan 4)))
  else if 0 < a then 0 else 1

/-- The place along the band, left of the middle, of an angle beyond the box to the right. -/
def rightLevel (a : ℝ) : ℝ := -(3 * (π - a)) / (π - arctan 4)

/-- The place along the band of an angle beyond the box to the left. -/
def leftLevel (a : ℝ) : ℝ := 3 * (π + a) / (π - arctan 4)

theorem pi_sub_arctan_four_pos : 0 < π - arctan 4 := by
  linarith [arctan_lt_pi_div_two 4, pi_pos]

theorem rightLevel_mem {a : ℝ} (h : a ∈ Icc (arctan 4) π) : rightLevel a ∈ Icc (-3 : ℝ) 0 := by
  have hd := pi_sub_arctan_four_pos
  rw [rightLevel, mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> linarith [h.1, h.2]

theorem leftLevel_mem {a : ℝ} (h : a ∈ Icc (-π) (-arctan 4)) : leftLevel a ∈ Icc (0 : ℝ) 3 := by
  have hd := pi_sub_arctan_four_pos
  rw [leftLevel, mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> linarith [h.1, h.2]

theorem bandScale_three : bandScale 3 = boxWidth ∧ bandScale (-3) = boxWidth := by
  constructor <;> simp [bandScale, bandShift_neg_three, bandRadius_neg_three]

theorem pushRadius_one (s : ℝ) : pushRadius s 1 = 1 := by simp [pushRadius]

/-- To the right of the box the first radius is that of the band and the lag is none. -/
theorem loopParts_right (s : ℝ) {a : ℝ} (h : a ∈ Icc (arctan 4) π) :
    loopRadii s a =
        (bandGrowth (-|rightLevel a|), pushRadius s (bandScale (rightLevel a))) ∧
      loopBends a = (1, 1 - 2 * smoothTransition (rightLevel a + 1 / 2)) ∧
      (∀ ψ, loopLag a ψ = 0) ∧ lagSlope a = 0 := by
  have h4 := arctan_four_pos
  rcases h.1.eq_or_lt with rfl | hlt
  · have hl : rightLevel (arctan 4) = -3 := by
      rw [rightLevel, neg_div, mul_div_assoc, div_self pi_sub_arctan_four_pos.ne', mul_one]
    have hS : smoothTransition ((-3 : ℝ) + 1 / 2) = 0 :=
      smoothTransition.zero_of_nonpos (by norm_num)
    refine ⟨?_, ?_, fun ψ => ?_, ?_⟩
    · rw [loopRadii, if_pos (by rw [abs_of_pos h4]), hl, div_self h4.ne', boxRadius_one,
        boxRadius_neg_one, pushRadius_one, bandScale_three.2]
      norm_num [bandGrowth_neg_three]
    · rw [loopBends, if_neg (by linarith), if_neg (lt_irrefl _), hl, hS]
      norm_num
    · rw [loopLag, if_pos (by rw [abs_of_pos h4]), div_self h4.ne', boxWeight_one]
      simp
    · rw [lagSlope, if_pos (by rw [abs_of_pos h4]), div_self h4.ne', boxWeight_one]
      simp
  · have ha : 0 < a := h4.trans hlt
    have hn : ¬|a| ≤ arctan 4 := by rw [abs_of_pos ha]; linarith
    have hb : bandLevel a = rightLevel a := by rw [bandLevel, if_pos ha, rightLevel]
    refine ⟨?_, ?_, fun ψ => ?_, ?_⟩
    · rw [loopRadii, if_neg hn, if_pos ha, hb]
    · rw [loopBends, if_neg (by linarith), if_pos hlt, hb]
    · rw [loopLag, if_neg hn, if_pos ha]
    · rw [lagSlope, if_neg hn, if_pos ha]

/-- To the left of the box the second radius is that of the band and the lag is the phase. -/
theorem loopParts_left (s : ℝ) {a : ℝ} (h : a ∈ Icc (-π) (-arctan 4)) :
    loopRadii s a =
        (pushRadius s (bandScale (leftLevel a)), bandGrowth (-|leftLevel a|)) ∧
      loopBends a = (2 * smoothTransition (leftLevel a + 1 / 2) - 1, 1) ∧
      (∀ ψ, |ψ| < π / 2 → loopLag a ψ = ψ) ∧ lagSlope a = 1 := by
  have h4 := arctan_four_pos
  rcases h.2.eq_or_lt with rfl | hlt
  · have hl : leftLevel (-arctan 4) = 3 := by
      rw [leftLevel, ← sub_eq_add_neg, mul_div_assoc, div_self pi_sub_arctan_four_pos.ne', mul_one]
    have hS : smoothTransition ((3 : ℝ) + 1 / 2) = 1 :=
      smoothTransition.one_of_one_le (by norm_num)
    have habs : |(-arctan 4)| ≤ arctan 4 := by rw [abs_neg, abs_of_pos h4]
    refine ⟨?_, ?_, fun ψ hψ => ?_, ?_⟩
    · rw [loopRadii, if_pos habs, hl, neg_div, div_self h4.ne', neg_neg, boxRadius_one,
        boxRadius_neg_one, pushRadius_one, bandScale_three.1]
      norm_num [bandGrowth_neg_three]
    · rw [loopBends, if_neg (lt_irrefl _), if_neg (by linarith), hl, hS]
      norm_num
    · rw [loopLag, if_pos habs, neg_div, div_self h4.ne', boxWeight_neg_one, neg_neg,
        boxRadius_one]
      simp only [sub_zero, one_mul, zero_mul, zero_add]
      rw [← tan_eq_sin_div_cos, arctan_tan (abs_lt.1 hψ).1 (abs_lt.1 hψ).2]
    · rw [lagSlope, if_pos habs, neg_div, div_self h4.ne', boxWeight_neg_one, neg_neg,
        boxRadius_one]
      norm_num
  · have ha : a < 0 := by linarith
    have hn : ¬|a| ≤ arctan 4 := by rw [abs_of_neg ha]; linarith
    have hb : bandLevel a = leftLevel a := by rw [bandLevel, if_neg (not_lt.2 ha.le), leftLevel]
    refine ⟨?_, ?_, fun ψ _ => ?_, ?_⟩
    · rw [loopRadii, if_neg hn, if_neg (not_lt.2 ha.le), hb]
    · rw [loopBends, if_pos hlt, if_neg (by linarith), hb]
    · rw [loopLag, if_neg hn, if_neg (not_lt.2 ha.le)]
    · rw [lagSlope, if_neg hn, if_neg (not_lt.2 ha.le)]

/-- In the box both angles take the whole angle across. -/
theorem loopBends_box {a : ℝ} (h : |a| ≤ arctan 4) : loopBends a = (1, 1) := by
  rw [loopBends, if_neg (not_lt.2 (abs_le.1 h).1), if_neg (not_lt.2 (abs_le.1 h).2)]

theorem circle_cases {a : ℝ} (h : a ∈ Icc (-π) π) :
    |a| ≤ arctan 4 ∨ a ∈ Icc (arctan 4) π ∨ a ∈ Icc (-π) (-arctan 4) := by
  rcases le_total |a| (arctan 4) with h' | h'
  · exact Or.inl h'
  · rcases le_abs.1 h' with e | e
    exacts [Or.inr (Or.inl ⟨e, h.2⟩), Or.inr (Or.inr ⟨h.1, by linarith⟩)]

theorem pushRadius_mem {r : ℝ} (h0 : 0 < r) (h2 : r ≤ 2) :
    pushRadius (1 / 4) r ∈ Ioc (0 : ℝ) 2 := by
  rw [pushRadius]
  rcases le_total r 1 with h | h
  · rw [max_eq_right (sub_nonneg.2 h)]
    constructor <;> nlinarith
  · rw [max_eq_left (sub_nonpos.2 h)]
    constructor <;> linarith

theorem bandScale_le {l : ℝ} (hl : |l| ≤ 3) : bandScale l ≤ 1 := by
  have hR := one_le_bandRadius (show -3 ≤ -|l| by linarith)
  have h1 : boxWidth / bandRadius (-|l|) ≤ 1 :=
    (div_le_one (by linarith)).2 (by norm_num [boxWidth]; linarith)
  obtain ⟨s0, s1⟩ := bandShift_mem (-|l|)
  have h2 : boxWidth / 2 ≤ 1 := by norm_num [boxWidth]
  rw [bandScale]
  nlinarith

theorem loopRadii_mem {a : ℝ} (h : a ∈ Icc (-π) π) :
    (loopRadii (1 / 4) a).1 ∈ Ioc (0 : ℝ) 2 ∧ (loopRadii (1 / 4) a).2 ∈ Ioc (0 : ℝ) 2 := by
  have h4 := arctan_four_pos
  have hG : ∀ l : ℝ, |l| ≤ 3 → bandGrowth (-|l|) ∈ Ioc (0 : ℝ) 2 := fun l hl => by
    obtain ⟨g1, g2⟩ := bandGrowth_mem (show -3 ≤ -|l| by linarith) (neg_nonpos.2 (abs_nonneg l))
    exact ⟨by linarith [one_le_bandRadius (show -3 ≤ -|l| by linarith)], g2⟩
  have hS : ∀ l : ℝ, |l| ≤ 3 → pushRadius (1 / 4) (bandScale l) ∈ Ioc (0 : ℝ) 2 := fun l hl =>
    pushRadius_mem (bandScale_pos (abs_le.1 hl)) (by linarith [bandScale_le hl])
  rcases circle_cases h with h' | h' | h'
  · have hY : |a / arctan 4| ≤ 1 := by
      rw [abs_div, abs_of_pos h4, div_le_one h4]; exact h'
    rw [loopRadii, if_pos h']
    exact ⟨pushRadius_mem (boxRadius_pos _) ((boxRadius_mem hY).2.trans one_le_two),
      pushRadius_mem (boxRadius_pos _)
        ((boxRadius_mem (by rwa [abs_neg])).2.trans one_le_two)⟩
  · obtain ⟨l1, l2⟩ := rightLevel_mem h'
    rw [(loopParts_right _ h').1]
    exact ⟨hG _ (abs_le.2 ⟨l1, by linarith⟩), hS _ (abs_le.2 ⟨l1, by linarith⟩)⟩
  · obtain ⟨l1, l2⟩ := leftLevel_mem h'
    rw [(loopParts_left _ h').1]
    exact ⟨hS _ (abs_le.2 ⟨by linarith, l2⟩), hG _ (abs_le.2 ⟨by linarith, l2⟩)⟩

theorem loopBends_mem {a : ℝ} (h : a ∈ Icc (-π) π) :
    (loopBends a).1 ∈ Icc (0 : ℝ) 1 ∧ (loopBends a).2 ∈ Icc (0 : ℝ) 1 := by
  rcases circle_cases h with h' | h' | h'
  · rw [loopBends_box h']
    norm_num
  · rw [(loopParts_right 0 h').2.1]
    have h1 := smoothTransition.monotone
      (show rightLevel a + 1 / 2 ≤ 1 / 2 by linarith [(rightLevel_mem h').2])
    have h0 := smoothTransition.nonneg (rightLevel a + 1 / 2)
    rw [Port.smoothTransition_half] at h1
    exact ⟨⟨zero_le_one, le_rfl⟩, by constructor <;> linarith⟩
  · rw [(loopParts_left 0 h').2.1]
    have h1 := smoothTransition.monotone
      (show 1 / 2 ≤ leftLevel a + 1 / 2 by linarith [(leftLevel_mem h').1])
    have h0 := smoothTransition.le_one (leftLevel a + 1 / 2)
    rw [Port.smoothTransition_half] at h1
    exact ⟨by constructor <;> linarith, ⟨zero_le_one, le_rfl⟩⟩

theorem abs_loopLag_le {a ψ : ℝ} (h : a ∈ Icc (-π) π) (hψ : |ψ| ≤ 1 / 4) :
    |loopLag a ψ| ≤ 2 * |ψ| ∧ lagSlope a ∈ Icc (0 : ℝ) 1 := by
  rcases circle_cases h with h' | h' | h'
  · rw [loopLag, if_pos h', lagSlope, if_pos h']
    set Y := a / arctan 4
    obtain ⟨w0, w1⟩ := boxWeight_mem Y
    have hp := mul_nonneg w0 (boxRadius_pos Y).le
    have hq := mul_nonneg (sub_nonneg.2 w1) (boxRadius_pos (-Y)).le
    set p := boxWeight Y * boxRadius Y with hpdef
    set q := (1 - boxWeight Y) * boxRadius (-Y) with hqdef
    have hpq : 0 < p + q := by
      rcases w0.eq_or_lt with e | e
      · have : q = boxRadius (-Y) := by rw [hqdef, ← e]; ring
        linarith [boxRadius_pos (-Y)]
      · linarith [mul_pos e (boxRadius_pos Y)]
    refine ⟨?_, div_nonneg hq hpq.le, (div_le_one hpq).2 (by linarith)⟩
    have hc : 1 / 2 ≤ cos ψ := by
      nlinarith [one_sub_sq_div_two_le_cos (x := ψ), sq_abs ψ, abs_nonneg ψ]
    have hden : 0 < p + q * cos ψ := by nlinarith
    refine (abs_arctan_le _).trans ?_
    rw [abs_div, abs_of_pos hden, abs_mul, abs_of_nonneg hq, div_le_iff₀ hden]
    have h2 : q ≤ 2 * (p + q * cos ψ) := by nlinarith
    calc q * |sin ψ| ≤ q * |ψ| := mul_le_mul_of_nonneg_left abs_sin_le_abs hq
      _ ≤ 2 * (p + q * cos ψ) * |ψ| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = 2 * |ψ| * (p + q * cos ψ) := by ring
  · rw [(loopParts_right 0 h').2.2.1, (loopParts_right 0 h').2.2.2]
    simp
  · rw [(loopParts_left 0 h').2.2.1 ψ (by linarith [pi_gt_three]), (loopParts_left 0 h').2.2.2]
    exact ⟨by linarith [abs_nonneg ψ], by norm_num⟩

theorem continuous_boxRadius : Continuous boxRadius :=
  Real.continuous_sqrt.comp (continuous_orbitSq.comp
    ((continuous_id.mul continuous_const).prodMk continuous_const))

/-- The loop parts are continuous in the angle, jointly with a small phase. -/
theorem continuousOn_loopParts :
    ContinuousOn (fun q : ℝ × ℝ =>
      (loopRadii (1 / 4) q.1, loopBends q.1, loopLag q.1 q.2, lagSlope q.1))
      (Icc (-π) π ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4)) := by
  have h4 := arctan_four_pos
  have hcov : Icc (-π) π ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4) =
      (Icc (-arctan 4) (arctan 4) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4)) ∪
        ((Icc (arctan 4) π ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4)) ∪
          (Icc (-π) (-arctan 4) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4))) := by
    have := pi_sub_arctan_four_pos
    rw [← union_prod, ← union_prod]
    congr 1
    ext a
    simp only [mem_union, mem_Icc, ← abs_le]
    constructor
    · exact fun h => circle_cases (abs_le.1 h)
    · rintro (h | h | h) <;> rw [abs_le] at *
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], h.2⟩
      · exact ⟨h.1, by linarith [h.2]⟩
  have hpush : Continuous (pushRadius (1 / 4)) := by unfold pushRadius; fun_prop
  have hS := smoothTransition.continuous
  have hbR : Continuous bandRadius := by
    have e : bandRadius = boxRadius ∘ bandHeight := funext bandRadius_eq_boxRadius
    rw [e]
    exact continuous_boxRadius.comp (by unfold bandHeight; fun_prop)
  have hsh : Continuous bandShift := hS.comp (by fun_prop)
  have hgr : Continuous fun l : ℝ => bandGrowth (-|l|) := by
    have : Continuous bandGrowth := by unfold bandGrowth; fun_prop
    exact this.comp (by fun_prop)
  have hsc : Continuous bandScale := by
    have hne : ∀ l : ℝ, bandRadius (-|l|) ≠ 0 := fun l => by
      rw [bandRadius_eq_boxRadius]; exact (boxRadius_pos _).ne'
    have h1 : Continuous fun l : ℝ => bandShift (-|l|) := hsh.comp (by fun_prop)
    have h2 : Continuous fun l : ℝ => bandRadius (-|l|) := hbR.comp (by fun_prop)
    exact ((continuous_const.sub h1).mul (continuous_const.div h2 hne)).add
      (h1.mul continuous_const)
  have hlr : Continuous rightLevel := by unfold rightLevel; fun_prop
  have hll : Continuous leftLevel := by unfold leftLevel; fun_prop
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc))
    (isClosed_Icc.prod isClosed_Icc)
    ((isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc))
  · set Y : ℝ × ℝ → ℝ := fun q => q.1 / arctan 4
    have hY : Continuous Y := by fun_prop
    have hw : Continuous fun q => boxWeight (Y q) := hS.comp (hY.add continuous_const)
    have hR := continuous_boxRadius.comp hY
    have hR' := continuous_boxRadius.comp hY.neg
    have hden : ∀ q : ℝ × ℝ, ∀ c : ℝ, 0 < c → c ≤ 1 →
        0 < boxWeight (Y q) * boxRadius (Y q) +
          (1 - boxWeight (Y q)) * boxRadius (-Y q) * c := fun q c hc _ => by
      obtain ⟨w0, w1⟩ := boxWeight_mem (Y q)
      have := boxRadius_pos (Y q)
      have := mul_pos (boxRadius_pos (-Y q)) hc
      rcases w0.eq_or_lt with e | e
      · rw [← e]; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 w1) this.le]
    refine (((hpush.comp hR).prodMk (hpush.comp hR')).continuousOn.prodMk
      ((continuousOn_const (c := ((1 : ℝ), (1 : ℝ)))).prodMk
        ((continuous_arctan.comp_continuousOn (ContinuousOn.div
            (f := fun q => (1 - boxWeight (Y q)) * boxRadius (-Y q) * sin q.2)
            (g := fun q => boxWeight (Y q) * boxRadius (Y q) +
              (1 - boxWeight (Y q)) * boxRadius (-Y q) * cos q.2) ?_ ?_ ?_)).prodMk
          (ContinuousOn.div (f := fun q => (1 - boxWeight (Y q)) * boxRadius (-Y q))
            (g := fun q => boxWeight (Y q) * boxRadius (Y q) +
              (1 - boxWeight (Y q)) * boxRadius (-Y q)) ?_ ?_ ?_)))).congr fun q hq => ?_
    rotate_right
    · have h : |q.1| ≤ arctan 4 := abs_le.2 hq.1
      simp only [loopRadii, if_pos h, loopBends_box h, loopLag, lagSlope, comp_apply, Pi.div_apply,
        Pi.neg_apply, Y]
    · exact (((continuous_const.sub hw).mul hR').mul
        (continuous_sin.comp continuous_snd)).continuousOn
    · exact ((hw.mul hR).add (((continuous_const.sub hw).mul hR').mul
        (continuous_cos.comp continuous_snd))).continuousOn
    · intro q hq
      refine (hden q _ (cos_pos_of_mem_Ioo ⟨?_, ?_⟩) (cos_le_one _)).ne' <;>
        linarith [hq.2.1, hq.2.2, pi_gt_three]
    · exact ((continuous_const.sub hw).mul hR').continuousOn
    · exact ((hw.mul hR).add ((continuous_const.sub hw).mul hR')).continuousOn
    · intro q _
      simpa using (hden q 1 one_pos le_rfl).ne'
  · refine Continuous.continuousOn (f := fun q : ℝ × ℝ =>
      ((bandGrowth (-|rightLevel q.1|), pushRadius (1 / 4) (bandScale (rightLevel q.1))),
        ((1 : ℝ), 1 - 2 * smoothTransition (rightLevel q.1 + 1 / 2)), (0 : ℝ), (0 : ℝ)))
      ?_ |>.congr fun q hq => ?_
    · have := hlr.comp (continuous_fst : Continuous fun q : ℝ × ℝ => q.1)
      exact ((hgr.comp this).prodMk (hpush.comp (hsc.comp this))).prodMk
        ((continuous_const.prodMk (continuous_const.sub (continuous_const.mul
          (hS.comp (this.add continuous_const))))).prodMk continuous_const)
    · obtain ⟨e1, e2, e3, e4⟩ := loopParts_right (1 / 4) hq.1
      simp only [e1, e2, e3, e4]
  · refine Continuous.continuousOn (f := fun q : ℝ × ℝ =>
      ((pushRadius (1 / 4) (bandScale (leftLevel q.1)), bandGrowth (-|leftLevel q.1|)),
        (2 * smoothTransition (leftLevel q.1 + 1 / 2) - 1, (1 : ℝ)), q.2, (1 : ℝ)))
      ?_ |>.congr fun q hq => ?_
    · have := hll.comp (continuous_fst : Continuous fun q : ℝ × ℝ => q.1)
      exact ((hpush.comp (hsc.comp this)).prodMk (hgr.comp this)).prodMk
        ((((continuous_const.mul (hS.comp (this.add continuous_const))).sub
          continuous_const).prodMk continuous_const).prodMk
            (continuous_snd.prodMk continuous_const))
    · obtain ⟨e1, e2, e3, e4⟩ := loopParts_left (1 / 4) hq.1
      simp only [e1, e2, e4, e3 q.2 (abs_lt.2 ⟨by linarith [hq.2.1, pi_gt_three],
        by linarith [hq.2.2, pi_gt_three]⟩)]

/-! ### The move of the fibres -/

/-- The sine on the way to its argument. -/
def sinPath (μ x : ℝ) : ℝ := (1 - μ) * sin x + μ * x

/-- The angles on the way to their linear parts. -/
def anglePath (n : ℤ) (μ a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  let φ := (1 - μ) * -arctan (4 * v.1) + μ * -(4 * v.1)
  let ψ := (1 - μ) * arctan v.2 + μ * v.2
  let g := (1 - μ) * loopLag a ψ + μ * (lagSlope a * ψ)
  ((loopBends a).1 * φ - n * g, n * (loopBends a).2 * φ + ψ - g)

/-- The fibre of the face on the way to its linear part. -/
def facePath (n : ℤ) (μ a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (-((loopRadii (1 / 4) a).1 * sinPath μ (anglePath n μ a v).1),
    (loopRadii (1 / 4) a).2 * sinPath μ (anglePath n μ a v).2)

theorem facePath_zero (n : ℤ) (a : ℝ) (v : ℝ × ℝ) :
    facePath n 0 a v = faceFibre n (1 / 4) a v := by
  simp [facePath, anglePath, sinPath, faceFibre, faceAngles]

theorem abs_mix_le {μ x y c : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hx : |x| ≤ c) (hy : |y| ≤ c) :
    |(1 - μ) * x + μ * y| ≤ c := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hμ.2), abs_of_nonneg hμ.1]
  nlinarith [hμ.1, hμ.2]

theorem strictMono_mix {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictMonoOn f s) (hg : StrictMonoOn g s) :
    StrictMonoOn (fun x => (1 - μ) * f x + μ * g x) s := fun x hx y hy hxy => by
  have h1 := hf hx hy hxy
  have h2 := hg hx hy hxy
  show (1 - μ) * f x + μ * g x < (1 - μ) * f y + μ * g y
  rcases hμ.1.eq_or_lt with e | e
  · subst e; linarith
  · nlinarith [hμ.2]

variable {n : ℤ} {μ a : ℝ} {v : ℝ × ℝ}

theorem abs_anglePath_le (hn : n = 1 ∨ n = -1) (hμ : μ ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (-π) π)
    (hv : ‖v‖ ≤ 1 / 64) :
    |(1 - μ) * arctan v.2 + μ * v.2| ≤ 1 / 64 ∧
      |(anglePath n μ a v).1| ≤ 7 / 64 ∧ |(anglePath n μ a v).2| ≤ 7 / 64 := by
  have h1 : |v.1| ≤ 1 / 64 := (norm_fst_le v).trans hv
  have h2 : |v.2| ≤ 1 / 64 := (norm_snd_le v).trans hv
  simp only [anglePath]
  set φ := (1 - μ) * -arctan (4 * v.1) + μ * -(4 * v.1)
  set ψ := (1 - μ) * arctan v.2 + μ * v.2
  have hψ : |ψ| ≤ 1 / 64 := abs_mix_le hμ ((abs_arctan_le _).trans h2) h2
  have hφ : |φ| ≤ 4 / 64 := by
    have h41 : |4 * v.1| ≤ 4 / 64 := by rw [abs_mul]; norm_num; linarith
    exact abs_mix_le hμ (by rw [abs_neg]; exact (abs_arctan_le _).trans h41)
      (by rw [abs_neg]; exact h41)
  obtain ⟨hg, hm⟩ := abs_loopLag_le ha (hψ.trans (by norm_num))
  obtain ⟨b1, b2⟩ := loopBends_mem ha
  have hgb : |(1 - μ) * loopLag a ψ + μ * (lagSlope a * ψ)| ≤ 2 / 64 := by
    refine abs_mix_le hμ (hg.trans (by linarith)) ?_
    rw [abs_mul, abs_of_nonneg hm.1]
    nlinarith [hm.2, abs_nonneg ψ]
  set g := (1 - μ) * loopLag a ψ + μ * (lagSlope a * ψ)
  obtain ⟨g1, g2⟩ := abs_le.1 hgb
  obtain ⟨p1, p2⟩ := abs_le.1 hψ
  obtain ⟨f1, f2⟩ := abs_le.1 hφ
  refine ⟨hψ, ?_, ?_⟩ <;> rw [abs_le] <;> rcases hn with rfl | rfl <;> push_cast <;>
    constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]

theorem abs_facePath_le (hn : n = 1 ∨ n = -1) (hμ : μ ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (-π) π)
    (hv : ‖v‖ ≤ 1 / 64) : |(facePath n μ a v).1| ≤ 7 / 32 ∧ |(facePath n μ a v).2| ≤ 7 / 32 := by
  obtain ⟨-, h1, h2⟩ := abs_anglePath_le hn hμ ha hv
  obtain ⟨⟨r0, r1⟩, ⟨s0, s1⟩⟩ := loopRadii_mem ha
  have k : ∀ {x : ℝ}, |x| ≤ 7 / 64 → |sinPath μ x| ≤ 7 / 64 := fun hx =>
    abs_mix_le hμ (abs_sin_le_abs.trans hx) hx
  simp only [facePath, abs_neg, abs_mul, abs_of_pos r0, abs_of_pos s0]
  constructor <;> nlinarith [k h1, k h2, abs_nonneg (sinPath μ (anglePath n μ a v).1),
    abs_nonneg (sinPath μ (anglePath n μ a v).2)]

theorem injOn_facePath (hn : n = 1 ∨ n = -1) (hμ : μ ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (-π) π) :
    InjOn (facePath n μ a) (Metric.closedBall 0 (1 / 64)) := by
  intro v hv w hw h
  rw [mem_closedBall_zero_iff] at hv hw
  obtain ⟨hvψ, hv1, hv2⟩ := abs_anglePath_le hn hμ ha hv
  obtain ⟨hwψ, hw1, hw2⟩ := abs_anglePath_le hn hμ ha hw
  obtain ⟨⟨r0, -⟩, ⟨s0, -⟩⟩ := loopRadii_mem ha
  have hsin : InjOn (sinPath μ) (Icc (-(π / 2)) (π / 2)) :=
    (strictMono_mix hμ strictMonoOn_sin (strictMono_id.strictMonoOn _)).injOn
  have hI : ∀ {x : ℝ}, |x| ≤ 7 / 64 → x ∈ Icc (-(π / 2)) (π / 2) := fun hx =>
    abs_le.1 (hx.trans (by linarith [pi_gt_three]))
  simp only [facePath, Prod.mk.injEq, neg_inj] at h
  have e1 := hsin (hI hv1) (hI hw1) (mul_left_cancel₀ r0.ne' h.1)
  have e2 := hsin (hI hv2) (hI hw2) (mul_left_cancel₀ s0.ne' h.2)
  simp only [anglePath] at e1 e2
  set φ := (1 - μ) * -arctan (4 * v.1) + μ * -(4 * v.1) with hφ
  set φ' := (1 - μ) * -arctan (4 * w.1) + μ * -(4 * w.1) with hφ'
  set ψ := (1 - μ) * arctan v.2 + μ * v.2 with hψ
  set ψ' := (1 - μ) * arctan w.2 + μ * w.2 with hψ'
  set g := (1 - μ) * loopLag a ψ + μ * (lagSlope a * ψ) with hg
  set g' := (1 - μ) * loopLag a ψ' + μ * (lagSlope a * ψ') with hg'
  have hn2 : (n : ℝ) * n = 1 := by rcases hn with rfl | rfl <;> norm_num
  have key : φ = φ' ∧ ψ = ψ' := by
    rcases circle_cases ha with h' | h' | h'
    · rw [loopBends_box h'] at e1 e2
      have hp : ψ = ψ' := by linear_combination e2 - (n : ℝ) * e1 + (g' - g) * hn2
      exact ⟨by rw [hg, hg', hp] at e1; linarith, hp⟩
    · obtain ⟨-, eb, el, es⟩ := loopParts_right 0 h'
      have h0 : g = 0 ∧ g' = 0 := by simp [hg, hg', el, es]
      rw [eb, h0.1, h0.2] at e1 e2
      have hp : φ = φ' := by linarith
      rw [hp] at e2
      exact ⟨hp, by linarith⟩
    · obtain ⟨-, eb, el, es⟩ := loopParts_left 0 h'
      have hlt : ∀ {x : ℝ}, |x| ≤ 1 / 64 → |x| < π / 2 := fun hx => by linarith [pi_gt_three]
      have h0 : g = ψ ∧ g' = ψ' := by
        constructor
        · rw [hg, el ψ (hlt hvψ), es]; ring
        · rw [hg', el ψ' (hlt hwψ), es]; ring
      rw [eb, h0.1, h0.2] at e1 e2
      have hp : φ = φ' := by linear_combination (n : ℝ) * e2 - (φ - φ') * hn2
      rw [hp] at e1
      exact ⟨hp, by linear_combination (-(n : ℝ)) * e1 - (ψ - ψ') * hn2⟩
  have hm1 := strictMono_mix (f := fun x => arctan (4 * x)) (g := fun x => 4 * x) (s := univ) hμ
    ((arctan_strictMono.comp (strictMono_mul_left_of_pos four_pos)).strictMonoOn _)
    ((strictMono_mul_left_of_pos four_pos).strictMonoOn _)
  have hm2 := strictMono_mix (s := univ) hμ (arctan_strictMono.strictMonoOn _)
    (strictMono_id.strictMonoOn _)
  exact Prod.ext (hm1.injOn (mem_univ _) (mem_univ _)
      (show (1 - μ) * arctan (4 * v.1) + μ * (4 * v.1) =
        (1 - μ) * arctan (4 * w.1) + μ * (4 * w.1) by
        linear_combination -key.1))
    (hm2.injOn (mem_univ _) (mem_univ _) key.2)

theorem facePath_one (n : ℤ) (a : ℝ) (v : ℝ × ℝ) :
    facePath n 1 a v =
      ((loopRadii (1 / 4) a).1 * (4 * (loopBends a).1 * v.1 + n * lagSlope a * v.2),
        (loopRadii (1 / 4) a).2 * (-(4 * n * (loopBends a).2 * v.1) + (1 - lagSlope a) * v.2)) := by
  simp only [facePath, anglePath, sinPath, sub_self, zero_mul, zero_add, one_mul, Prod.mk.injEq]
  constructor <;> ring

/-- The linear part and the frame of the socket are joined by injective linear maps. -/
theorem injective_linearPath (hn : n = 1 ∨ n = -1) (ha : a ∈ Icc (-π) π) {t θ : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) (π / 2)) :
    Injective fun v : ℝ × ℝ => (1 - t) • facePath n 1 a v + t • loopTwist n θ v := by
  have hn2 : (n : ℝ) * n = 1 := by rcases hn with rfl | rfl <;> norm_num
  obtain ⟨⟨r0, -⟩, ⟨s0, -⟩⟩ := loopRadii_mem ha
  obtain ⟨b1, b2⟩ := loopBends_mem ha
  obtain ⟨-, m1⟩ := abs_loopLag_le (ψ := 0) ha (by norm_num)
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hd : 1 = (loopBends a).1 * (1 - lagSlope a) + (loopBends a).2 * lagSlope a := by
    rcases circle_cases ha with h' | h' | h'
    · rw [loopBends_box h']; ring
    · obtain ⟨-, eb, -, es⟩ := loopParts_right 0 h'
      rw [eb, es]; ring
    · obtain ⟨-, eb, -, es⟩ := loopParts_left 0 h'
      rw [eb, es]; ring
  set r := (loopRadii (1 / 4) a).1
  set q := (loopRadii (1 / 4) a).2
  set B := (loopBends a).1
  set B' := (loopBends a).2
  set m := lagSlope a
  set A11 := (1 - t) * (4 * r * B) + t * sin θ with h11
  set A12 := (1 - t) * (r * n * m) + t * (n * cos θ) with h12
  set A21 := (1 - t) * -(4 * q * n * B') + t * -(n * cos θ) with h21
  set A22 := (1 - t) * (q * (1 - m)) + t * sin θ with h22
  have hdet : 0 < A11 * A22 - A12 * A21 := by
    have e : A11 * A22 - A12 * A21 = (1 - t) ^ 2 * (4 * r * q) + t ^ 2 +
        (1 - t) * t * (sin θ * (4 * r * B + q * (1 - m)) + cos θ * (r * m + 4 * q * B')) := by
      simp only [h11, h12, h21, h22]
      linear_combination ((1 - t) ^ 2 * (4 * r * q)) * (-hd) +
        t ^ 2 * sin_sq_add_cos_sq θ +
        ((1 - t) ^ 2 * (4 * r * q * m * B') + t * (1 - t) * cos θ * (r * m + 4 * q * B') +
          t ^ 2 * cos θ ^ 2) * hn2
    rw [e]
    have hmix : 0 ≤ (1 - t) * t *
        (sin θ * (4 * r * B + q * (1 - m)) + cos θ * (r * m + 4 * q * B')) := by
      have := mul_nonneg r0.le b1.1
      have := mul_nonneg s0.le (sub_nonneg.2 m1.2)
      have := mul_nonneg r0.le m1.1
      have := mul_nonneg s0.le b2.1
      exact mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) ht.1)
        (add_nonneg (mul_nonneg hs (by linarith)) (mul_nonneg hc (by linarith)))
    rcases ht.1.eq_or_lt with rfl | htp
    · nlinarith [mul_pos r0 s0]
    · nlinarith [pow_pos htp 2, mul_nonneg (sq_nonneg (1 - t)) (mul_pos r0 s0).le]
  intro v w h
  simp only [facePath_one, loopTwist, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.mk.injEq] at h
  have e1 : A11 * (v.1 - w.1) + A12 * (v.2 - w.2) = 0 := by
    simp only [h11, h12]; linear_combination h.1
  have e2 : A21 * (v.1 - w.1) + A22 * (v.2 - w.2) = 0 := by
    simp only [h21, h22]; linear_combination h.2
  have u1 : (A11 * A22 - A12 * A21) * (v.1 - w.1) = 0 := by
    linear_combination A22 * e1 - A12 * e2
  have u2 : (A11 * A22 - A12 * A21) * (v.2 - w.2) = 0 := by
    linear_combination A11 * e2 - A21 * e1
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 u1).resolve_left hdet.ne'))
    (sub_eq_zero.1 ((mul_eq_zero.1 u2).resolve_left hdet.ne'))

theorem facePath_neg_pi (hn : n = 1 ∨ n = -1) (hμ : μ ∈ Icc (0 : ℝ) 1) (hv : ‖v‖ ≤ 1 / 64) :
    facePath n μ (-π) v = ((n : ℝ) * (facePath n μ π v).2, -((n : ℝ) * (facePath n μ π v).1)) := by
  have hπ : π ∈ Icc (arctan 4) π :=
    ⟨by linarith [pi_sub_arctan_four_pos], le_rfl⟩
  have hπ' : -π ∈ Icc (-π) (-arctan 4) := ⟨le_rfl, by linarith [hπ.1]⟩
  obtain ⟨er, eb, el, es⟩ := loopParts_right (1 / 4) hπ
  obtain ⟨er', eb', el', es'⟩ := loopParts_left (1 / 4) hπ'
  have hψ := (abs_anglePath_le (a := π) hn hμ ⟨by linarith [pi_pos], le_rfl⟩ hv).1
  have hr0 : rightLevel π = 0 := by simp [rightLevel]
  have hl0 : leftLevel (-π) = 0 := by simp [leftLevel]
  simp only [facePath, anglePath, er, eb, el, es, er', eb', es',
    el' _ (lt_of_le_of_lt hψ (by linarith [pi_gt_three])), hr0, hl0, zero_add,
    Port.smoothTransition_half]
  have hodd : ∀ x, sinPath μ (-x) = -sinPath μ x := fun x => by simp [sinPath]; ring
  rcases hn with rfl | rfl <;> push_cast <;> refine Prod.ext ?_ ?_ <;>
    simp only [one_mul, neg_mul, neg_neg] <;> simp only [← mul_neg, ← hodd] <;> ring_nf

/-- **The move of the fibres of the face onto the frames of the socket.** -/
theorem exists_fibreSweep (hn : n = 1 ∨ n = -1) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 64)
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc (-π) π)) (hθm : MapsTo θ (Icc (-π) π) (Icc 0 (π / 2)))
    (hθ1 : θ π = π / 2) (hθ0 : θ (-π) = 0) :
    ∃ G : ℝ → ℝ → ℂ → ℝ × ℝ,
      ContinuousOn (fun p : ℝ × ℝ × ℂ => G p.1 p.2.1 p.2.2)
        (Icc 0 1 ×ˢ (Icc (-π) π ×ˢ Metric.closedBall 0 1)) ∧
      (∀ a ∈ Icc (-π) π, ∀ b : ℂ,
        G 0 a b = faceFibre n (1 / 4) a (faceSquare n (loopPoint a) (κ • b))) ∧
      (∀ a b, G 1 a b = κ • loopTwist n (θ a) (b.im, b.re)) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (-π) π, InjOn (G μ a) (Metric.closedBall 0 1)) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (-π) π, G μ a 0 = 0) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (-π) π, ∀ b : ℂ, ‖b‖ ≤ 1 →
        |(G μ a b).1| ≤ 1 / 4 ∧ |(G μ a b).2| ≤ 1 / 4) ∧
      ∀ μ ∈ Icc (0 : ℝ) 1, ∀ b : ℂ, ‖b‖ ≤ 1 →
        G μ (-π) b = ((n : ℝ) * (G μ π b).2, -((n : ℝ) * (G μ π b).1)) := by
  obtain ⟨Q, hQc, hQ0, hQ1, hQi, hQn⟩ := exists_squarePath
  set S : ℝ → ℝ → ℂ → ℝ × ℝ := fun μ a b => Q μ (kinkShift n (loopPoint a)) (κ • b) with hS
  set G : ℝ → ℝ → ℂ → ℝ × ℝ := fun μ a b =>
    if μ ≤ 1 / 2 then facePath n (2 * μ) a (S (2 * μ) a b)
    else (2 - 2 * μ) • facePath n 1 a (κ * b.im, κ * b.re) +
      (2 * μ - 1) • loopTwist n (θ a) (κ * b.im, κ * b.re) with hG
  have hSn : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ a, ∀ b : ℂ, ‖b‖ ≤ 1 → ‖S μ a b‖ ≤ 1 / 64 :=
    fun μ hμ a b hb => (hQn μ _ _ hμ).trans (by
      rw [norm_smul, Real.norm_of_nonneg hκ.le]; nlinarith [norm_nonneg b])
  have hS1 : ∀ a (b : ℂ), S 1 a b = (κ * b.im, κ * b.re) := fun a b => by simp [hS, hQ1]
  have hd : ∀ a, |kinkShift n (loopPoint a)| ≤ 1 / 4 := fun a =>
    (abs_kinkShift_le hn (norm_loopPoint a).le).trans (by norm_num)
  have hlo : ∀ {μ : ℝ}, μ ∈ Icc (0 : ℝ) 1 → μ ≤ 1 / 2 → 2 * μ ∈ Icc (0 : ℝ) 1 := fun hμ h =>
    ⟨by linarith [hμ.1], by linarith⟩
  have hhi : ∀ {μ : ℝ}, μ ∈ Icc (0 : ℝ) 1 → ¬μ ≤ 1 / 2 → 2 * μ - 1 ∈ Icc (0 : ℝ) 1 := fun hμ h =>
    ⟨by linarith, by linarith [hμ.2]⟩
  have hlin : ∀ {μ : ℝ} (a : ℝ) (v : ℝ × ℝ),
      (2 - 2 * μ) • facePath n 1 a v + (2 * μ - 1) • loopTwist n (θ a) v =
        (1 - (2 * μ - 1)) • facePath n 1 a v + (2 * μ - 1) • loopTwist n (θ a) v := fun a v => by
    congr 2; ring
  refine ⟨G, ?_, fun a _ b => ?_, fun a b => ?_, fun μ hμ a ha => ?_, fun μ hμ a ha => ?_,
    fun μ hμ a ha b hb => ?_, fun μ hμ b hb => ?_⟩
  · have hlp : Continuous fun p : ℝ × ℝ × ℂ => kinkShift n (loopPoint p.2.1) := by
      have : Continuous fun a : ℝ => kinkShift n (loopPoint a) :=
        continuous_const.mul (continuous_slabTilt.comp (by unfold loopPoint; fun_prop))
      exact this.comp continuous_snd.fst
    have hface : ∀ {V : ℝ × ℝ × ℂ → ℝ × ℝ} {M : ℝ × ℝ × ℂ → ℝ} {D : Set (ℝ × ℝ × ℂ)},
        Continuous V → Continuous M →
        (∀ p ∈ D, p.2.1 ∈ Icc (-π) π ∧ M p ∈ Icc (0 : ℝ) 1 ∧ ‖V p‖ ≤ 1 / 64) →
        ContinuousOn (fun p => facePath n (M p) p.2.1 (V p)) D := by
      intro V M D hV hM hD
      have hφ : Continuous fun p => (1 - M p) * -arctan (4 * (V p).1) + M p * -(4 * (V p).1) := by
        fun_prop
      set ψ : ℝ × ℝ × ℂ → ℝ := fun p => (1 - M p) * arctan (V p).2 + M p * (V p).2
      have hψ : Continuous ψ := by fun_prop
      have hP := continuousOn_loopParts.comp (f := fun p : ℝ × ℝ × ℂ => (p.2.1, ψ p))
        (continuous_snd.fst.prodMk hψ).continuousOn fun p hp => by
          obtain ⟨h1, h2, h3⟩ := hD p hp
          refine ⟨h1, abs_le.1 ?_⟩
          exact (abs_anglePath_le (n := n) hn h2 h1 h3).1.trans (by norm_num)
      have hR := continuous_fst.comp_continuousOn hP
      have hB := continuous_snd.fst.comp_continuousOn hP
      have hg : ContinuousOn (fun p => (1 - M p) * loopLag p.2.1 (ψ p) +
          M p * (lagSlope p.2.1 * ψ p)) D :=
        ((continuous_const.sub hM).continuousOn.mul
          (continuous_snd.snd.fst.comp_continuousOn hP)).add
          (hM.continuousOn.mul ((continuous_snd.snd.snd.comp_continuousOn hP).mul
            hψ.continuousOn))
      have hA1 : ContinuousOn (fun p => (anglePath n (M p) p.2.1 (V p)).1) D :=
        ((continuous_fst.comp_continuousOn hB).mul hφ.continuousOn).sub
          (continuousOn_const.mul hg)
      have hA2 : ContinuousOn (fun p => (anglePath n (M p) p.2.1 (V p)).2) D :=
        (((continuousOn_const.mul (continuous_snd.comp_continuousOn hB)).mul
          hφ.continuousOn).add hψ.continuousOn).sub hg
      have hsp : ∀ {A : ℝ × ℝ × ℂ → ℝ}, ContinuousOn A D →
          ContinuousOn (fun p => sinPath (M p) (A p)) D := fun hA =>
        ((continuous_const.sub hM).continuousOn.mul (continuous_sin.comp_continuousOn hA)).add
          (hM.continuousOn.mul hA)
      exact ((continuous_fst.comp_continuousOn hR).mul (hsp hA1)).neg.prodMk
        ((continuous_snd.comp_continuousOn hR).mul (hsp hA2))
    have hSc : Continuous fun p : ℝ × ℝ × ℂ => S (2 * p.1) p.2.1 p.2.2 :=
      hQc.comp ((continuous_const.mul continuous_fst).prodMk
        (hlp.prodMk (continuous_snd.snd.const_smul κ)))
    set D : Set (ℝ × ℝ × ℂ) := Icc 0 1 ×ˢ (Icc (-π) π ×ˢ Metric.closedBall 0 1)
    have hsplit : D = (D ∩ {p | p.1 ≤ 1 / 2}) ∪ (D ∩ {p | 1 / 2 ≤ p.1}) := by
      rw [← inter_union_distrib_left]
      exact (inter_eq_left.2 fun p _ => le_total p.1 (1 / 2)).symm
    have hD : IsClosed D := isClosed_Icc.prod (isClosed_Icc.prod Metric.isClosed_closedBall)
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hD.inter (isClosed_le continuous_fst continuous_const))
      (hD.inter (isClosed_le continuous_const continuous_fst))
    · refine (hface (M := fun p => 2 * p.1) hSc ((continuous_const (y := (2 : ℝ))).mul
        continuous_fst) fun p hp => ?_).congr fun p hp => ?_
      · exact ⟨hp.1.2.1, hlo hp.1.1 hp.2,
          hSn _ (hlo hp.1.1 hp.2) _ _ (mem_closedBall_zero_iff.1 hp.1.2.2)⟩
      · simp only [hG, if_pos (show p.1 ≤ 1 / 2 from hp.2)]
    · have hV : Continuous fun p : ℝ × ℝ × ℂ => (κ * p.2.2.im, κ * p.2.2.re) := by fun_prop
      have hT : ContinuousOn (fun p : ℝ × ℝ × ℂ => loopTwist n (θ p.2.1) (κ * p.2.2.im,
          κ * p.2.2.re)) (D ∩ {p | 1 / 2 ≤ p.1}) := by
        have hθ' : ContinuousOn (fun p : ℝ × ℝ × ℂ => θ p.2.1) (D ∩ {p | 1 / 2 ≤ p.1}) :=
          hθ.comp continuous_snd.fst.continuousOn fun p hp => hp.1.2.1
        have hs := continuous_sin.comp_continuousOn hθ'
        have hc := continuous_cos.comp_continuousOn hθ'
        have h1 : ContinuousOn (fun p : ℝ × ℝ × ℂ => κ * p.2.2.im) (D ∩ {p | 1 / 2 ≤ p.1}) := by
          fun_prop
        have h2 : ContinuousOn (fun p : ℝ × ℝ × ℂ => κ * p.2.2.re) (D ∩ {p | 1 / 2 ≤ p.1}) := by
          fun_prop
        exact ((hs.mul h1).add ((continuousOn_const.mul hc).mul h2)).prodMk
          (((continuousOn_const.mul hc).mul h1).neg.add (hs.mul h2))
      have hL := hface (D := D ∩ {p : ℝ × ℝ × ℂ | 1 / 2 ≤ p.1}) hV
        (continuous_const (y := (1 : ℝ))) fun p hp => ⟨hp.1.2.1, ⟨zero_le_one, le_rfl⟩,
          hS1 p.2.1 p.2.2 ▸ hSn 1 ⟨zero_le_one, le_rfl⟩ _ _ (mem_closedBall_zero_iff.1 hp.1.2.2)⟩
      refine (((Continuous.continuousOn (f := fun p : ℝ × ℝ × ℂ => 2 - 2 * p.1) (by fun_prop)).smul
        hL).add ((Continuous.continuousOn (f := fun p : ℝ × ℝ × ℂ => 2 * p.1 - 1)
          (by fun_prop)).smul hT)).congr fun p hp => ?_
      rcases (show 1 / 2 ≤ p.1 from hp.2).eq_or_lt with e | e
      · simp only [hG, ← e, le_refl, if_true, Pi.add_apply, Pi.smul_apply']
        norm_num [hS1]
      · simp only [hG, if_neg (not_le.2 e), Pi.add_apply, Pi.smul_apply']
  · simp only [hG, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_zero, facePath_zero]
    simp [hS, hQ0, faceSquare]
  · simp only [hG, if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num)]
    norm_num [loopTwist]
    constructor <;> ring
  · intro b hb b' hb' h
    rw [mem_closedBall_zero_iff] at hb hb'
    by_cases hh : μ ≤ 1 / 2
    · simp only [hG, if_pos hh] at h
      have := injOn_facePath hn (hlo hμ hh) ha
        (mem_closedBall_zero_iff.2 (hSn _ (hlo hμ hh) a b hb))
        (mem_closedBall_zero_iff.2 (hSn _ (hlo hμ hh) a b' hb')) h
      exact smul_right_injective ℂ hκ.ne' (hQi _ _ (hlo hμ hh) (hd a) this)
    · simp only [hG, if_neg hh, hlin] at h
      have := injective_linearPath hn ha (hhi hμ hh) (hθm ha) h
      obtain ⟨e1, e2⟩ := Prod.mk.inj this
      exact Complex.ext (mul_left_cancel₀ hκ.ne' e2) (mul_left_cancel₀ hκ.ne' e1)
  · by_cases hh : μ ≤ 1 / 2
    · have h0 : S (2 * μ) a 0 = 0 := norm_le_zero_iff.1
        ((hQn _ _ _ (hlo hμ hh)).trans (by simp))
      have hl : loopLag a 0 = 0 := by simpa using (abs_loopLag_le (ψ := 0) ha (by norm_num)).1
      simp only [hG, if_pos hh, h0]
      simp [facePath, anglePath, sinPath, hl]
    · simp only [hG, if_neg hh]
      simp [facePath_one, loopTwist]
  · by_cases hh : μ ≤ 1 / 2
    · obtain ⟨h1, h2⟩ := abs_facePath_le hn (hlo hμ hh) ha (hSn _ (hlo hμ hh) a b hb)
      simp only [hG, if_pos hh]
      exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩
    · have hv : ‖((κ * b.im, κ * b.re) : ℝ × ℝ)‖ ≤ 1 / 64 :=
        hS1 a b ▸ hSn 1 ⟨zero_le_one, le_rfl⟩ a b hb
      obtain ⟨h1, h2⟩ := abs_facePath_le hn ⟨zero_le_one, le_rfl⟩ ha hv
      have hT : |(loopTwist n (θ a) (κ * b.im, κ * b.re)).1| ≤ 1 / 4 ∧
          |(loopTwist n (θ a) (κ * b.im, κ * b.re)).2| ≤ 1 / 4 := by
        have u1 : |κ * b.im| ≤ 1 / 64 := (norm_fst_le ((κ * b.im, κ * b.re) : ℝ × ℝ)).trans hv
        have u2 : |κ * b.re| ≤ 1 / 64 := (norm_snd_le ((κ * b.im, κ * b.re) : ℝ × ℝ)).trans hv
        obtain ⟨s1, s2⟩ := abs_le.1 (abs_sin_le_one (θ a))
        obtain ⟨c1, c2⟩ := abs_le.1 (abs_cos_le_one (θ a))
        obtain ⟨x1, x2⟩ := abs_le.1 u1
        obtain ⟨y1, y2⟩ := abs_le.1 u2
        simp only [loopTwist]
        rcases hn with rfl | rfl <;> push_cast <;>
          refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith
      simp only [hG, if_neg hh, hlin]
      exact ⟨abs_mix_le (hhi hμ hh) (h1.trans (by norm_num)) hT.1,
        abs_mix_le (hhi hμ hh) (h2.trans (by norm_num)) hT.2⟩
  · have hn2 : (n : ℝ) * n = 1 := by rcases hn with rfl | rfl <;> norm_num
    have hc : loopPoint (-π) = loopPoint π := by
      simp [loopPoint, Complex.exp_neg, Complex.exp_pi_mul_I]
    by_cases hh : μ ≤ 1 / 2
    · simp only [hG, if_pos hh, hS, hc]
      exact facePath_neg_pi hn (hlo hμ hh) (hSn _ (hlo hμ hh) π b hb)
    · have hv : ‖((κ * b.im, κ * b.re) : ℝ × ℝ)‖ ≤ 1 / 64 :=
        hS1 π b ▸ hSn 1 ⟨zero_le_one, le_rfl⟩ π b hb
      simp only [hG, if_neg hh, facePath_neg_pi hn ⟨zero_le_one, le_rfl⟩ hv, hθ0, hθ1, loopTwist,
        sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, Prod.smul_mk, Prod.mk_add_mk,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.mk.injEq]
      constructor <;> ring

end

end CapModel

end DiscEmbedding
