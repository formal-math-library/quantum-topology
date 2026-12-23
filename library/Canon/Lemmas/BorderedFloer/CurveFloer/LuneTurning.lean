/-
Turning of arcs over the axis and of cross cuts of the model bigon.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneAngle
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Turning of arcs and cross cuts

The angle of the secants of an embedded arc is continuous on the triangle of pairs of parameters.
It gives, with no use of the Jordan curve theorem, the half turns of an arc with both ends on the
axis and the half turns of a cross cut of the model bigon with both ends on its upper side. The
same device on a square shows that two cross cuts with interleaved ends meet.

## Main definitions

* `BorderedFloer.CurveFloer.upperPoint`: the point of the upper side over a number.
* `BorderedFloer.CurveFloer.sideDirection`: the direction of the upper side over a number.

## Main results

* `BorderedFloer.CurveFloer.halfTurns_sub_of_arc`: an arc over or under the axis makes a half turn.
* `BorderedFloer.CurveFloer.halfTurns_sub_of_crossCut`: the half turns of a cross cut.
* `BorderedFloer.CurveFloer.exists_mem_crossCuts`: interleaved cross cuts meet.
-/

open Real Set MeasureTheory

noncomputable section

namespace BorderedFloer.CurveFloer

/-! ### The model bigon -/

/-- The point of the upper side of the model bigon over `u`. -/
def upperPoint (u : ℝ) : ℝ × ℝ :=
  (u, lensHeight u)

/-- The direction in which the upper side of the model bigon runs over `u`. -/
def sideDirection (u : ℝ) : ℝ × ℝ :=
  (1, -u)

/-- The model bigon lies under each tangent line of its upper side. -/
theorem cross_sideDirection_le {z : ℝ × ℝ} (hz : z ∈ lens) (u : ℝ) :
    cross (sideDirection u) (z - upperPoint u) ≤ -((z.1 - u) ^ 2 / 2) := by
  have h : z.2 ≤ lensHeight z.1 := (abs_le.1 hz).2
  simp only [cross, sideDirection, upperPoint, lensHeight, Prod.fst_sub, Prod.snd_sub] at h ⊢
  linear_combination h

/-- A point of the model bigon other than the point of contact is strictly under a tangent line. -/
theorem cross_sideDirection_neg {z : ℝ × ℝ} (hz : z ∈ lens) {u : ℝ} (hne : z ≠ upperPoint u) :
    cross (sideDirection u) (z - upperPoint u) < 0 := by
  rcases eq_or_ne z.1 u with h1 | h1
  · have h : z.2 ≤ lensHeight z.1 := (abs_le.1 hz).2
    rcases h.lt_or_eq with h2 | h2
    · simp only [cross, sideDirection, upperPoint, Prod.fst_sub, Prod.snd_sub]
      rw [h1] at h2 ⊢
      linarith
    · exact absurd (Prod.ext h1 (by rw [h2, h1]; rfl)) hne
  · have := pow_pos (abs_pos.2 (sub_ne_zero.2 h1)) 2
    rw [sq_abs] at this
    linarith [cross_sideDirection_le hz u]

/-- The upper side lies in the model bigon. -/
theorem upperPoint_mem_lens {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : upperPoint u ∈ lens := by
  have : 0 ≤ lensHeight u := by
    simp only [lensHeight]
    nlinarith [hu.1, hu.2]
  exact (abs_of_nonneg this).le

/-- The model bigon is convex. -/
theorem convex_lens : Convex ℝ lens := by
  intro x hx y hy a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  obtain ⟨x1, x2⟩ := abs_le.1 (show |x.2| ≤ lensHeight x.1 from hx)
  obtain ⟨y1, y2⟩ := abs_le.1 (show |y.2| ≤ lensHeight y.1 from hy)
  simp only [lensHeight] at x1 x2 y1 y2
  have h : 0 ≤ a * (1 - a) * (x.1 - y.1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  show |(a • x + (1 - a) • y).2| ≤ lensHeight (a • x + (1 - a) • y).1
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    simp only [lensHeight, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;>
    nlinarith [mul_le_mul_of_nonneg_left x1 ha, mul_le_mul_of_nonneg_left x2 ha,
      mul_le_mul_of_nonneg_left y1 hb, mul_le_mul_of_nonneg_left y2 hb]

/-- The angle of the direction of the upper side is that of its slope. -/
theorem isAngle_sideDirection (u : ℝ) : IsAngle (arctan (-u)) (sideDirection u) :=
  isAngle_arctan (-u)

/-! ### Secants -/

/-- The secants of an embedded arc have a continuous angle on the triangle of parameters, which on
the diagonal is an angle of the velocity. -/
theorem exists_secant_angle {a b : ℝ} (hab : a ≤ b) {c c' : ℝ → ℝ × ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt c (c' t) (Icc a b) t)
    (hc : ContinuousOn c' (Icc a b)) (h0 : ∀ t ∈ Icc a b, c' t ≠ 0) (hinj : InjOn c (Icc a b)) :
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F {x | a ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ b} ∧
      (∀ t ∈ Icc a b, IsAngle (F (t, t)) (c' t)) ∧
      ∀ s t, a ≤ s → s < t → t ≤ b → IsAngle (F (s, t)) (c t - c s) := by
  set T : Set (ℝ × ℝ) := {x | a ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ b}
  set e : ℝ → ℝ × ℝ := IccExtend hab ((Icc a b).domRestrict c') with he_def
  have he : Continuous e := (continuousOn_iff_continuous_domRestrict.1 hc).Icc_extend'
  have hee : ∀ t ∈ Icc a b, e t = c' t := fun t ht => IccExtend_of_mem hab _ ht
  set S : ℝ × ℝ → ℝ × ℝ := fun x => ∫ r in (0 : ℝ)..1, e ((x.2 - x.1) * r + x.1)
  have hS : Continuous S :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  have hmul : ∀ s t, a ≤ s → s ≤ t → t ≤ b → (t - s) • S (s, t) = c t - c s := by
    intro s t hs hst ht
    show (t - s) • (∫ r in (0 : ℝ)..1, e ((t - s) * r + s)) = _
    rw [intervalIntegral.smul_integral_comp_mul_add, mul_zero, zero_add, mul_one, sub_add_cancel]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
      (fun x hx => (hd x ⟨hs.trans hx.1, hx.2.trans ht⟩).continuousWithinAt.mono
        (Icc_subset_Icc hs ht)) (fun x hx => ?_) (he.intervalIntegrable _ _)
    have hx' : x ∈ Ioo a b := ⟨hs.trans_lt hx.1, hx.2.trans_le ht⟩
    rw [hee x (Ioo_subset_Icc_self hx')]
    exact (hd x (Ioo_subset_Icc_self hx')).hasDerivAt (Icc_mem_nhds hx'.1 hx'.2)
  have hdiag : ∀ t ∈ Icc a b, S (t, t) = c' t := fun t ht => by simp [S, hee t ht]
  have hne : ∀ x ∈ T, S x ≠ 0 := by
    rintro ⟨s, t⟩ ⟨hs, hst, ht⟩ h
    simp only at hs hst ht
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact h0 s ⟨hs, ht⟩ ((hdiag s ⟨hs, ht⟩).symm.trans h)
    · refine hlt.ne' (hinj ⟨hs.trans hst, ht⟩ ⟨hs, hst.trans ht⟩ (sub_eq_zero.1 ?_))
      rw [← hmul s t hs hst ht, h, smul_zero]
  have hT : Convex ℝ T := by
    intro x hx y hy p q hp hq hpq
    have hq' : q = 1 - p := by linarith
    subst hq'
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      nlinarith [mul_le_mul_of_nonneg_left hx.1 hp, mul_le_mul_of_nonneg_left hy.1 hq,
        mul_le_mul_of_nonneg_left hx.2.1 hp, mul_le_mul_of_nonneg_left hy.2.1 hq,
        mul_le_mul_of_nonneg_left hx.2.2 hp, mul_le_mul_of_nonneg_left hy.2.2 hq]
  obtain ⟨F, hF, hFa⟩ := exists_angle hT ⟨(a, a), le_rfl, le_rfl, hab⟩ hS.continuousOn hne
  refine ⟨F, hF, fun t ht => hdiag t ht ▸ hFa (t, t) ⟨ht.1, le_rfl, ht.2⟩,
    fun s t hs hst ht => ?_⟩
  rw [← hmul s t hs hst.le ht]
  exact (hFa (s, t) ⟨hs, hst.le, ht⟩).smul (sub_pos.2 hst)

/-- Two angles of one vector have the same sine and the same cosine. -/
theorem IsAngle.sin_eq_and_cos_eq {θ φ : ℝ} {v : ℝ × ℝ} (h : IsAngle θ v) (h' : IsAngle φ v) :
    sin θ = sin φ ∧ cos θ = cos φ := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  simp only [Prod.mk.injEq] at h'
  have h2 : r = s := by
    have := Real.sin_sq_add_cos_sq θ
    have := Real.sin_sq_add_cos_sq φ
    have hsq : r ^ 2 = s ^ 2 := by
      linear_combination (r * cos θ + s * cos φ) * h'.1 + (r * sin θ + s * sin φ) * h'.2 -
        r ^ 2 * Real.sin_sq_add_cos_sq θ + s ^ 2 * Real.sin_sq_add_cos_sq φ
    exact (sq_eq_sq₀ hr.le hs.le).1 hsq
  subst h2
  exact ⟨mul_left_cancel₀ hr.ne' h'.2, mul_left_cancel₀ hr.ne' h'.1⟩

/-- The half turns of two angles of one field differ by a constant. -/
theorem halfTurns_sub_congr {S : Set ℝ} (hS : IsPreconnected S) {φ A B : ℝ → ℝ}
    (hφ : ContinuousOn φ S) (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (h : ∀ x ∈ S, sin (A x) = sin (B x) ∧ cos (A x) = cos (B x)) {x y : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (hsx : sin (φ x - A x) ≠ 0) (hsy : sin (φ y - A y) ≠ 0) :
    halfTurns (φ x - A x) - halfTurns (φ y - A y) =
      halfTurns (φ x - B x) - halfTurns (φ y - B y) := by
  have heq : ∀ z ∈ S, sin (φ z - B z) = sin (φ z - A z) := fun z hz => by
    rw [Real.sin_sub, Real.sin_sub, (h z hz).1, (h z hz).2]
  refine halfTurns_sub_eq hS (hφ.fun_sub hA) (hφ.fun_sub hB) (fun z hz hc => ?_) hx hy ?_ ?_
  · rw [show φ z - A z - (φ z - B z) = B z - A z by ring, Real.cos_sub, ← (h z hz).1,
      ← (h z hz).2] at hc
    nlinarith [Real.sin_sq_add_cos_sq (A z)]
  · rw [heq x hx]; exact mul_self_pos.2 hsx
  · rw [heq y hy]; exact mul_self_pos.2 hsy

/-- The half turns of an opposite angle off the axis. -/
theorem halfTurns_neg {θ : ℝ} (h : sin θ ≠ 0) : halfTurns (-θ) = -halfTurns θ - 1 := by
  obtain ⟨h1, h2⟩ := halfTurns_mem θ
  have hlt : (halfTurns θ : ℝ) * π < θ := h1.lt_of_ne fun he => h (by
    rw [← he, Real.sin_int_mul_pi])
  refine halfTurns_eq_iff.2 ⟨?_, ?_⟩ <;> push_cast <;> linarith

/-- The half turns of the difference of a vector that is not vertical and a slope: the vector
lies in the sector `m` of half turns shifted by a quarter turn. -/
theorem halfTurns_sub_slope {x φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) (hx : cos x ≠ 0)
    (hs : sin (x - φ) ≠ 0) :
    halfTurns (x - φ) = if (0 < cos x ↔ 0 < sin (x - φ)) then halfTurns (x + π / 2)
      else halfTurns (x + π / 2) - 1 := by
  set m := halfTurns (x + π / 2) with hm
  obtain ⟨h1, h2⟩ := halfTurns_mem (x + π / 2)
  rw [← hm] at h1 h2
  obtain ⟨h3, h4⟩ := halfTurns_mem (x - φ)
  have a1 : ((halfTurns (x - φ) : ℝ)) * π < ((m : ℝ) + 1) * π := by linarith [hφ.1]
  have a2 : ((m : ℝ) - 1) * π < ((halfTurns (x - φ) : ℝ) + 1) * π := by linarith [hφ.2]
  have b1 : halfTurns (x - φ) < m + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right a1 pi_pos.le
  have b2 : m - 1 < halfTurns (x - φ) + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right a2 pi_pos.le
  rcases lt_or_gt_of_ne hx with hc | hc <;> rcases lt_or_gt_of_ne hs with hs' | hs'
  all_goals
    simp only [hc, hc.not_gt, hs', hs'.not_gt, iff_true, true_iff, iff_false, false_iff,
      not_true_eq_false, not_false_eq_true, if_true, if_false]
  · have hmo : Odd m := odd_halfTurns (by rwa [Real.sin_add_pi_div_two])
    have := odd_halfTurns hs'
    rw [Int.odd_iff] at hmo this
    omega
  · have hmo : Odd m := odd_halfTurns (by rwa [Real.sin_add_pi_div_two])
    have := even_halfTurns hs'
    rw [Int.odd_iff] at hmo
    rw [Int.even_iff] at this
    omega
  · have hme : Even m := even_halfTurns (by rwa [Real.sin_add_pi_div_two])
    have := odd_halfTurns hs'
    rw [Int.even_iff] at hme
    rw [Int.odd_iff] at this
    omega
  · have hme : Even m := even_halfTurns (by rwa [Real.sin_add_pi_div_two])
    have := even_halfTurns hs'
    rw [Int.even_iff] at hme this
    omega

/-- An arc over the axis or under it with both ends on it makes one half turn: to the right
clockwise above and anticlockwise below. -/
theorem halfTurns_sub_of_arc {a b : ℝ} (hab : a < b) {ε : ℝ} {c c' : ℝ → ℝ × ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt c (c' t) (Icc a b) t)
    (hc : ContinuousOn c' (Icc a b)) (h0 : ∀ t ∈ Icc a b, c' t ≠ 0) (hinj : InjOn c (Icc a b))
    (ha : (c a).2 = 0) (hb : (c b).2 = 0) (hside : ∀ t ∈ Ioo a b, 0 < ε * (c t).2)
    (ha' : 0 < ε * (c' a).2) (hb' : ε * (c' b).2 < 0) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b)) (hθa : ∀ t ∈ Icc a b, IsAngle (θ t) (c' t)) :
    halfTurns (θ b) - halfTurns (θ a) =
      if (0 < ε ↔ (c a).1 < (c b).1) then -1 else 1 := by
  obtain ⟨F, hF, hFd, hFs⟩ := exists_secant_angle hab.le hd hc h0 hinj
  have hε : ε ≠ 0 := fun h => by simp [h] at ha'
  have hsign : ∀ {θ : ℝ} {v : ℝ × ℝ}, IsAngle θ v →
      (0 < ε * v.2 → 0 < ε * sin θ) ∧ (ε * v.2 < 0 → ε * sin θ < 0) := by
    intro θ v h
    obtain ⟨r, hr, rfl⟩ := h
    simp only [mul_left_comm ε r, mul_pos_iff_of_pos_left hr, mul_neg_iff, hr, hr.not_gt,
      true_and, false_and, or_false, imp_self, and_self]
  -- the edge of secants from the first end
  have e1 : ∀ t ∈ Ico a b, 0 < ε * sin (F (a, t)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact (hsign (hFd a ⟨le_rfl, hab.le⟩)).1 ha'
    · refine (hsign (hFs a t le_rfl hlt ht.2.le)).1 ?_
      rw [Prod.snd_sub, ha, sub_zero]
      exact hside t ⟨hlt, ht.2⟩
  have e2 : ∀ s ∈ Ioc a b, ε * sin (F (s, b)) < 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact (hsign (hFd s ⟨hab.le, le_rfl⟩)).2 hb'
    · refine (hsign (hFs s b hs.1.le hlt le_rfl)).2 ?_
      rw [Prod.snd_sub, hb, zero_sub, mul_neg, neg_lt_zero]
      exact hside s ⟨hs.1, hlt⟩
  have c1 : ContinuousOn (fun t => F (a, t)) (Icc a b) :=
    hF.comp (by fun_prop) fun t ht => ⟨le_rfl, ht.1, ht.2⟩
  have c2 : ContinuousOn (fun s => F (s, b)) (Icc a b) :=
    hF.comp (by fun_prop) fun s hs => ⟨hs.1, hs.2, le_rfl⟩
  -- the horizontal secant joining the ends closes both edges
  have key : ∀ (G : ℝ → ℝ) (S : Set ℝ) (n : ℤ) (p : ℝ), ContinuousWithinAt G S p →
      p ∈ closure S → (∀ t ∈ S, halfTurns (G t) = n) → (n : ℝ) * π ≤ G p ∧ G p ≤ (n + 1) * π := by
    intro G S n p hG hp hn
    exact isClosed_Icc.closure_subset_iff.2 (fun y hy => by
      obtain ⟨t, ht, rfl⟩ := hy
      exact ⟨(halfTurns_eq_iff.1 (hn t ht)).1, (halfTurns_eq_iff.1 (hn t ht)).2.le⟩)
      (hG.mem_closure_image hp)
  have k1 := key _ (Ico a b) (halfTurns (F (a, a))) b
    ((c1 b ⟨hab.le, le_rfl⟩).mono Ico_subset_Icc_self)
    (by rw [closure_Ico hab.ne]; exact ⟨hab.le, le_rfl⟩) fun t ht =>
      halfTurns_eq_of_isPreconnected isPreconnected_Ico (c1.mono Ico_subset_Icc_self)
        (fun z hz h => by simpa [h] using e1 z hz) ht ⟨le_rfl, hab⟩
  have k2 := key _ (Ioc a b) (halfTurns (F (b, b))) a
    ((c2 a ⟨le_rfl, hab.le⟩).mono Ioc_subset_Icc_self)
    (by rw [closure_Ioc hab.ne]; exact ⟨le_rfl, hab.le⟩) fun t ht =>
      halfTurns_eq_of_isPreconnected isPreconnected_Ioc (c2.mono Ioc_subset_Icc_self)
        (fun z hz h => by simpa [h] using e2 z hz) ht ⟨hab, le_rfl⟩
  have hab' := hFs a b le_rfl hab le_rfl
  obtain ⟨M, hM⟩ := Real.sin_eq_zero_iff.1
    (hab'.snd_eq_zero_iff.1 (by rw [Prod.snd_sub, ha, hb, sub_zero]))
  rw [← hM] at k1 k2
  set n0 := halfTurns (F (a, a)) with hn0
  set n1 := halfTurns (F (b, b)) with hn1
  have i1 : n0 ≤ M ∧ M ≤ n0 + 1 := by
    exact ⟨by exact_mod_cast le_of_mul_le_mul_right k1.1 pi_pos,
      by exact_mod_cast le_of_mul_le_mul_right k1.2 pi_pos⟩
  have i2 : n1 ≤ M ∧ M ≤ n1 + 1 := by
    exact ⟨by exact_mod_cast le_of_mul_le_mul_right k2.1 pi_pos,
      by exact_mod_cast le_of_mul_le_mul_right k2.2 pi_pos⟩
  have hcos : (c a).1 < (c b).1 ↔ Even M := by
    rw [← sub_pos (b := (c a).1), ← Prod.fst_sub, hab'.fst_pos_iff, ← hM, Real.cos_int_mul_pi]
    rcases Int.even_or_odd M with hM2 | hM2
    · simp [hM2.neg_one_zpow, hM2]
    · simp [hM2.neg_one_zpow, Int.not_even_iff_odd.2 hM2]
  -- the velocity angle turns as the diagonal does
  have hsa : sin (0 - θ a) ≠ 0 := by
    rw [zero_sub, Real.sin_neg, neg_ne_zero]
    exact fun h => by simpa [h] using (hsign (hθa a ⟨le_rfl, hab.le⟩)).1 ha'
  have hsb : sin (0 - θ b) ≠ 0 := by
    rw [zero_sub, Real.sin_neg, neg_ne_zero]
    exact fun h => by simpa [h] using (hsign (hθa b ⟨hab.le, le_rfl⟩)).2 hb'
  have hdiag := halfTurns_sub_congr isPreconnected_Icc continuousOn_const hθ
    (hF.comp (continuous_id.prodMk continuous_id).continuousOn fun t ht => ⟨ht.1, le_rfl, ht.2⟩)
    (fun t ht => (hθa t ht).sin_eq_and_cos_eq (hFd t ht))
    (⟨le_rfl, hab.le⟩ : a ∈ Icc a b) ⟨hab.le, le_rfl⟩ hsa hsb
  have sa : 0 < ε * sin (F (a, a)) := e1 a ⟨le_rfl, hab⟩
  have sb : ε * sin (F (b, b)) < 0 := e2 b ⟨hab, le_rfl⟩
  simp only [zero_sub, Real.sin_neg, ne_eq, neg_eq_zero, Function.comp_apply, id_eq] at hsa hsb hdiag
  rw [halfTurns_neg hsa, halfTurns_neg hsb, halfTurns_neg fun h => by simp [h] at sa,
    halfTurns_neg fun h => by simp [h] at sb] at hdiag
  rcases lt_or_gt_of_ne hε with he | he
  · have := Int.odd_iff.1 (hn0 ▸ odd_halfTurns (neg_of_mul_pos_right sa he.le))
    have := Int.even_iff.1 (hn1 ▸ even_halfTurns (pos_of_mul_neg_right sb he.le))
    simp only [he.not_gt, false_iff, hcos]
    split_ifs with h <;> rw [Int.even_iff] at h <;> omega
  · have := Int.even_iff.1 (hn0 ▸ even_halfTurns ((mul_pos_iff_of_pos_left he).1 sa))
    have := Int.odd_iff.1 (hn1 ▸ odd_halfTurns (neg_of_mul_neg_right sb he.le))
    simp only [he, true_iff, hcos]
    split_ifs with h <;> rw [Int.even_iff] at h <;> omega

/-- A cross cut of the model bigon with both ends on the upper side enters below it at the first
end, leaves at the second and, seen from the direction of the side, makes one half turn. -/
theorem halfTurns_sub_of_crossCut {a b u v : ℝ} (hab : a < b) (huv : u < v) {c c' : ℝ → ℝ × ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt c (c' t) (Icc a b) t)
    (hc : ContinuousOn c' (Icc a b)) (h0 : ∀ t ∈ Icc a b, c' t ≠ 0) (hinj : InjOn c (Icc a b))
    (hlens : ∀ t ∈ Icc a b, c t ∈ lens) (ha : c a = upperPoint u) (hb : c b = upperPoint v)
    (ha' : cross (sideDirection u) (c' a) ≠ 0) (hb' : cross (sideDirection v) (c' b) ≠ 0)
    {α : ℝ → ℝ} (hα : ContinuousOn α (Icc a b)) (hαa : ∀ t ∈ Icc a b, IsAngle (α t) (c' t)) :
    cross (sideDirection u) (c' a) < 0 ∧ 0 < cross (sideDirection v) (c' b) ∧
      halfTurns (arctan (-v) - α b) - halfTurns (arctan (-u) - α a) = -1 := by
  obtain ⟨F, hF, hFd, hFs⟩ := exists_secant_angle hab.le hd hc h0 hinj
  have c1 : ContinuousOn (fun t => F (a, t) - arctan (-u)) (Icc a b) :=
    (hF.comp (by fun_prop) fun t ht => ⟨le_rfl, ht.1, ht.2⟩).sub continuousOn_const
  have c2 : ContinuousOn (fun s => F (s, b) - arctan (-v)) (Icc a b) :=
    (hF.comp (by fun_prop) fun s hs => ⟨hs.1, hs.2, le_rfl⟩).sub continuousOn_const
  have e1 : ∀ t ∈ Ioc a b, sin (F (a, t) - arctan (-u)) < 0 := fun t ht => by
    refine ((isAngle_sideDirection u).cross_neg_iff (hFs a t le_rfl ht.1 ht.2)).1 ?_
    rw [ha]
    exact cross_sideDirection_neg (hlens t ⟨ht.1.le, ht.2⟩) fun h =>
      ht.1.ne (hinj ⟨le_rfl, hab.le⟩ ⟨ht.1.le, ht.2⟩ (ha.trans h.symm))
  have e2 : ∀ s ∈ Ico a b, 0 < sin (F (s, b) - arctan (-v)) := fun s hs => by
    refine ((isAngle_sideDirection v).cross_pos_iff (hFs s b hs.1 hs.2 le_rfl)).1 ?_
    have := cross_sideDirection_neg (hlens s ⟨hs.1, hs.2.le⟩) (u := v) fun h =>
      hs.2.ne (hinj ⟨hs.1, hs.2.le⟩ ⟨hab.le, le_rfl⟩ (h.trans hb.symm))
    simp only [hb, cross, Prod.fst_sub, Prod.snd_sub] at this ⊢
    linarith
  have n1 : ∀ t ∈ Icc a b, sin (F (a, t) - arctan (-u)) ≠ 0 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact fun h => ha' (((isAngle_sideDirection u).cross_eq_zero_iff (hFd a ht)).2 h)
    · exact (e1 t ⟨hlt, ht.2⟩).ne
  have n2 : ∀ s ∈ Icc a b, sin (F (s, b) - arctan (-v)) ≠ 0 := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact fun h => hb' (((isAngle_sideDirection v).cross_eq_zero_iff (hFd s hs)).2 h)
    · exact (e2 s ⟨hs.1, hlt⟩).ne'
  have q1 := halfTurns_eq_of_isPreconnected isPreconnected_Icc c1 n1
    (⟨le_rfl, hab.le⟩ : a ∈ Icc a b) ⟨hab.le, le_rfl⟩
  have q2 := halfTurns_eq_of_isPreconnected isPreconnected_Icc c2 n2
    (⟨le_rfl, hab.le⟩ : a ∈ Icc a b) ⟨hab.le, le_rfl⟩
  have sab := e1 b ⟨hab, le_rfl⟩
  have sab' := e2 a ⟨le_rfl, hab⟩
  have hγ : 0 < cos (F (a, b)) := (hFs a b le_rfl hab le_rfl).fst_pos_iff.1 (by
    rw [ha, hb]; simpa [upperPoint] using huv)
  have g1 := halfTurns_sub_slope (Real.arctan_mem_Ioo (-u)) hγ.ne' sab.ne
  have g2 := halfTurns_sub_slope (Real.arctan_mem_Ioo (-v)) hγ.ne' sab'.ne'
  rw [if_neg fun h => sab.not_gt (h.1 hγ)] at g1
  rw [if_pos ⟨fun _ => sab', fun _ => hγ⟩] at g2
  have na := n1 a ⟨le_rfl, hab.le⟩
  have nb := n2 b ⟨hab.le, le_rfl⟩
  have heven : Even (halfTurns (F (a, b) + π / 2)) :=
    even_halfTurns (by rwa [Real.sin_add_pi_div_two])
  have sa : sin (F (a, a) - arctan (-u)) < 0 := by
    rcases lt_or_gt_of_ne na with h | h
    · exact h
    · have := even_halfTurns h
      rw [q1, g1] at this
      rw [Int.even_iff] at this heven
      omega
  have sb : 0 < sin (F (b, b) - arctan (-v)) := by
    rcases lt_or_gt_of_ne nb with h | h
    · have := odd_halfTurns h
      rw [← q2, g2] at this
      exact absurd heven (Int.not_even_iff_odd.2 this)
    · exact h
  refine ⟨((isAngle_sideDirection u).cross_neg_iff (hFd a ⟨le_rfl, hab.le⟩)).2 sa,
    ((isAngle_sideDirection v).cross_pos_iff (hFd b ⟨hab.le, le_rfl⟩)).2 sb, ?_⟩
  have hclamp : ContinuousOn
      (fun t => arctan (-u) + (t - a) / (b - a) * (arctan (-v) - arctan (-u))) (Icc a b) := by
    fun_prop
  have hA : ∀ x ∈ Icc a b, sin (α x) = sin (F (x, x)) ∧ cos (α x) = cos (F (x, x)) :=
    fun x hx => (hαa x hx).sin_eq_and_cos_eq (hFd x hx)
  have sA : sin (arctan (-u) - α a) ≠ 0 := by
    rw [← neg_sub, Real.sin_neg, neg_ne_zero]
    exact fun h => ha' (((isAngle_sideDirection u).cross_eq_zero_iff (hαa a ⟨le_rfl, hab.le⟩)).2 h)
  have sB : sin (arctan (-v) - α b) ≠ 0 := by
    rw [← neg_sub, Real.sin_neg, neg_ne_zero]
    exact fun h => hb' (((isAngle_sideDirection v).cross_eq_zero_iff (hαa b ⟨hab.le, le_rfl⟩)).2 h)
  have hba : (b - a) / (b - a) = 1 := div_self (sub_pos.2 hab).ne'
  have := halfTurns_sub_congr isPreconnected_Icc hclamp hα
    (hF.comp (continuous_id.prodMk continuous_id).continuousOn fun t ht => ⟨ht.1, le_rfl, ht.2⟩) hA
    (⟨hab.le, le_rfl⟩ : b ∈ Icc a b) ⟨le_rfl, hab.le⟩ (by simpa [hba] using sB) (by simpa using sA)
  simp only [Function.comp_apply, id_eq, sub_self, zero_div, zero_mul, add_zero, hba, one_mul,
    add_sub_cancel] at this
  rw [this, ← neg_sub (F (b, b)), ← neg_sub (F (a, a)), halfTurns_neg nb, halfTurns_neg na, q1,
    ← q2, g1, g2]
  ring

/-- Two cross cuts of the model bigon whose ends on the upper side are interleaved meet. -/
theorem exists_mem_crossCuts {a b a' b' i j k l : ℝ} (hab : a ≤ b) (hab' : a' ≤ b') (hik : i < k)
    (hkj : k < j) (hjl : j < l) {c d : ℝ → ℝ × ℝ} (hc : ContinuousOn c (Icc a b))
    (hd : ContinuousOn d (Icc a' b')) (hcl : ∀ t ∈ Icc a b, c t ∈ lens)
    (hdl : ∀ t ∈ Icc a' b', d t ∈ lens) (ha : c a = upperPoint i) (hb : c b = upperPoint j)
    (ha' : d a' = upperPoint k) (hb' : d b' = upperPoint l) :
    ∃ s ∈ Icc a b, ∃ t ∈ Icc a' b', c s = d t := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  obtain ⟨F, hF, hFa⟩ := exists_angle ((convex_Icc a b).prod (convex_Icc a' b'))
    ⟨(a, a'), ⟨le_rfl, hab⟩, le_rfl, hab'⟩
    (v := fun x : ℝ × ℝ => d x.2 - c x.1)
    ((hd.comp continuous_snd.continuousOn fun x hx => hx.2).sub
      (hc.comp continuous_fst.continuousOn fun x hx => hx.1))
    fun x hx h => hne x.1 hx.1 x.2 hx.2 (sub_eq_zero.1 h).symm
  have hA : ∀ s ∈ Icc a b, ∀ t ∈ Icc a' b', IsAngle (F (s, t)) (d t - c s) :=
    fun s hs t ht => hFa (s, t) ⟨hs, ht⟩
  have ea : ∀ t ∈ Icc a' b', sin (F (a, t) - arctan (-i)) < 0 := fun t ht => by
    refine ((isAngle_sideDirection i).cross_neg_iff (hA a ⟨le_rfl, hab⟩ t ht)).1 ?_
    rw [ha]
    exact cross_sideDirection_neg (hdl t ht) fun h =>
      hne a ⟨le_rfl, hab⟩ t ht (ha.trans h.symm)
  have eb : ∀ t ∈ Icc a' b', sin (F (b, t) - arctan (-j)) < 0 := fun t ht => by
    refine ((isAngle_sideDirection j).cross_neg_iff (hA b ⟨hab, le_rfl⟩ t ht)).1 ?_
    rw [hb]
    exact cross_sideDirection_neg (hdl t ht) fun h =>
      hne b ⟨hab, le_rfl⟩ t ht (hb.trans h.symm)
  have ek : ∀ s ∈ Icc a b, 0 < sin (F (s, a') - arctan (-k)) := fun s hs => by
    refine ((isAngle_sideDirection k).cross_pos_iff (hA s hs a' ⟨le_rfl, hab'⟩)).1 ?_
    have := cross_sideDirection_neg (hcl s hs) (u := k) fun h =>
      hne s hs a' ⟨le_rfl, hab'⟩ (h.trans ha'.symm)
    simp only [ha', cross, Prod.fst_sub, Prod.snd_sub] at this ⊢
    linarith
  have el : ∀ s ∈ Icc a b, 0 < sin (F (s, b') - arctan (-l)) := fun s hs => by
    refine ((isAngle_sideDirection l).cross_pos_iff (hA s hs b' ⟨hab', le_rfl⟩)).1 ?_
    have := cross_sideDirection_neg (hcl s hs) (u := l) fun h =>
      hne s hs b' ⟨hab', le_rfl⟩ (h.trans hb'.symm)
    simp only [hb', cross, Prod.fst_sub, Prod.snd_sub] at this ⊢
    linarith
  have pa : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have pb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have pk : a' ∈ Icc a' b' := ⟨le_rfl, hab'⟩
  have pl : b' ∈ Icc a' b' := ⟨hab', le_rfl⟩
  have qa := halfTurns_eq_of_isPreconnected isPreconnected_Icc
    ((hF.comp (g := F) (f := fun t : ℝ => (a, t)) (by fun_prop) fun t ht => ⟨pa, ht⟩).sub
      continuousOn_const) (fun t ht => (ea t ht).ne) pk pl
  have qb := halfTurns_eq_of_isPreconnected isPreconnected_Icc
    ((hF.comp (g := F) (f := fun t : ℝ => (b, t)) (by fun_prop) fun t ht => ⟨pb, ht⟩).sub
      continuousOn_const) (fun t ht => (eb t ht).ne) pk pl
  have qk := halfTurns_eq_of_isPreconnected isPreconnected_Icc
    ((hF.comp (g := F) (f := fun s : ℝ => (s, a')) (by fun_prop) fun s hs => ⟨hs, pk⟩).sub
      continuousOn_const) (fun s hs => (ek s hs).ne') pa pb
  have ql := halfTurns_eq_of_isPreconnected isPreconnected_Icc
    ((hF.comp (g := F) (f := fun s : ℝ => (s, b')) (by fun_prop) fun s hs => ⟨hs, pl⟩).sub
      continuousOn_const) (fun s hs => (el s hs).ne') pa pb
  simp only [Pi.sub_apply, Function.comp_apply] at qa qb qk ql
  have cik : 0 < cos (F (a, a')) := (hA a pa a' pk).fst_pos_iff.1 (by
    rw [ha, ha']; simpa [upperPoint] using hik)
  have cil : 0 < cos (F (a, b')) := (hA a pa b' pl).fst_pos_iff.1 (by
    rw [ha, hb']; simpa [upperPoint] using hik.trans (hkj.trans hjl))
  have cjl : 0 < cos (F (b, b')) := (hA b pb b' pl).fst_pos_iff.1 (by
    rw [hb, hb']; simpa [upperPoint] using hjl)
  have cjk : cos (F (b, a')) < 0 := (hA b pb a' pk).fst_neg_iff.1 (by
    rw [hb, ha']; simpa [upperPoint] using hkj)
  have m := fun u : ℝ => Real.arctan_mem_Ioo (-u)
  rw [halfTurns_sub_slope (m i) cik.ne' (ea a' pk).ne,
    halfTurns_sub_slope (m i) cil.ne' (ea b' pl).ne,
    if_neg fun h => (ea a' pk).not_gt (h.1 cik), if_neg fun h => (ea b' pl).not_gt (h.1 cil)] at qa
  rw [halfTurns_sub_slope (m j) cjk.ne (eb a' pk).ne,
    halfTurns_sub_slope (m j) cjl.ne' (eb b' pl).ne,
    if_pos (iff_of_false cjk.not_gt (eb a' pk).not_gt),
    if_neg fun h => (eb b' pl).not_gt (h.1 cjl)] at qb
  rw [halfTurns_sub_slope (m k) cik.ne' (ek a pa).ne',
    halfTurns_sub_slope (m k) cjk.ne (ek b pb).ne',
    if_pos (iff_of_true cik (ek a pa)), if_neg fun h => cjk.not_gt (h.2 (ek b pb))] at qk
  rw [halfTurns_sub_slope (m l) cil.ne' (el a pa).ne',
    halfTurns_sub_slope (m l) cjl.ne' (el b pb).ne',
    if_pos (iff_of_true cil (el a pa)), if_pos (iff_of_true cjl (el b pb))] at ql
  omega

end BorderedFloer.CurveFloer

end
