/-
Pushing the thick domain of a sheet model into the thin one.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetModel

/-!
# Pushes of the planar domains

Scaling round the centre of a hole carries the part near the hole to its rim, and scaling of the
carrying ellipse carries the part outside it to the ellipse.  Both keep the thick domain on the
way.  Together they carry the thick domain, less the centres of the bores, into the part of the
ellipse off all four holes.

## Main definitions and results

* `FarFloer.HaydenSundberg.SheetData.holePush`, `FarFloer.HaydenSundberg.SheetData.outerPush`;
* `FarFloer.HaydenSundberg.SheetData.IsGood.holePush_spec`,
  `FarFloer.HaydenSundberg.SheetData.IsGood.outerPush_spec`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace FarFloer.HaydenSundberg

namespace SheetData

variable (S : SheetData)

/-- Scaling by `t` round the centre of a hole. -/
def holeScale (i : Fin 4) (t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  S.centre i + t • (v - S.centre i)

/-- Scaling by `t` of the carrying ellipse, over the line of middle heights. -/
def outerScale (t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (S.mid + t * (v.1 - S.mid),
    S.L (S.mid + t * (v.1 - S.mid)) +
      t * ((v.2 - S.L v.1) / S.B v.1) * S.B (S.mid + t * (v.1 - S.mid)))

/-- The push of the part near a hole to its rim, at the time `s`. -/
def holePush (i : Fin 4) (s : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  S.holeScale i (1 - s + s * max 1 (Real.sqrt (4 / S.holeQ i v))) v

/-- The push of the part outside the ellipse to it, at the time `s`. -/
def outerPush (s : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  S.outerScale (1 - s + s / Real.sqrt (max 1 (S.outerQ v))) v

/-- The distance from a centre after a scaling round it. -/
theorem holeQ_holeScale (i : Fin 4) (t : ℝ) (v : ℝ × ℝ) :
    S.holeQ i (S.holeScale i t v) = t ^ 2 * S.holeQ i v := by
  simp only [holeQ, holeScale, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul, add_sub_cancel_left]
  ring

/-- A scaling by one does nothing. -/
@[simp] theorem holeScale_one (i : Fin 4) (v : ℝ × ℝ) : S.holeScale i 1 v = v := by
  simp [holeScale]

/-- The distance from a centre is not negative. -/
theorem holeQ_nonneg (i : Fin 4) (v : ℝ × ℝ) : 0 ≤ S.holeQ i v :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The distance from the middle is not negative. -/
theorem outerQ_nonneg (v : ℝ × ℝ) : 0 ≤ S.outerQ v :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

variable {S}

namespace IsGood

variable (H : S.IsGood)

include H in
/-- The distance from the middle after a scaling of the ellipse. -/
theorem outerQ_outerScale (t : ℝ) (v : ℝ × ℝ) :
    S.outerQ (S.outerScale t v) = t ^ 2 * S.outerQ v := by
  have h₁ := H.len_pos.ne'
  have h₂ := (H.B_pos (S.mid + t * (v.1 - S.mid))).ne'
  simp only [outerQ, outerScale, add_sub_cancel_left]
  rw [mul_div_assoc, mul_div_cancel_right₀ _ h₂]
  ring

include H in
/-- A scaling of the ellipse by one does nothing. -/
theorem outerScale_one (v : ℝ × ℝ) : S.outerScale 1 v = v := by
  refine Prod.ext (by simp [outerScale]) ?_
  simp only [outerScale, one_mul, add_sub_cancel]
  rw [div_mul_cancel₀ _ (H.B_pos v.1).ne', add_sub_cancel]

include H in
/-- A scaling of the ellipse is continuous in its factor and its point. -/
theorem continuous_outerScale : Continuous fun z : ℝ × ℝ × ℝ => S.outerScale z.1 z.2 := by
  have hL := H.contDiff_L.continuous
  have hB := H.contDiff_B.continuous
  have hne : ∀ z : ℝ × ℝ × ℝ, S.B z.2.1 ≠ 0 := fun z => (H.B_pos _).ne'
  unfold outerScale
  fun_prop (disch := assumption)

include H in
/-- The holes are apart up to their rims. -/
theorem le_holeQ_of_le {i : Fin 4} {v : ℝ × ℝ} (h : S.holeQ i v ≤ 4) :
    S.outerQ v ≤ 1 ∧ ∀ j, j ≠ i → 4 ≤ S.holeQ j v := by
  have hl : Tendsto (fun t : ℝ => S.holeScale i t v) (𝓝[<] 1) (𝓝 v) := by
    have hc : Continuous fun t : ℝ => S.holeScale i t v := by unfold holeScale; fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, S.holeQ i (S.holeScale i t v) < 4 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [S.holeQ_holeScale]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t), pow_lt_one₀ ht.1.le ht.2 two_ne_zero]
  refine ⟨le_of_tendsto ((H.contDiff_outerQ.continuous.tendsto v).comp hl)
    (hev.mono fun t ht => H.inside i _ ht), fun j hj => ge_of_tendsto
      (((contDiff_holeQ j).continuous.tendsto v).comp hl)
      (hev.mono fun t ht => not_lt.1 fun hn => hj (H.apart _ _ _ hn ht))⟩

include H in
/-- Outside the ellipse all holes are passed. -/
theorem le_holeQ_of_outside {v : ℝ × ℝ} (h : 1 ≤ S.outerQ v) (j : Fin 4) : 4 ≤ S.holeQ j v := by
  have hl : Tendsto (fun t : ℝ => S.outerScale t v) (𝓝[>] 1) (𝓝 v) := by
    have hc : Continuous fun t : ℝ => S.outerScale t v :=
      H.continuous_outerScale.comp (continuous_id.prodMk continuous_const)
    simpa [H.outerScale_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (((contDiff_holeQ j).continuous.tendsto v).comp hl) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  refine not_lt.1 fun hn => ?_
  have := H.inside j _ hn
  rw [H.outerQ_outerScale] at this
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t), one_lt_pow₀ ht two_ne_zero]

include H in
/-- **The push of the part near a hole**: it moves nothing outside the hole, ends on its rim or
beyond, keeps the thick domain, and keeps away from the centres. -/
theorem holePush_spec (i : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v : ℝ × ℝ}
    (hv : 0 < S.holeQ i v) :
    (4 ≤ S.holeQ i v → S.holePush i s v = v) ∧
      S.holePush i 0 v = v ∧ 4 ≤ S.holeQ i (S.holePush i 1 v) ∧
      (S.outerQ v ≤ 1 → S.outerQ (S.holePush i s v) ≤ 1) ∧
      (∀ j, min (S.holeQ j v) 4 ≤ S.holeQ j (S.holePush i s v)) ∧
      S.colPlanar v ≤ S.colPlanar (S.holePush i s v) := by
  have hfix : 4 ≤ S.holeQ i v → ∀ r : ℝ, S.holePush i r v = v := fun h r => by
    rw [holePush, max_eq_left (Real.sqrt_le_one.2 ((div_le_one hv).2 h)), mul_one, sub_add_cancel,
      holeScale_one]
  refine ⟨fun h => hfix h s, by simp [holePush], ?_, ?_⟩
  · rcases le_or_gt 4 (S.holeQ i v) with h | h
    · rwa [hfix h]
    rw [holePush, holeQ_holeScale, sub_self, zero_add, one_mul,
      max_eq_right (Real.one_le_sqrt.2 ((one_le_div hv).2 h.le)), Real.sq_sqrt (by positivity),
      div_mul_cancel₀ _ hv.ne']
  rcases le_or_gt 4 (S.holeQ i v) with h | h
  · rw [hfix h]
    exact ⟨id, fun j => min_le_left _ _, le_rfl⟩
  have hm := Real.sqrt_nonneg (4 / S.holeQ i v)
  have h1 : 1 ≤ Real.sqrt (4 / S.holeQ i v) := Real.one_le_sqrt.2 ((one_le_div hv).2 h.le)
  set τ := 1 - s + s * max 1 (Real.sqrt (4 / S.holeQ i v)) with hτ
  rw [max_eq_right h1] at hτ
  have hτ1 : 1 ≤ τ := by
    rw [hτ]
    nlinarith [mul_nonneg hs.1 (sub_nonneg.2 h1)]
  have hτm : τ ≤ Real.sqrt (4 / S.holeQ i v) := by
    rw [hτ]
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h1)]
  have hwi : S.holeQ i v ≤ S.holeQ i (S.holePush i s v) ∧ S.holeQ i (S.holePush i s v) ≤ 4 := by
    rw [holePush, holeQ_holeScale]
    refine ⟨le_mul_of_one_le_left hv.le (one_le_pow₀ hτ1), ?_⟩
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hτm 2) hv.le
    rwa [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hv.ne'] at this
  obtain ⟨how, hjw⟩ := H.le_holeQ_of_le hwi.2
  obtain ⟨hov, -⟩ := H.le_holeQ_of_le h.le
  refine ⟨fun _ => how, fun j => ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    exacts [(min_le_left _ _).trans hwi.1, (min_le_right _ _).trans (hjw j hj)]
  · simp only [colPlanar, holed]
    rw [hump_eq_one (by norm_num) (hov.trans (by norm_num)),
      hump_eq_one (by norm_num) (how.trans (by norm_num))]
    refine sub_le_sub_left (Finset.sum_le_sum fun j _ => ?_) 1
    rcases eq_or_ne (Fin.castLE (by omega) j : Fin 4) i with hj | hj
    · rw [hj]
      exact hump_anti (by norm_num) hwi.1
    · rw [hump_eq_zero (by norm_num) ((by norm_num : (2 : ℝ) ≤ 4).trans (hjw _ hj))]
      exact hump_nonneg _ _ _

include H in
/-- **The push of the part outside the ellipse**: it moves nothing inside, ends in the ellipse,
keeps the thick domain, and keeps away from the centres. -/
theorem outerPush_spec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ) :
    (S.outerQ v ≤ 1 → S.outerPush s v = v) ∧
      S.outerPush 0 v = v ∧ S.outerQ (S.outerPush 1 v) ≤ 1 ∧
      (∀ j, min (S.holeQ j v) 4 ≤ S.holeQ j (S.outerPush s v)) ∧
      S.colPlanar v ≤ S.colPlanar (S.outerPush s v) := by
  have hfix : S.outerQ v ≤ 1 → ∀ r : ℝ, S.outerPush r v = v := fun h r => by
    rw [outerPush, max_eq_left h, Real.sqrt_one, div_one, sub_add_cancel, H.outerScale_one]
  refine ⟨fun h => hfix h s, by simp [outerPush, H.outerScale_one], ?_, ?_⟩
  · rcases le_or_gt (S.outerQ v) 1 with h | h
    · rwa [hfix h]
    have h0 : 0 < S.outerQ v := zero_lt_one.trans h
    rw [outerPush, H.outerQ_outerScale, sub_self, zero_add, max_eq_right h.le, div_pow, one_pow,
      Real.sq_sqrt h0.le, one_div, inv_mul_cancel₀ h0.ne']
  rcases le_or_gt (S.outerQ v) 1 with h | h
  · rw [hfix h]
    exact ⟨fun j => min_le_left _ _, le_rfl⟩
  have h0 : 0 < Real.sqrt (S.outerQ v) := Real.sqrt_pos.2 (zero_lt_one.trans h)
  have h1 : 1 / Real.sqrt (S.outerQ v) ≤ 1 :=
    (div_le_one h0).2 (Real.one_le_sqrt.2 h.le)
  set τ := 1 - s + s / Real.sqrt (max 1 (S.outerQ v)) with hτ
  rw [max_eq_right h.le, div_eq_mul_one_div s] at hτ
  have hτ1 : τ ≤ 1 := by
    rw [hτ]
    nlinarith [mul_nonneg hs.1 (sub_nonneg.2 h1)]
  have hτm : 1 / Real.sqrt (S.outerQ v) ≤ τ := by
    rw [hτ]
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h1)]
  have hw : S.outerQ (S.outerPush s v) ≤ S.outerQ v ∧ 1 ≤ S.outerQ (S.outerPush s v) := by
    rw [outerPush, H.outerQ_outerScale]
    have hpos : (0 : ℝ) ≤ 1 / Real.sqrt (S.outerQ v) := by positivity
    refine ⟨mul_le_of_le_one_left (S.outerQ_nonneg v) (pow_le_one₀ (hpos.trans hτm) hτ1), ?_⟩
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hτm 2) (S.outerQ_nonneg v)
    rwa [div_pow, one_pow, Real.sq_sqrt (S.outerQ_nonneg v), one_div,
      inv_mul_cancel₀ (zero_lt_one.trans h).ne'] at this
  have hjw := fun j => H.le_holeQ_of_outside hw.2 j
  refine ⟨fun j => (min_le_right _ _).trans (hjw j), ?_⟩
  simp only [colPlanar, holed]
  rw [Finset.sum_eq_zero (f := fun j : Fin 2 =>
      hump 1 2 (S.holeQ (Fin.castLE (by omega) j) (S.outerPush s v))) fun j _ =>
    hump_eq_zero (by norm_num) ((by norm_num : (2 : ℝ) ≤ 4).trans (hjw _)), sub_zero]
  have := Finset.sum_nonneg (s := Finset.univ) fun (j : Fin 2) _ =>
    hump_nonneg 1 2 (S.holeQ (Fin.castLE (by omega) j) v)
  linarith [hump_anti (show (3 : ℝ) < 4 by norm_num) hw.1]

include H in
/-- The push of the part outside the ellipse is continuous. -/
theorem continuous_outerPush : Continuous fun z : ℝ × ℝ × ℝ => S.outerPush z.1 z.2 := by
  have hQ := H.contDiff_outerQ.continuous
  have hne : ∀ z : ℝ × ℝ × ℝ, Real.sqrt (max 1 (S.outerQ z.2)) ≠ 0 := fun z =>
    (Real.sqrt_pos.2 (zero_lt_one.trans_le (le_max_left _ _))).ne'
  refine H.continuous_outerScale.comp (Continuous.prodMk ?_ continuous_snd)
  fun_prop (disch := assumption)

end IsGood

/-- The push of the part near a hole is continuous off the centre. -/
theorem continuousOn_holePush (i : Fin 4) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ => S.holePush i z.1 z.2) {z | 0 < S.holeQ i z.2} := by
  have hQ : Continuous fun z : ℝ × ℝ × ℝ => S.holeQ i z.2 :=
    (IsGood.contDiff_holeQ i).continuous.comp continuous_snd
  have hd : ContinuousOn (fun z : ℝ × ℝ × ℝ => Real.sqrt (4 / S.holeQ i z.2))
      {z | 0 < S.holeQ i z.2} :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.div hQ.continuousOn fun z hz => ne_of_gt hz)
  unfold holePush holeScale
  exact continuousOn_const.add ((((continuous_const.sub continuous_fst).continuousOn).add
    (continuous_fst.continuousOn.mul (continuousOn_const.sup hd))).smul
      (continuous_snd.sub continuous_const).continuousOn)

end SheetData

end FarFloer.HaydenSundberg

end
