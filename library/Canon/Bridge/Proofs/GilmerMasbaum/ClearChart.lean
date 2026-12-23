/-
Charts over the holes whose meridians also stay inside the mirrored holes.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalTangle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Charts of boxes clear of the mirrored handlebody

In a chart with boxes for all numbers of legs, the parts away from the rows lie to the right of
every leg. A stretch of the first coordinate that fixes the legs therefore moves them into the
hole below or into the mirror image of the hole above.

## Main results

* `Canon.BHMVPlanar.exists_clearChart`.
-/

noncomputable section

open Set Function Real Sum
open scoped Topology ContDiff

namespace Canon.BHMVPlanar

variable {Y c : ℝ} {G : ℝ × ℝ → ℝ × ℝ}
  (hG : ∀ a b, ∃ B : PetalBox Y c a b, B.chart = G)

include hG in
/-- Away from the rows a chart lies to the right of every leg. -/
lemma add_le_fst_chart {u s : ℝ} (hu : 1 / 16 ≤ |u|) : c - 5 / 4 + 1 / 5 ≤ (G (u, s)).1 := by
  by_contra! hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / 20 / (c - 5 / 4 + 1 / 5 - (G (u, s)).1))
  set i : Fin (m + 1) := Fin.last m
  have hL : (G (u, s)).1 < c - 5 / 4 + legPos (m + 1) i := by
    rw [div_lt_iff₀ (by linarith)] at hm
    have hpos : (0 : ℝ) < c - 5 / 4 + 1 / 5 - (G (u, s)).1 := by linarith
    have : legPos (m + 1) i = 1 / 5 - 3 / 20 / ((m : ℝ) + 2) := by
      simp only [legPos, i, Fin.val_last]
      push_cast
      field_simp
      ring
    have : 3 / 20 / ((m : ℝ) + 2) < c - 5 / 4 + 1 / 5 - (G (u, s)).1 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨B, rfl⟩ := hG (m + 1) (m + 1)
  have hd := B.contDiff.differentiable (by simp)
  have key : ∀ (t e : ℝ), (∀ r, B.chart (t, r) =
      (c - 5 / 4 + legPos (m + 1) i, (B.chart (t, 0)).2 + e * arctan r)) →
      HasDerivAt (fun w => (B.chart (w, s)).1) (fderiv ℝ B.chart (t, s) (1, 0)).1 t ∧
        0 < (fderiv ℝ B.chart (t, s) (1, 0)).1 * (e * (1 / (1 + s ^ 2))) := by
    intro t e he
    have c0 := (hd (t, s)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
    have c1 := (hd (t, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
    have e1 : fderiv ℝ B.chart (t, s) (0, 1) = (0, e * (1 / (1 + s ^ 2))) :=
      c1.unique (((hasDerivAt_const s (c - 5 / 4 + legPos (m + 1) i)).prodMk
        (((hasDerivAt_arctan s).const_mul e).const_add _)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r => he r))
    refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t c0, ?_⟩
    have := B.det_pos (t, s)
    simpa [e1] using this
  have hf : Continuous fun w => (B.chart (w, s)).1 :=
    (B.contDiff.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have hsc := B.scale_pos
  have hs2 : (0 : ℝ) < 1 / (1 + s ^ 2) := by positivity
  rcases le_abs.1 hu with hu | hu
  · set t := B.pos (inr i)
    have htu : t < u := ((le_abs_self _).trans_lt (B.abs_pos_lt _)).trans_le hu
    obtain ⟨hder, hpos⟩ := key t B.scale fun r => by rw [B.chart_inr, B.chart_inr]; simp
    have hd0 : 0 < (fderiv ℝ B.chart (t, s) (1, 0)).1 :=
      (pos_iff_pos_of_mul_pos hpos).2 (mul_pos hsc hs2)
    obtain ⟨u₁, hs₁, hu₁⟩ := Filter.Eventually.exists ((((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsWithin_mono t (s := Ioi t) fun w hw => ne_of_gt hw)).eventually (lt_mem_nhds hd0)).and
        (Ioo_mem_nhdsGT htu))
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hu₁.1), zero_mul, sub_pos, B.chart_inr] at hs₁
    obtain ⟨w, hw, e⟩ := intermediate_value_Ioo' hu₁.2.le hf.continuousOn
      ⟨hL, hs₁⟩
    rcases lt_or_ge (B.chart (w, s)).2 (Y / 2) with h | h
    · have := B.fst_eq_inl i (w, s) e h
      linarith [B.pos_inl_lt_inr i i, hw.1, hu₁.1]
    · have := B.fst_eq_inr i (w, s) e h
      linarith [hw.1, hu₁.1]
  · set t := B.pos (inl i)
    have htu : u < t := by linarith [(abs_lt.1 (B.abs_pos_lt (inl i))).1]
    obtain ⟨hder, hpos⟩ := key t (-B.scale) fun r => by
      rw [B.chart_inl, B.chart_inl]
      simp [sub_eq_add_neg]
    have hd0 : (fderiv ℝ B.chart (t, s) (1, 0)).1 < 0 := by
      by_contra! h
      nlinarith [mul_nonneg h (mul_pos hsc hs2).le]
    obtain ⟨u₁, hs₁, hu₁⟩ := Filter.Eventually.exists ((((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsWithin_mono t (s := Iio t) fun w hw => ne_of_lt hw)).eventually (gt_mem_nhds hd0)).and
        (Ioo_mem_nhdsLT htu))
    rw [slope_def_field, div_lt_iff_of_neg (sub_neg.2 hu₁.2), zero_mul, sub_pos,
      B.chart_inl] at hs₁
    obtain ⟨w, hw, e⟩ := intermediate_value_Ioo hu₁.1.le hf.continuousOn
      ⟨hL, hs₁⟩
    rcases lt_or_ge (B.chart (w, s)).2 (Y / 2) with h | h
    · have := B.fst_eq_inl i (w, s) e h
      linarith [hw.2, hu₁.2]
    · have := B.fst_eq_inr i (w, s) e h
      linarith [B.pos_inl_lt_inr i i, hw.2, hu₁.2]

include hG in
/-- The bound is strict inside the part away from the rows. -/
lemma add_lt_fst_chart {p : ℝ × ℝ} (hp : 1 / 16 < |p.1|) : c - 5 / 4 + 1 / 5 < (G p).1 := by
  refine (add_le_fst_chart hG hp.le).lt_of_ne fun h => ?_
  obtain ⟨B, rfl⟩ := hG 0 0
  have hmin : IsLocalMin (fun q => (B.chart q).1) p := by
    filter_upwards [continuous_fst.abs.continuousAt.eventually_const_lt hp] with q hq
    exact h ▸ add_le_fst_chart hG hq.le
  have h0 := hmin.fderiv_eq_zero
  have e := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p
    ((B.contDiff.differentiable (by simp)) p).hasFDerivAt).fderiv
  have hz : ∀ v, (fderiv ℝ B.chart p v).1 = 0 := fun v =>
    (DFunLike.congr_fun e v).symm.trans (DFunLike.congr_fun h0 v)
  have := B.det_pos p
  simp [hz] at this

/-- A stretch of the line to the left of `5 / 8` that fixes `[-∞, 1 / 5]`. -/
lemma exists_clearStretch {m : ℝ} (hm : 1 / 5 < m) (hm' : m ≤ 5 / 8) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ t, 0 < deriv k t) ∧ (∀ t ≤ 1 / 5, k t = t) ∧
      (∀ t ≤ 5 / 8, t ≤ k t) ∧ (∀ t < 5 / 8, k t < 5 / 8) ∧ ∀ t, m ≤ t → 1 / 2 < k t := by
  set S : ℝ → ℝ := fun t => smoothTransition ((t - 1 / 5) / (m - 1 / 5))
  have hS : ContDiff ℝ ∞ S :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have h0 : ∀ t, 0 ≤ S t ∧ S t ≤ 1 := fun t =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have h1 : ∀ t, m ≤ t → S t = 1 := fun t ht => smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hS' : ∀ t, 0 ≤ deriv S t := fun t => Monotone.deriv_nonneg fun a b h =>
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  refine ⟨fun t => t + S t * (3 / 4 * (5 / 8 - t)),
    contDiff_id.add (hS.mul (contDiff_const.mul (contDiff_const.sub contDiff_id))),
    fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h : HasDerivAt (fun t => t + S t * (3 / 4 * (5 / 8 - t))) _ t := (hasDerivAt_id t).add
      ((hS.differentiable (by simp) t).hasDerivAt.mul
        (((hasDerivAt_id t).const_sub _).const_mul _))
    rw [h.deriv]
    rcases le_or_gt t m with ht | ht
    · nlinarith [hS' t, h0 t]
    · have e : deriv S t = 0 := by
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
          ((eventually_gt_nhds ht).mono fun w hw => h1 w hw.le), deriv_const]
      rw [e]
      linarith [h0 t]
  · have : S t = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp [this]
  · nlinarith [h0 t]
  · nlinarith [h0 t]
  · simp only [h1 t ht, one_mul]
    linarith

/-- Over a hole there is a chart with boxes for all numbers of legs whose meridians lie inside the
hole or inside its mirror image. -/
theorem exists_clearChart {Y : ℝ} (hY : 4 ≤ Y) (c : ℝ) :
    ∃ G : ℝ × ℝ → ℝ × ℝ, (∀ a b, ∃ B : PetalBox Y c a b, B.chart = G) ∧
      ∀ p : ℝ × ℝ, 1 / 2 ≤ |p.1| → |p.1| ≤ 1 → |p.2| ≤ 1 / 2 →
        ((G p).1 - c) ^ 2 + (G p).2 ^ 2 < 1 ∨
          Y < (G p).2 ∧ ((G p).1 - c) ^ 2 + ((G p).2 - Y) ^ 2 < 1 := by
  obtain ⟨G₀, hG⟩ := exists_petalBox_chart hY c
  obtain ⟨B₀, rfl⟩ := hG 0 0
  set G₀ := B₀.chart
  set O := c - 5 / 4 with hO
  set Q : Set (ℝ × ℝ) := ({u : ℝ | 1 / 2 ≤ |u|} ∩ Icc (-1) 1) ×ˢ Icc (-(1 / 2)) (1 / 2)
  have hQc : IsCompact Q := (isCompact_Icc.inter_left
    (isClosed_le continuous_const continuous_abs)).prod isCompact_Icc
  have hQne : Q.Nonempty := ⟨(1, 0), ⟨by norm_num, by norm_num⟩, by norm_num⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hQc.exists_isMinOn hQne B₀.contDiff.continuous.fst.continuousOn
  set m := min (5 / 8) ((G₀ p₀).1 - O)
  have hm : 1 / 5 < m := lt_min (by norm_num) (by
    linarith [add_lt_fst_chart hG (p := p₀) ((show (1 : ℝ) / 16 < 1 / 2 by norm_num).trans_le hp₀.1.1)])
  obtain ⟨k, hk, hk', hfix, hge, hlt, hbig⟩ := exists_clearStretch hm (min_le_left _ _)
  have hkm := strictMono_of_deriv_pos hk'
  set G : ℝ × ℝ → ℝ × ℝ := fun p => (O + k ((G₀ p).1 - O), (G₀ p).2) with hGdef
  have hGd : ContDiff ℝ ∞ G :=
    (contDiff_const.add (hk.comp (B₀.contDiff.fst.sub contDiff_const))).prodMk B₀.contDiff.snd
  have hfd : ∀ p v, fderiv ℝ G p v =
      (deriv k ((G₀ p).1 - O) * (fderiv ℝ G₀ p v).1, (fderiv ℝ G₀ p v).2) := fun p v => by
    have hd := (B₀.contDiff.differentiable (by simp) p).hasFDerivAt
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hd
    have h : HasFDerivAt G _ p := (((hk.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
      (h1.sub_const O)).const_add O).prodMk ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hd)
    rw [h.fderiv]
    rfl
  have hleg : ∀ n (i : Fin n), k (legPos n i) = legPos n i := fun n i =>
    hfix _ (legPos_mem n i).2.le
  have hfst : ∀ {p n} {i : Fin n}, (G p).1 = O + legPos n i → (G₀ p).1 = O + legPos n i :=
    fun {p n i} h => by
      have : k ((G₀ p).1 - O) = k (legPos n i) := by rw [hleg]; simp only [G] at h; linarith
      linarith [hkm.injective this]
  refine ⟨G, fun a b => ?_, fun p h1 h2 h3 => ?_⟩
  · obtain ⟨B, hB⟩ := hG a b
    refine ⟨⟨G, B.pos, B.scale, B.scale_pos, B.scale_le, hGd, fun p q h => ?_, fun p => ?_,
      B.abs_pos_lt, B.pos_inl_lt, B.pos_inl_lt_inr, B.pos_inr_lt, fun i s => ?_, fun j s => ?_,
      fun p hp => ?_, fun i p h h' => B.fst_eq_inl i p (hB ▸ hfst h) (hB ▸ h'),
      fun j p h h' => B.fst_eq_inr j p (hB ▸ hfst h) (hB ▸ h'), fun p hp => ?_,
      fun p h h' => ?_⟩, rfl⟩
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
      exact B₀.injective (Prod.ext (by linarith [hkm.injective (add_left_cancel e1)]) e2)
    · rw [hfd, hfd]
      simp only
      linear_combination mul_pos (hk' ((G₀ p).1 - O)) (B₀.det_pos p)
    · simp only [G, ← hB, B.chart_inl, ← hO, add_sub_cancel_left, hleg]
    · simp only [G, ← hB, B.chart_inr, ← hO, add_sub_cancel_left, hleg]
    · obtain ⟨hx, hy⟩ := B₀.chart_mem p hp
      refine ⟨⟨?_, ?_⟩, hy⟩
      · linarith [hge ((G₀ p).1 - O) (by linarith [hx.2]), hx.1]
      · linarith [hlt ((G₀ p).1 - O) (by linarith [hx.2])]
    · refine B₀.snd_outside p ?_
      by_contra! h'
      have : k ((G₀ p).1 - O) < k (1 / 20) := hkm h'
      rw [hfix (1 / 20) (by norm_num)] at this
      simp only [G] at hp
      linarith
    · obtain ⟨hx, -⟩ := B₀.chart_mem p h'
      have h₁ := hge ((G₀ p).1 - O) (by linarith [hx.2])
      have h₂ := hlt ((G₀ p).1 - O) (by linarith [hx.2])
      rcases B₀.clear_of_body p h h' with e | e
      · exact .inl (by simp only [G]; nlinarith [hx.2])
      · exact .inr e
  · obtain ⟨hx, hy⟩ := B₀.chart_mem p h2
    have hpm : m ≤ (G₀ p).1 - O := (min_le_right _ _).trans
      (sub_le_sub_right (isMinOn_iff.1 hmin p ⟨⟨h1, abs_le.1 h2⟩, abs_le.1 h3⟩) O)
    have h₁ := hbig _ hpm
    have h₂ := hlt ((G₀ p).1 - O) (by linarith [hx.2])
    have h₃ := hge ((G₀ p).1 - O) (by linarith [hx.2])
    rcases B₀.clear_of_body p h1 h2 with e | e
    · exact .inl (by simp only [G]; nlinarith [hx.2])
    · refine .inr ⟨e, ?_⟩
      simp only [G]
      nlinarith [hy.2]

end Canon.BHMVPlanar

end
