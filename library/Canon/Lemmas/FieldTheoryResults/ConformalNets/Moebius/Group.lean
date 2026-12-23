/-
The relations of the group of lifts of Möbius transformations.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Moebius.Lifts

/-!
# The group of lifts of Möbius transformations

The lifts of the triangular matrices that fix the point `-1`, with the rotation by half a turn,
satisfy the relations of a cover of `SL₂(ℝ)`.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isRankOne`: generators with these relations.
-/

open Set ConformalNet
open scoped Real

noncomputable section

namespace FieldTheoryResults.ConformalNets

theorem lineCos_one : lineCos 1 = 0 := by
  rw [lineCos, show π / 4 * (1 + 1) = π / 2 by ring, Real.cos_pi_div_two]

theorem lineSin_one : lineSin 1 = 1 := by
  rw [lineSin, show π / 4 * (1 + 1) = π / 2 by ring, Real.sin_pi_div_two]

theorem lineCos_sub_two (t : ℝ) : lineCos (t - 2) = lineSin t := by
  rw [lineCos, lineSin, show π / 4 * (t - 2 + 1) = π / 4 * (t + 1) - π / 2 by ring,
    Real.cos_sub_pi_div_two]

theorem lineSin_sub_two (t : ℝ) : lineSin (t - 2) = -lineCos t := by
  rw [lineCos, lineSin, show π / 4 * (t - 2 + 1) = π / 4 * (t + 1) - π / 2 by ring,
    Real.sin_sub_pi_div_two]

/-- Above the point `-1` and below the point `3` the second coordinate is positive. -/
theorem lineSin_pos {t : ℝ} (h₁ : -1 < t) (h₂ : t < 3) : 0 < lineSin t := by
  have := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)

/-- The half turn is a lift. -/
theorem isMoebiusLift_halfTurn : IsMoebiusLift 0 1 (-1) 0 fun t => t - 2 :=
  ⟨⟨contDiff_id.sub contDiff_const, fun t => by simp, fun t => by ring⟩, fun t =>
    ⟨1, one_pos, by rw [lineCos_sub_two]; ring, by rw [lineSin_sub_two]; ring⟩⟩

/-- The value of a lift that fixes `-1`, at a point between `-1` and `3`. -/
theorem IsMoebiusLift.apply_eq {a b c d : ℝ} {g : ℝ → ℝ} (hg : IsMoebiusLift a b c d g)
    (h : g (-1) = -1) {t u r : ℝ} (hr : 0 < r) (h₁ : -1 < t ∧ t < 3) (h₂ : -1 < u ∧ u < 3)
    (e₁ : a * lineCos t + b * lineSin t = r * lineCos u)
    (e₂ : c * lineCos t + d * lineSin t = r * lineSin u) : g t = u := by
  obtain ⟨r', hr', e₁', e₂'⟩ := hg.exists_scale t
  obtain ⟨k, hk⟩ := exists_sub_eq hr' hr (e₁'.symm.trans e₁) (e₂'.symm.trans e₂)
  have h₃ : -1 < g t := h ▸ hg.isCircleDiffeo.strictMono h₁.1
  have h₄ : g t < 3 := by
    have := hg.isCircleDiffeo.map_add_four (-1)
    rw [h] at this
    linarith [hg.isCircleDiffeo.strictMono (show t < -1 + 4 by linarith)]
  have hk0 : k = 0 := by
    have l₁ : (-1 : ℝ) < k := by linarith
    have l₂ : (k : ℝ) < 1 := by linarith
    have l₁' : -1 < k := by exact_mod_cast l₁
    have l₂' : k < 1 := by exact_mod_cast l₂
    omega
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact hk

/-- **The lifts of triangular matrices and the half turn have the relations of a cover of
`SL₂(ℝ)`.** -/
theorem exists_isRankOne : ∃ (δ n : ℝ → moebiusCover) (w : moebiusCover), IsRankOne δ n w ∧
    (∀ {s : ℝ}, 0 < s → IsMoebiusLift s 0 0 1 (δ s).1 ∧ (δ s).1 (-1) = -1) ∧
      ∀ t, w.1 t = t - 2 := by
  have hT : ∀ s a : ℝ, ∃ σ : moebiusCover, 0 < s → IsMoebiusLift s a 0 1 σ.1 ∧ σ.1 (-1) = -1 :=
    fun s a => by
      by_cases hs : 0 < s
      · obtain ⟨σ, hσ⟩ := exists_triangularLift hs a
        exact ⟨σ, fun _ => hσ⟩
      · exact ⟨1, fun h => absurd h hs⟩
  choose T hT using hT
  have hext : ∀ {σ τ : moebiusCover}, ⇑σ.1 = ⇑τ.1 → σ = τ := fun h =>
    Subtype.ext (DFunLike.coe_injective h)
  have hT_eq : ∀ {s a l : ℝ}, 0 < s → 0 < l → ∀ {σ : moebiusCover},
      IsMoebiusLift (l * s) (l * a) 0 l σ.1 → σ.1 (-1) = -1 → σ = T s a :=
        fun {s a l} hs hl σ hσ h => by
    have h' := (hT s a hs).1.smul hl
    rw [mul_zero, mul_one] at h'
    exact hext (hσ.eq_of_apply_eq h' (h.trans (hT s a hs).2.symm))
  obtain ⟨w, hw⟩ := isMoebiusLift_halfTurn.exists_eq (by norm_num)
  have hwt : ∀ t, w.1 t = t - 2 := fun t => congrFun hw t
  have hwl : IsMoebiusLift 0 1 (-1) 0 w.1 := hw ▸ isMoebiusLift_halfTurn
  have hTone : ∀ {s : ℝ}, 0 < s → (T s 0).1 1 = 1 := fun {s} hs =>
    (hT s 0 hs).1.apply_eq (hT s 0 hs).2 one_pos (by norm_num) (by norm_num)
      (by rw [lineCos_one]; ring) (by rw [lineCos_one]; ring)
  have hTmul : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ a b, T s a * T t b = T (s * t) (s * b + a) :=
    fun {s t} hs ht a b => hT_eq (mul_pos hs ht) one_pos
      (((hT s a hs).1.comp (hT t b ht).1).congr (by ring) (by ring) (by ring) (by ring))
      (show (T s a).1 ((T t b).1 (-1)) = -1 by rw [(hT t b ht).2, (hT s a hs).2])
  have h4 : ∀ (σ : moebiusCover) t, σ.1 (t - 4) = σ.1 t - 4 := fun σ t => by
    obtain ⟨_, _, _, _, _, hσ⟩ := mem_moebiusCover_iff.1 σ.2
    have := hσ.isCircleDiffeo.map_add_four (t - 4)
    rw [sub_add_cancel] at this
    exact eq_sub_of_add_eq this.symm
  have hwi : ∀ t, w⁻¹.1 t = t + 2 := fun t => by
    have e : w.1 (t + 2) = t := (hwt _).trans (by ring)
    exact (congrArg w⁻¹.1 e.symm).trans (w.1.symm_apply_apply _)
  have hwil : IsMoebiusLift 0 (-1) 1 0 w⁻¹.1 := by
    rw [show ⇑w⁻¹.1 = fun t => t + 2 from funext hwi]
    refine ⟨⟨contDiff_id.add contDiff_const, fun t => by simp, fun t => by ring⟩, fun t =>
      ⟨1, one_pos, ?_, ?_⟩⟩
    · have := lineSin_sub_two (t + 2)
      rw [add_sub_cancel_right] at this
      rw [this]
      ring
    · have := lineCos_sub_two (t + 2)
      rw [add_sub_cancel_right] at this
      rw [this]
      ring
  have hww : ∀ (k : ℤ) t, ((w * w) ^ k).1 t = t - 4 * k := fun k => by
    induction k using Int.induction_on with
    | zero => exact fun t => by simp
    | succ k ih =>
      intro t
      rw [zpow_add_one]
      refine (ih ((w * w).1 t)).trans ?_
      rw [show (w * w).1 t = t - 2 - 2 from (hwt _).trans (congrArg (· - 2) (hwt t))]
      push_cast
      ring
    | pred k ih =>
      intro t
      rw [zpow_sub_one, mul_inv_rev]
      refine (ih ((w⁻¹ * w⁻¹).1 t)).trans ?_
      rw [show (w⁻¹ * w⁻¹).1 t = t + 2 + 2 from (hwi _).trans (congrArg (· + 2) (hwi t))]
      push_cast
      ring
  refine ⟨fun s => T s 0, fun a => T 1 a, w, ⟨fun {s t} hs ht => ?_, fun a b => ?_,
    fun {s} a hs => ?_, fun {s} hs => ?_, ?_, fun g => ?_, ?_, fun {k s a} hs h => ?_,
    fun {k s a b} hs h => ?_⟩, fun {s} hs => hT s 0 hs, hwt⟩
  · rw [hTmul hs ht]
    simp
  · rw [hTmul one_pos one_pos]
    congr 1 <;> ring
  · rw [hTmul hs one_pos, hTmul one_pos hs]
    congr 1 <;> ring
  · have h₁ := hwl.comp (hT s 0 hs).1
    have h₂ := ((hT s⁻¹ 0 (inv_pos.2 hs)).1.comp hwl).smul hs
    refine hext (IsMoebiusLift.eq_of_apply_eq (p := -1) (g := w.1 ∘ (T s 0).1)
      (g' := (T s⁻¹ 0).1 ∘ w.1) h₁ (h₂.congr (by ring) (by field_simp; ring) (by ring) (by ring))
      ?_)
    show w.1 ((T s 0).1 (-1)) = (T s⁻¹ 0).1 (w.1 (-1))
    rw [(hT s 0 hs).2, hwt, show (-1 - 2 : ℝ) = 1 - 4 by norm_num, h4, hTone (inv_pos.2 hs)]
  · obtain ⟨hN, hN₁⟩ := hT 1 1 one_pos
    have hq : 0 < lineCos 0 := by
      rw [lineCos]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hq' : lineSin 0 = lineCos 0 := by
      rw [lineCos, lineSin, show π / 4 * (0 + 1) = π / 4 by ring, Real.sin_pi_div_four,
        Real.cos_pi_div_four]
    have h₁ : (T 1 1).1 1 = 0 := hN.apply_eq hN₁ (inv_pos.2 hq) (by norm_num) (by norm_num)
      (by rw [lineCos_one, lineSin_one, inv_mul_cancel₀ hq.ne']; ring)
      (by rw [lineCos_one, lineSin_one, hq', inv_mul_cancel₀ hq.ne']; ring)
    have hc : lineCos 2 = -lineCos 0 := by
      have := lineSin_sub_two 2
      rw [sub_self, hq'] at this
      linarith
    have hs : lineSin 2 = lineCos 0 := by
      have := lineCos_sub_two 2
      rw [sub_self] at this
      exact this.symm
    have h₂ : (T 1 1).1 2 = 1 := hN.apply_eq hN₁ hq (by norm_num) (by norm_num)
      (by rw [lineCos_one, hc, hs]; ring) (by rw [lineSin_one, hc, hs]; ring)
    have h := (hN.comp ((hwl.comp hN).comp hwil)).comp hN
    refine hext (hwl.eq_of_apply_eq (p := -1) (h.congr (by ring) (by ring) (by ring) (by ring)) ?_)
    show w.1 (-1) = (T 1 1).1 (w.1 ((T 1 1).1 (w⁻¹.1 ((T 1 1).1 (-1)))))
    rw [hN₁, hwi, show (-1 + 2 : ℝ) = 1 by norm_num, h₁, hwt, hwt,
      show (0 - 2 : ℝ) = 2 - 4 by norm_num, h4, h₂]
    norm_num
  · refine hext (funext fun t => ?_)
    show w.1 (w.1 (g.1 t)) = g.1 (w.1 (w.1 t))
    rw [hwt, hwt, hwt, hwt, sub_sub, sub_sub, show (2 + 2 : ℝ) = 4 by norm_num, h4]
  · rw [eq_top_iff]
    rintro g -
    have hTH : ∀ {s : ℝ}, 0 < s → ∀ a, T s a ∈ Subgroup.closure
        ({g | ∃ s, 0 < s ∧ T s 0 = g} ∪ range (fun a => T 1 a) ∪ {w}) := fun {s} hs a => by
      have e : T 1 a * T s 0 = T s a := by rw [hTmul one_pos hs]; congr 1 <;> ring
      exact e ▸ mul_mem (Subgroup.subset_closure (.inl (.inr ⟨a, rfl⟩)))
        (Subgroup.subset_closure (.inl (.inl ⟨s, hs, rfl⟩)))
    have hwH : w ∈ Subgroup.closure
        ({g | ∃ s, 0 < s ∧ T s 0 = g} ∪ range (fun a => T 1 a) ∪ {w}) :=
      Subgroup.subset_closure (.inr rfl)
    -- the group generated moves `-1` anywhere
    obtain ⟨h, hh, hg⟩ : ∃ h ∈ Subgroup.closure
        ({g | ∃ s, 0 < s ∧ T s 0 = g} ∪ range (fun a => T 1 a) ∪ {w}), h.1 (-1) = g.1 (-1) := by
      obtain ⟨k, hk₁, hk₂⟩ : ∃ k : ℤ, -1 ≤ g.1 (-1) - 4 * k ∧ g.1 (-1) - 4 * k < 3 :=
        ⟨⌊(g.1 (-1) + 1) / 4⌋, by linarith [Int.floor_le ((g.1 (-1) + 1) / 4)],
          by linarith [Int.lt_floor_add_one ((g.1 (-1) + 1) / 4)]⟩
      have hkH := zpow_mem (mul_mem hwH hwH) (-k)
      rcases hk₁.eq_or_lt with hk | hk
      · refine ⟨_, hkH, (hww (-k) _).trans ?_⟩
        push_cast
        linarith
      · have hpos := lineSin_pos hk hk₂
        obtain ⟨a, ha⟩ : ∃ a, (T 1 a).1 1 = g.1 (-1) - 4 * k := by
          obtain ⟨hN, hN₁⟩ :=
            hT 1 (lineCos (g.1 (-1) - 4 * k) / lineSin (g.1 (-1) - 4 * k)) one_pos
          exact ⟨_, hN.apply_eq hN₁ (inv_pos.2 hpos) (by norm_num) ⟨hk, hk₂⟩
            (by rw [lineCos_one, lineSin_one]; ring)
            (by rw [lineCos_one, lineSin_one, inv_mul_cancel₀ hpos.ne']; ring)⟩
        refine ⟨(w * w) ^ (-k) * (T 1 a * w⁻¹), mul_mem hkH (mul_mem (hTH one_pos a)
          (inv_mem hwH)), ?_⟩
        show ((w * w) ^ (-k)).1 ((T 1 a).1 (w⁻¹.1 (-1))) = _
        rw [hwi, show (-1 + 2 : ℝ) = 1 by norm_num, ha, hww]
        push_cast
        ring
    -- and what fixes `-1` is triangular
    have hg' : (h⁻¹ * g).1 (-1) = -1 := (congrArg h⁻¹.1 hg.symm).trans (h.1.symm_apply_apply _)
    obtain ⟨a, b, c, d, hdet, hl⟩ := mem_moebiusCover_iff.1 (h⁻¹ * g).2
    obtain ⟨r, hr, e₁, e₂⟩ := hl.exists_scale (-1)
    rw [hg', lineCos_neg_one, lineSin_neg_one] at e₁ e₂
    have hc : c = 0 := by linarith
    have ha : 0 < a := by linarith
    have hd : 0 < d := by
      rw [hc, mul_zero, sub_zero] at hdet
      exact (pos_iff_pos_of_mul_pos hdet).1 ha
    have e : h⁻¹ * g = T (a / d) (b / d) := hT_eq (div_pos ha hd) hd
      (hl.congr (by field_simp) (by field_simp) hc rfl) hg'
    have e' : g = h * T (a / d) (b / d) := by rw [← e, mul_inv_cancel_left]
    exact e' ▸ mul_mem hh (hTH (div_pos ha hd) _)
  · have e := congrArg (fun σ : moebiusCover => σ.1 (-1)) h
    have e' : ((w * w) ^ k).1 ((T s 0).1 ((T 1 a).1 (-1))) = -1 := e
    rw [hww, (hT 1 a one_pos).2, (hT s 0 hs).2] at e'
    have hk : k = 0 := by exact_mod_cast (show (k : ℝ) = 0 by linarith)
    subst hk
    rw [zpow_zero, one_mul, hTmul hs one_pos, mul_one, add_zero] at h
    have hl := (hT s (s * a) hs).1
    rw [h] at hl
    obtain ⟨r, hr, e₁, e₂⟩ := hl.exists_scale 1
    change _ = r * lineCos 1 at e₁
    rw [lineCos_one, lineSin_one] at e₁
    have ha : a = 0 := by
      rcases mul_eq_zero.1 (show s * a = 0 by linarith) with h | h
      exacts [absurd h hs.ne', h]
    have hq : 0 < lineCos 0 := by
      rw [lineCos]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨r', hr', e₃, e₄⟩ := hl.exists_scale 0
    change _ = r' * lineCos 0 at e₃
    change _ = r' * lineSin 0 at e₄
    have hr₁ : r' = 1 := mul_right_cancel₀ (lineSin_pos (t := 0) (by norm_num) (by norm_num)).ne'
      (by linarith)
    rw [ha, hr₁] at e₃
    exact ⟨rfl, mul_right_cancel₀ hq.ne' (by linarith), ha⟩
  · have e := congrArg (fun σ : moebiusCover => σ.1 (-1)) h
    have e' : ((w * w) ^ k).1 ((T s 0).1 ((T 1 a).1 (w.1 ((T 1 b).1 (-1))))) = -1 := e
    have hmem : ∀ {s a t : ℝ}, 0 < s → -1 < t ∧ t < 3 →
        -1 < (T s a).1 t ∧ (T s a).1 t < 3 := fun {s a t} hs ht => by
      obtain ⟨hl, hl₁⟩ := hT s a hs
      have h₃ := hl.isCircleDiffeo.map_add_four (-1)
      rw [hl₁] at h₃
      exact ⟨hl₁ ▸ hl.isCircleDiffeo.strictMono ht.1, by
        linarith [hl.isCircleDiffeo.strictMono (show t < -1 + 4 by linarith [ht.2])]⟩
    rw [hww, (hT 1 b one_pos).2, hwt, show (-1 - 2 : ℝ) = 1 - 4 by norm_num, h4, h4] at e'
    obtain ⟨h₁, h₂⟩ := hmem (a := 0) hs (hmem (a := a) (t := 1) one_pos (by norm_num))
    have l₁ : (-1 : ℝ) < k := by linarith
    have l₂ : (k : ℝ) < 0 := by linarith
    have l₁' : -1 < k := by exact_mod_cast l₁
    have l₂' : k < 0 := by exact_mod_cast l₂
    omega

end FieldTheoryResults.ConformalNets
