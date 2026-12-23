import Canon.Bridge.Proofs.MullerSkein.BoxPoints

/-!
# The tangle of a straight picture is a lift

A picture whose two slopes are those of the curves of the link gives heights on the link, and its
tangle is the lift of the link at these heights.

## Main definitions and results

* `Canon.MarkedSurface.ExchangeBox.lineHeight`: the heights on the link;
* `Canon.MarkedSurface.ExchangeBox.isLiftHeight_lineHeight`: they are valid;
* `Canon.MarkedSurface.ExchangeBox.picTangle_eq_liftTangle`: the tangle is the lift.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open _root_.Skein.HalfPlaneBand (pt pt_val_zero pt_eq_iff)

variable {S : MarkedSurface} {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} {a b : L.ends}

namespace ExchangeBox

variable (B : ExchangeBox L h a b)

/-- The height of a straight picture over a window, read along the curve of the link. -/
def lineLevel (r : ℝ) (P : BoxPicture) (k : Bool) (τ : ℝ) : ℝ :=
  4 * r * P.height k (B.reach k τ) +
    B.switch k τ * h (B.idx k) (_root_.Skein.KRel.fromEnd (B.side k) τ)

open Classical in
/-- The heights of a straight picture on the link. -/
def lineHeight (r : ℝ) (P : BoxPicture) (i : Fin L.numCurves) (t : ℝ) : ℝ :=
  if B.Win false i t then B.lineLevel r P false (B.dist false t)
  else if B.Win true i t then B.lineLevel r P true (B.dist true t)
  else h i t

lemma lineHeight_win (hab : a ≠ b) (r : ℝ) (P : BoxPicture) {k : Bool} {i : Fin L.numCurves}
    {t : ℝ} (hw : B.Win k i t) : B.lineHeight r P i t = B.lineLevel r P k (B.dist k t) := by
  unfold lineHeight
  cases k
  · rw [if_pos hw]
  · rw [if_neg fun hf => Bool.false_ne_true (B.win_unique hab hf hw), if_pos hw]

lemma lineHeight_out (r : ℝ) (P : BoxPicture) {i : Fin L.numCurves} {t : ℝ}
    (hn : ∀ k, ¬B.Win k i t) : B.lineHeight r P i t = h i t := by
  rw [lineHeight, if_neg (hn false), if_neg (hn true)]

lemma strictMonoOn_reach (k : Bool) : StrictMonoOn (B.reach k) (Icc 0 (B.len k)) := by
  intro x hx y hy hxy
  have h1 := B.monotoneOn_reach_sub k hx hy hxy.le
  have h2 := mul_lt_mul_of_pos_left hxy (div_pos (by norm_num : (0 : ℝ) < 18 / 5) (B.len_pos k))
  simp only at h1
  linarith

lemma reach_mem (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k)) :
    B.reach k τ ∈ Icc (0 : ℝ) 4 := by
  constructor
  · rw [← B.reach_zero k]
    exact (B.strictMonoOn_reach k).monotoneOn (left_mem_Icc.2 (B.len_pos k).le) hτ hτ.1
  · rw [← B.reach_len k]
    exact (B.strictMonoOn_reach k).monotoneOn hτ (right_mem_Icc.2 (B.len_pos k).le) hτ.2

lemma pace_le_reach (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k)) :
    B.pace k τ ≤ B.reach k τ := by
  have h1 := mul_le_mul_of_nonneg_right
    (show B.blend k τ ≤ 1 from Real.smoothTransition.le_one _) (B.reach_sub_nonneg k hτ)
  rw [one_mul] at h1
  rw [pace]
  linarith

lemma abs_lineLevel_le (h0 : 0 ≤ r) (hr : r ≤ 1 / 4) (P : BoxPicture) (k : Bool) {τ : ℝ}
    (hτ : τ ∈ Icc 0 (B.len k)) : |B.lineLevel r P k τ| ≤ 2 := by
  rcases lt_or_ge (B.reach k τ) 3 with hx | hx
  · have hs : B.switch k τ = 0 :=
      B.switch_eq_zero_of_pace k hτ ((B.pace_le_reach k hτ).trans_lt hx)
    rw [lineLevel, hs, zero_mul, add_zero, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 4 * r)]
    have := mul_le_mul (by linarith : 4 * r ≤ 1) (P.abs_height_le k (B.reach k τ)) (abs_nonneg _)
      zero_le_one
    linarith
  · rw [lineLevel, P.height_far k _ (by linarith), mul_zero, zero_add, abs_mul]
    have h1 : |B.switch k τ| ≤ 1 := by
      rw [switch, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have := mul_le_mul h1 (B.height_window k τ hτ) (abs_nonneg _) zero_le_one
    linarith

lemma lineLevel_eq_of_le (r : ℝ) (P : BoxPicture) (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k))
    (h' : 99 / 100 * B.len k ≤ τ) :
    B.lineLevel r P k τ = h (B.idx k) (_root_.Skein.KRel.fromEnd (B.side k) τ) := by
  have hl := B.len_pos k
  have := (B.lt_pace k hτ (by linarith)).trans_le (B.pace_le_reach k hτ)
  rw [lineLevel, B.switch_eq_one k h', P.height_far k _ (by linarith)]
  ring

lemma two_lt_of_five_le {x y z : ℝ} (hx : 5 ≤ |x|) (hy : |y| ≤ 2) (hz : |z| ≤ 2) :
    3 ≤ |y - x| ∧ 0 < (y - x) * (z - x) := by
  rw [abs_le] at hy hz
  rcases le_abs'.1 hx with h1 | h1
  · exact ⟨(by linarith : (3 : ℝ) ≤ y - x).trans (le_abs_self _),
      mul_pos (by linarith) (by linarith)⟩
  · exact ⟨(by linarith : (3 : ℝ) ≤ -(y - x)).trans (neg_le_abs _),
      mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩

/-- Where the link meets itself, the heights of a straight picture are more than a width apart,
and at a crossing they compare like the heights of the link. -/
theorem line_meet (hab : a ≠ b) (H : IsLiftHeight L h r) (hr : r ≤ 1 / 4) (P : BoxPicture)
    {i j : Fin L.numCurves} {s t : ℝ} (hs : s ∈ paramDomain (L.isArc i))
    (ht : t ∈ paramDomain (L.isArc j)) (e : L.curve i s = L.curve j t)
    (hne : ¬(i = j ∧ ∃ k : ℤ, t = s + k ∧ (L.isArc i = true → t = s))) :
    2 * r < |B.lineHeight r P i s - B.lineHeight r P j t| ∧
      (s ∈ innerDomain (L.isArc i) →
        0 < (B.lineHeight r P i s - B.lineHeight r P j t) * (h i s - h j t)) := by
  have h0 := H.width_pos
  have mixed : ∀ {k : Bool} {i j : Fin L.numCurves} {s t : ℝ}, B.Win k i s →
      t ∈ paramDomain (L.isArc j) → (∀ k', ¬B.Win k' j t) → L.curve i s = L.curve j t →
      2 * r < |B.lineHeight r P i s - B.lineHeight r P j t| ∧
        0 < (B.lineHeight r P i s - B.lineHeight r P j t) * (h i s - h j t) := by
    intro k i j s t hk ht hn e
    have hbox : L.curve j t ∈ B.chart '' {x | x.1 0 ≤ 4 ∧ |x.1 1| ≤ 8} := by
      rw [← e, hk.1, ← B.dist_dist k s]
      show L.curve _ (_root_.Skein.KRel.fromEnd _ _) ∈ _
      rw [B.curve_eq k _ hk.2]
      have hx := B.reach_mem k hk.2
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · rw [pt_val_zero, max_eq_left hx.1]; exact hx.2
      · rw [_root_.Skein.HalfPlaneBand.pt_val_one, abs_mul, abs_of_nonneg hx.1]
        have : |cond k (1 : ℝ) (-1)| = 1 := by cases k <;> simp
        rw [this]
        linarith [hx.2]
    rcases B.height_other j t ht hbox with ⟨k', rfl, τ, hτ, rfl⟩ | h5
    · exact absurd ⟨rfl, by rw [B.dist_dist]; exact hτ⟩ (hn k')
    · rw [B.lineHeight_win hab r P hk, B.lineHeight_out r P hn]
      have hz := B.height_window k _ hk.2
      rw [show _root_.Skein.KRel.fromEnd (cond k b a).1.2 (B.dist k s) = s from B.dist_dist k s,
        show (cond k b a).1.1 = i from hk.1.symm] at hz
      obtain ⟨q1, q2⟩ := two_lt_of_five_le h5 (B.abs_lineLevel_le h0.le hr P k hk.2) hz
      exact ⟨by linarith, q2⟩
  by_cases hs' : ∃ k, B.Win k i s <;> by_cases ht' : ∃ k, B.Win k j t
  · obtain ⟨k, hk⟩ := hs'
    obtain ⟨k', hk'⟩ := ht'
    have e' := e
    rw [hk.1, hk'.1, ← B.dist_dist k s, ← B.dist_dist k' t] at e'
    change L.curve _ (_root_.Skein.KRel.fromEnd _ _) =
      L.curve _ (_root_.Skein.KRel.fromEnd _ _) at e'
    rw [B.curve_eq k _ hk.2, B.curve_eq k' _ hk'.2] at e'
    obtain ⟨ex, ey⟩ := pt_eq_iff.1 (B.injective_chart e')
    rw [max_eq_left (B.reach_mem k hk.2).1, max_eq_left (B.reach_mem k' hk'.2).1] at ex
    by_cases hkk : k = k'
    · subst hkk
      have hst : t = s := by
        rw [← B.dist_dist k t, ← (B.strictMonoOn_reach k).injOn hk.2 hk'.2 ex, B.dist_dist]
      exact absurd ⟨hk.1.trans hk'.1.symm, 0, by simp [hst], fun _ => hst⟩ hne
    · have hx : B.reach k (B.dist k s) = 0 := by
        rw [← ex] at ey
        rcases mul_eq_mul_right_iff.1 ey with h1 | h1
        · cases k <;> cases k' <;> first | exact absurd rfl hkk | norm_num at h1
        · exact h1
      have hd := (B.strictMonoOn_reach k).injOn hk.2 (left_mem_Icc.2 (B.len_pos k).le)
        (hx.trans (B.reach_zero k).symm)
      have hd' := (B.strictMonoOn_reach k').injOn hk'.2 (left_mem_Icc.2 (B.len_pos k').le)
        ((ex.symm.trans hx).trans (B.reach_zero k').symm)
      refine ⟨?_, fun hin => ?_⟩
      · have hsep : 1 / 2 < |P.height k 0 - P.height k' 0| := by
          have := P.separated 0 ⟨le_rfl, by norm_num⟩ (.inl rfl)
          cases k <;> cases k' <;> first | exact absurd rfl hkk | skip
          · exact this
          · rwa [abs_sub_comm]
        rw [B.lineHeight_win hab r P hk, B.lineHeight_win hab r P hk', hd, hd', lineLevel,
          lineLevel, B.switch_eq_zero k (by linarith [B.len_pos k]),
          B.switch_eq_zero k' (by linarith [B.len_pos k']), B.reach_zero, B.reach_zero,
          show ∀ x y u v : ℝ, 4 * r * x + 0 * u - (4 * r * y + 0 * v) = 4 * r * (x - y) from
            fun x y u v => by ring, abs_mul, abs_of_pos (by linarith : 0 < 4 * r)]
        nlinarith
      · rw [← B.dist_dist k s, hd, hk.1, B.isArc_idx k] at hin
        cases hc : B.side k <;> simp [dist, hc, innerDomain] at hin
  · obtain ⟨k, hk⟩ := hs'
    exact ⟨(mixed hk ht (not_exists.1 ht') e).1, fun _ => (mixed hk ht (not_exists.1 ht') e).2⟩
  · obtain ⟨k, hk⟩ := ht'
    obtain ⟨q1, q2⟩ := mixed hk hs (not_exists.1 hs') e.symm
    rw [abs_sub_comm]
    exact ⟨q1, fun _ => by linarith⟩
  · rw [B.lineHeight_out r P (not_exists.1 hs'), B.lineHeight_out r P (not_exists.1 ht')]
    rcases H.separated hs ht e with h1 | hg
    · exact absurd h1 hne
    · exact ⟨by linarith, fun _ => mul_self_pos.2 fun h00 => by
        rw [h00, abs_zero] at hg; linarith⟩

/-- The heights of a straight picture are valid for the link. -/
theorem isLiftHeight_lineHeight (hab : a ≠ b) (H : IsLiftHeight L h r) (hr : r ≤ 1 / 4)
    (P : BoxPicture) : IsLiftHeight L (B.lineHeight r P) r := by
  have hdist : ∀ k, ContDiff ℝ ∞ (B.dist k) := B.contDiff_dist
  have hloop : ∀ i, L.isArc i = false → ∀ t, B.lineHeight r P i t = h i t := fun i hi t =>
    B.lineHeight_out r P fun k hk => by
      have := B.isArc_idx k
      rw [← hk.1, hi] at this
      exact Bool.false_ne_true this
  have hne' : ∀ {i j : Fin L.numCurves} {s t : ℝ}, ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
      ¬(i = j ∧ ∃ k : ℤ, t = s + k ∧ (L.isArc i = true → t = s)) :=
    fun hn ⟨hij, k, hk, _⟩ => hn ⟨hij, k, hk⟩
  have hne'' : ∀ {i j : Fin L.numCurves} {x y : Bool}, L.isArc i = true → ¬(i = j ∧ x = y) →
      ¬(i = j ∧ ∃ k : ℤ, endParam y = endParam x + k ∧
        (L.isArc i = true → endParam y = endParam x)) := by
    rintro i j x y hi hn ⟨hij, k, -, hk⟩
    refine hn ⟨hij, ?_⟩
    have := hk hi
    cases x <;> cases y <;> simp [endParam] at this ⊢
  have hgap : ∀ i, L.isArc i = true → ∀ x j, L.isArc j = true → ∀ y,
      L.curve i (endParam x) = L.curve j (endParam y) → ¬(i = j ∧ x = y) →
      2 * r < |B.lineHeight r P i (endParam x) - B.lineHeight r P j (endParam y)| := by
    intro i hi x j hj y e hn
    refine (B.line_meet hab H hr P ?_ ?_ e (hne'' hi hn)).1
    · rw [hi]; cases x <;> simp [paramDomain, endParam]
    · rw [hj]; cases y <;> simp [paramDomain, endParam]
  exact
    { contDiffOn := fun i => by
        rcases hi : L.isArc i
        · refine ((hi ▸ H.contDiffOn i : ContDiffOn ℝ ∞ (h i) (paramDomain false))).congr
            fun t _ => hloop i hi t
        intro t ht
        change t ∈ Icc (0 : ℝ) 1 at ht
        show ContDiffWithinAt ℝ ∞ (B.lineHeight r P i) (Icc 0 1) t
        have hh : ContDiffOn ℝ ∞ (h i) (Icc 0 1) := by
          have := H.contDiffOn i
          rwa [hi] at this
        by_cases hA : ∃ k, i = B.idx k ∧ B.dist k t < B.len k
        · obtain ⟨k, hik, hd⟩ := hA
          have hw := B.win_of_dist_lt hik ht hd
          set T := {t | B.dist k t ∈ Icc 0 (B.len k)}
          have hf : ContDiffOn ℝ ∞ (fun p => B.lineLevel r P k (B.dist k p)) T :=
            (contDiffOn_const.mul ((P.contDiff_height k).comp_contDiffOn
              ((B.contDiffOn_reach k).comp (hdist k).contDiffOn fun p hp => hp))).add
              (((B.contDiff_switch k).comp (hdist k)).contDiffOn.mul ((hik ▸ hh).comp
                ((hdist k).comp (hdist k)).contDiffOn fun p hp =>
                  B.dist_mem_Icc k ⟨hp.1, hp.2.trans (by linarith [(B.len_mem k).2])⟩))
          refine ((hf t hw.2).mono_of_mem_nhdsWithin
            (B.window_mem_nhdsWithin hd)).congr_of_eventuallyEq ?_ (B.lineHeight_win hab r P hw)
          filter_upwards [B.window_mem_nhdsWithin hd] with p hp
          exact B.lineHeight_win hab r P ⟨hik, hp⟩
        · simp only [not_exists, not_and, not_lt] at hA
          have key : ∀ p, (∀ k, B.Win k i p → 99 / 100 * B.len k ≤ B.dist k p) →
              B.lineHeight r P i p = h i p := by
            intro p hp
            by_cases hw : ∃ k, B.Win k i p
            · obtain ⟨k, hk⟩ := hw
              rw [B.lineHeight_win hab r P hk, B.lineLevel_eq_of_le r P k hk.2 (hp k hk), ← hk.1,
                show _root_.Skein.KRel.fromEnd (B.side k) (B.dist k p) = p from B.dist_dist k p]
            · exact B.lineHeight_out r P (not_exists.1 hw)
          refine (hh t ht).congr_of_eventuallyEq ?_
            (key t fun k hk => by linarith [hA k hk.1, B.len_pos k])
          filter_upwards [(B.eventually_far hA).filter_mono nhdsWithin_le_nhds] with p hp
          exact key p hp
      periodic := fun i hi t => by rw [hloop i hi, hloop i hi, H.periodic i hi t]
      crossing := fun i j s hs t ht e hn => by
        have h1 := (B.line_meet hab H hr P (innerDomain_subset _ hs) (innerDomain_subset _ ht) e
          (hne' hn)).2 hs
        have h2 := H.crossing i j s hs t ht e hn
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨p, q⟩ | ⟨p, q⟩
        · exact mul_pos (pos_of_mul_pos_left h1 p.le) q
        · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left h1 p.le) q
      end_ne := fun i hi x j hj y e hn e' => by
        have := hgap i hi x j hj y e hn
        rw [e', sub_self, abs_zero] at this
        linarith [H.width_pos]
      width_pos := H.width_pos
      crossing_gap := fun i j s hs t ht e hn =>
        (B.line_meet hab H hr P (innerDomain_subset _ hs) (innerDomain_subset _ ht) e (hne' hn)).1
      end_gap := hgap }

/-- Two parameters of a window with one value of the two first coordinates carry one height. -/
lemma lineLevel_eq_picLevel (r : ℝ) (P : BoxPicture) (k : Bool) {τ τ' : ℝ}
    (hτ : τ ∈ Icc 0 (B.len k)) (hτ' : τ' ∈ Icc 0 (B.len k)) (e : B.pace k τ' = B.reach k τ) :
    B.lineLevel r P k τ = B.picLevel r P k τ' := by
  rw [lineLevel, picLevel, e]
  rcases le_or_gt τ (19 / 20 * B.len k) with h1 | h1
  · rcases le_or_gt τ' (19 / 20 * B.len k) with h2 | h2
    · rw [B.switch_eq_zero k h1, B.switch_eq_zero k h2]
      simp
    · rw [B.pace_eq_reach k h2.le] at e
      rw [(B.strictMonoOn_reach k).injOn hτ' hτ e]
  · rw [← B.pace_eq_reach k h1.le] at e
    rw [(B.strictMonoOn_pace k).injOn hτ' hτ e]

/-- The tangle of a straight picture is the lift at its heights. -/
theorem picTangle_eq_liftTangle (hS : S.BoundaryMarked) (hab : a ≠ b) (H : IsLiftHeight L h r)
    (hr : r ≤ 1 / 4) (P : BoxPicture) (hP : ∀ k x, P.slope k x = cond k 1 (-1)) :
    B.picTangle hS hab H hr P = liftTangle hS (B.isLiftHeight_lineHeight hab H hr P) := by
  have hcurve : ∀ k, ∀ τ ∈ Icc 0 (B.len k), ∀ τ' ∈ Icc 0 (B.len k),
      B.pace k τ' = B.reach k τ →
      B.picPoint P k τ' = L.curve (B.idx k) (_root_.Skein.KRel.fromEnd (B.side k) τ) := by
    intro k τ hτ τ' hτ' e
    rw [picPoint, hP, e, B.curve_eq k τ hτ, mul_comm]
  have hwin : ∀ k, ∀ τ ∈ Icc 0 (B.len k),
      B.Win k (B.idx k) (B.dist k τ) ∧ B.dist k τ ∈ paramDomain (L.isArc (B.idx k)) := by
    intro k τ hτ
    have hw : B.Win k (B.idx k) (B.dist k τ) := ⟨rfl, by rw [B.dist_dist]; exact hτ⟩
    refine ⟨hw, ?_⟩
    rw [B.isArc_idx k]
    exact B.win_mem_Icc hw
  have hpts : (B.picTangle hS hab H hr P).1.1 =
      (liftTangle hS (B.isLiftHeight_lineHeight hab H hr P)).1.1 := by
    ext q
    rw [B.mem_picTangle_iff hS hab H hr P, mem_liftTangle_iff]
    constructor
    · rintro ⟨i, t, ht, s, hs, rfl⟩
      by_cases hw : ∃ k, B.Win k i t
      · obtain ⟨k, hk⟩ := hw
        obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc (B.len_pos k).le
          (B.contDiffOn_reach k).continuousOn
          (by rw [B.reach_zero, B.reach_len]; exact B.pace_mem k hk.2)
        obtain ⟨hw, hd⟩ := hwin k τ hτ
        refine ⟨B.idx k, B.dist k τ, hd, s, hs, ?_⟩
        rw [B.picCurve_win hab P hk, B.picHeight_win hab r P hk, hcurve k τ hτ _ hk.2 e.symm,
          liftBand, _root_.Skein.verticalBand, B.lineHeight_win hab r P hw, B.dist_dist,
          B.lineLevel_eq_picLevel r P k hτ hk.2 e.symm]
      · exact ⟨i, t, ht, s, hs, by rw [B.picCurve_out P (not_exists.1 hw),
          B.picHeight_out r P (not_exists.1 hw), liftBand, _root_.Skein.verticalBand,
          B.lineHeight_out r P (not_exists.1 hw)]⟩
    · rintro ⟨i, t, ht, s, hs, rfl⟩
      by_cases hw : ∃ k, B.Win k i t
      · obtain ⟨k, hk⟩ := hw
        obtain ⟨τ', hτ', e⟩ := intermediate_value_Icc (B.len_pos k).le
          (B.contDiffOn_pace k).continuousOn (by
            rw [B.pace_zero, B.pace_eq_reach k (by linarith [B.len_pos k]), B.reach_len]
            exact B.reach_mem k hk.2)
        obtain ⟨hw, hd⟩ := hwin k τ' hτ'
        refine ⟨B.idx k, B.dist k τ', hd, s, hs, ?_⟩
        rw [B.picCurve_win hab P hw, B.picHeight_win hab r P hw, B.dist_dist,
          hcurve k _ hk.2 τ' hτ' e, liftBand, _root_.Skein.verticalBand,
          B.lineHeight_win hab r P hk, B.lineLevel_eq_picLevel r P k hk.2 hτ' e, ← hk.1]
        exact Prod.ext (congrArg (L.curve i) (B.dist_dist k t).symm) rfl
      · exact ⟨i, t, ht, s, hs, by rw [B.picCurve_out P (not_exists.1 hw),
          B.picHeight_out r P (not_exists.1 hw), liftBand, _root_.Skein.verticalBand,
          B.lineHeight_out r P (not_exists.1 hw)]⟩
  exact Subtype.ext (Prod.ext hpts (funext fun l => Set.ext fun q => by
    rw [B.mem_picTangle_ends_iff hS hab H hr P, mem_liftTangle_ends_iff, hpts]))

end ExchangeBox

end Canon.MarkedSurface

end
