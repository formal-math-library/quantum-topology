import Canon.Bridge.Proofs.MullerSkein.BoxPictures
import Canon.Bridge.Proofs.MullerSkein.Lift

/-!
# The curves and the heights of a picture in a box

A picture in a box at two ends of a link changes the link and its heights in the two windows of
the box only.  The first coordinate of the two curves is made linear up to `17 / 20` of the
windows, and from `19 / 20` of them on the curves are those of the link.

## Main definitions

* `Canon.MarkedSurface.ExchangeBox.Win`: the parameters in a window;
* `Canon.MarkedSurface.ExchangeBox.pace`: the first coordinate;
* `Canon.MarkedSurface.ExchangeBox.picCurve`, `Canon.MarkedSurface.ExchangeBox.picHeight`: the
  curves and the heights of a picture.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open _root_.Skein.HalfPlaneBand (pt)

variable {S : MarkedSurface} {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {a b : L.ends}

namespace ExchangeBox

variable (B : ExchangeBox L h a b)

/-- The arc of the end at a window. -/
abbrev idx (_B : ExchangeBox L h a b) (k : Bool) : Fin L.numCurves := (cond k b a).1.1

/-- The side of the end at a window. -/
abbrev side (_B : ExchangeBox L h a b) (k : Bool) : Bool := (cond k b a).1.2

/-- The distance of a parameter from the end at a window. -/
abbrev dist (k : Bool) (t : ℝ) : ℝ := _root_.Skein.KRel.fromEnd (B.side k) t

/-- The parameters in a window. -/
def Win (k : Bool) (i : Fin L.numCurves) (t : ℝ) : Prop :=
  i = B.idx k ∧ B.dist k t ∈ Icc 0 (B.len k)

lemma len_pos (k : Bool) : 0 < B.len k := (B.len_mem k).1

lemma isArc_idx (k : Bool) : L.isArc (B.idx k) = true :=
  CurveDiagram.isArc_of_mem_ends (cond k b a)

lemma dist_dist (k : Bool) (t : ℝ) : B.dist k (B.dist k t) = t :=
  _root_.Skein.KRel.fromEnd_fromEnd _ _

lemma dist_mem_Icc (k : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : B.dist k t ∈ Icc (0 : ℝ) 1 :=
  _root_.Skein.KRel.fromEnd_mem_Icc _ ht

lemma win_mem_Icc {k : Bool} {i : Fin L.numCurves} {t : ℝ} (hw : B.Win k i t) :
    t ∈ Icc (0 : ℝ) 1 := by
  rw [← B.dist_dist k t]
  exact B.dist_mem_Icc k ⟨hw.2.1, hw.2.2.trans (by linarith [(B.len_mem k).2])⟩

lemma win_unique (hab : a ≠ b) {k k' : Bool} {i : Fin L.numCurves} {t : ℝ} (hw : B.Win k i t)
    (hw' : B.Win k' i t) : k = k' := by
  by_contra hne
  have hi : B.idx k = B.idx k' := hw.1.symm.trans hw'.1
  have hs : B.side k = !B.side k' := by
    have hne' : B.side k ≠ B.side k' := by
      intro e
      have h1 : cond k b a = cond k' b a := Subtype.ext (Prod.ext hi e)
      cases k <;> cases k' <;> simp_all
    revert hne'
    cases B.side k <;> cases B.side k' <;> simp
  have h1 := hw.2
  have h2 := hw'.2
  have hl := (B.len_mem k).2
  have hl' := (B.len_mem k').2
  simp only [dist, hs] at h1
  cases he : B.side k' <;> simp [dist, he] at h1 h2 <;> linarith

/-- The switch to the first coordinate of the link. -/
def blend (k : Bool) (τ : ℝ) : ℝ := smoothTransition ((τ / B.len k - 17 / 20) * 10)

/-- The switch to the heights of the link. -/
def switch (k : Bool) (τ : ℝ) : ℝ := smoothTransition ((τ / B.len k - 19 / 20) * 25)

/-- The first coordinate over a window: linear at the end, that of the link at the far side. -/
def pace (k : Bool) (τ : ℝ) : ℝ :=
  18 / 5 / B.len k * τ + B.blend k τ * (B.reach k τ - 18 / 5 / B.len k * τ)

lemma contDiff_blend (k : Bool) : ContDiff ℝ ∞ (B.blend k) :=
  smoothTransition.contDiff.comp
    (((contDiff_id.div_const _).sub contDiff_const).mul contDiff_const)

lemma contDiff_switch (k : Bool) : ContDiff ℝ ∞ (B.switch k) :=
  smoothTransition.contDiff.comp
    (((contDiff_id.div_const _).sub contDiff_const).mul contDiff_const)

lemma contDiffOn_pace (k : Bool) : ContDiffOn ℝ ∞ (B.pace k) (Icc 0 (B.len k)) :=
  (contDiff_const.mul contDiff_id).contDiffOn.add ((B.contDiff_blend k).contDiffOn.mul
    ((B.contDiffOn_reach k).sub (contDiff_const.mul contDiff_id).contDiffOn))

lemma monotoneOn_reach_sub (k : Bool) :
    MonotoneOn (fun τ => B.reach k τ - 18 / 5 / B.len k * τ) (Icc 0 (B.len k)) := by
  have hd := (B.contDiffOn_reach k).differentiableOn (by simp)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    ((hd.sub (differentiableOn_id.const_mul _)).continuousOn)
    ((hd.sub (differentiableOn_id.const_mul _)).mono interior_subset) fun τ hτ => ?_
  rw [interior_Icc] at hτ
  have hn : Icc 0 (B.len k) ∈ nhds τ := Icc_mem_nhds hτ.1 hτ.2
  have h2 := B.derivWithin_reach k τ (Ioo_subset_Icc_self hτ)
  rw [derivWithin_of_mem_nhds hn] at h2
  have h3 := ((hd.differentiableAt hn).hasDerivAt.fun_sub
    ((hasDerivAt_id τ).const_mul (18 / 5 / B.len k))).deriv
  simp only [id_eq, mul_one] at h3
  rw [h3, sub_nonneg, div_le_iff₀ (B.len_pos k)]
  linarith

lemma blend_mono (k : Bool) : Monotone (B.blend k) := fun x y hxy => by
  refine smoothTransition.monotone ?_
  have := div_le_div_of_nonneg_right hxy (B.len_pos k).le
  linarith

lemma reach_sub_nonneg (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k)) :
    0 ≤ B.reach k τ - 18 / 5 / B.len k * τ := by
  simpa [B.reach_zero k] using
    B.monotoneOn_reach_sub k (left_mem_Icc.2 (B.len_pos k).le) hτ hτ.1

lemma monotoneOn_pace_sub (k : Bool) :
    MonotoneOn (fun τ => B.pace k τ - 18 / 5 / B.len k * τ) (Icc 0 (B.len k)) := by
  intro x hx y hy hxy
  simp only [pace, add_sub_cancel_left]
  exact mul_le_mul (B.blend_mono k hxy) (B.monotoneOn_reach_sub k hx hy hxy)
    (B.reach_sub_nonneg k hx) (smoothTransition.nonneg _)

lemma strictMonoOn_pace (k : Bool) : StrictMonoOn (B.pace k) (Icc 0 (B.len k)) := by
  intro x hx y hy hxy
  have h1 := B.monotoneOn_pace_sub k hx hy hxy.le
  have h2 := mul_lt_mul_of_pos_left hxy (div_pos (by norm_num : (0 : ℝ) < 18 / 5) (B.len_pos k))
  simp only at h1
  linarith

lemma derivWithin_pace_pos (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k)) :
    0 < derivWithin (B.pace k) (Icc 0 (B.len k)) τ := by
  have h1 := (B.monotoneOn_pace_sub k).derivWithin_nonneg (x := τ)
  have h3 := (((B.contDiffOn_pace k).differentiableOn (by simp) τ hτ).hasDerivWithinAt.fun_sub
    ((hasDerivWithinAt_id τ _).const_mul (18 / 5 / B.len k))).derivWithin
      (uniqueDiffOn_Icc (B.len_pos k) τ hτ)
  simp only [id_eq, mul_one] at h3
  rw [h3] at h1
  linarith [div_pos (by norm_num : (0 : ℝ) < 18 / 5) (B.len_pos k)]

lemma pace_zero (k : Bool) : B.pace k 0 = 0 := by simp [pace, B.reach_zero k]

lemma pace_eq_linear (k : Bool) {τ : ℝ} (hτ : τ ≤ 17 / 20 * B.len k) :
    B.pace k τ = 18 / 5 / B.len k * τ := by
  have : τ / B.len k ≤ 17 / 20 := by rwa [div_le_iff₀ (B.len_pos k)]
  simp [pace, blend, smoothTransition.zero_of_nonpos
    (show (τ / B.len k - 17 / 20) * 10 ≤ 0 by linarith)]

lemma pace_eq_reach (k : Bool) {τ : ℝ} (hτ : 19 / 20 * B.len k ≤ τ) :
    B.pace k τ = B.reach k τ := by
  have : 19 / 20 ≤ τ / B.len k := by rwa [le_div_iff₀ (B.len_pos k)]
  simp [pace, blend, smoothTransition.one_of_one_le
    (show 1 ≤ (τ / B.len k - 17 / 20) * 10 by linarith)]

lemma switch_eq_zero (k : Bool) {τ : ℝ} (hτ : τ ≤ 19 / 20 * B.len k) : B.switch k τ = 0 := by
  have : τ / B.len k ≤ 19 / 20 := by rwa [div_le_iff₀ (B.len_pos k)]
  exact smoothTransition.zero_of_nonpos (by linarith)

lemma switch_eq_one (k : Bool) {τ : ℝ} (hτ : 99 / 100 * B.len k ≤ τ) : B.switch k τ = 1 := by
  have : 99 / 100 ≤ τ / B.len k := by rwa [le_div_iff₀ (B.len_pos k)]
  exact smoothTransition.one_of_one_le (by linarith)

lemma pace_mem (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k)) : B.pace k τ ∈ Icc (0 : ℝ) 4 := by
  constructor
  · rw [← B.pace_zero k]
    exact (B.strictMonoOn_pace k).monotoneOn (left_mem_Icc.2 (B.len_pos k).le) hτ hτ.1
  · rw [← B.reach_len k, ← B.pace_eq_reach k (by linarith [B.len_pos k] :
      19 / 20 * B.len k ≤ B.len k)]
    exact (B.strictMonoOn_pace k).monotoneOn hτ (right_mem_Icc.2 (B.len_pos k).le) hτ.2

lemma linear_le_pace (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k)) :
    18 / 5 / B.len k * τ ≤ B.pace k τ :=
  le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (B.reach_sub_nonneg k hτ))

lemma lt_pace (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k)) (h' : 5 / 6 * B.len k < τ) :
    3 < B.pace k τ := by
  refine lt_of_lt_of_le ?_ (B.linear_le_pace k hτ)
  rw [div_mul_eq_mul_div, lt_div_iff₀ (B.len_pos k)]
  linarith

lemma pace_le (k : Bool) {τ : ℝ} (h' : τ ≤ 5 / 6 * B.len k) : B.pace k τ ≤ 3 := by
  rw [B.pace_eq_linear k (by linarith [B.len_pos k]), div_mul_eq_mul_div,
    div_le_iff₀ (B.len_pos k)]
  linarith

lemma lt_of_pace_lt (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k)) (h' : B.pace k τ < 3) :
    τ < 5 / 6 * B.len k := by
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with e | hlt
  · rw [B.pace_eq_linear k (by linarith [B.len_pos k]), ← e] at h'
    rw [div_mul_eq_mul_div, div_lt_iff₀ (B.len_pos k)] at h'
    linarith
  · linarith [B.lt_pace k hτ hlt]

/-- The point of a picture over a window. -/
def picPoint (P : BoxPicture) (k : Bool) (τ : ℝ) : S.carrier :=
  B.chart (pt (B.pace k τ) (B.pace k τ * P.slope k (B.pace k τ)))

/-- The height of a picture over a window. -/
def picLevel (r : ℝ) (P : BoxPicture) (k : Bool) (τ : ℝ) : ℝ :=
  4 * r * P.height k (B.pace k τ) +
    B.switch k τ * h (B.idx k) (_root_.Skein.KRel.fromEnd (B.side k) τ)

open Classical in
/-- The curves of a picture. -/
def picCurve (P : BoxPicture) (i : Fin L.numCurves) (t : ℝ) : S.carrier :=
  if B.Win false i t then B.picPoint P false (B.dist false t)
  else if B.Win true i t then B.picPoint P true (B.dist true t)
  else L.curve i t

open Classical in
/-- The heights of a picture. -/
def picHeight (r : ℝ) (P : BoxPicture) (i : Fin L.numCurves) (t : ℝ) : ℝ :=
  if B.Win false i t then B.picLevel r P false (B.dist false t)
  else if B.Win true i t then B.picLevel r P true (B.dist true t)
  else h i t

lemma picCurve_win (hab : a ≠ b) (P : BoxPicture) {k : Bool} {i : Fin L.numCurves} {t : ℝ}
    (hw : B.Win k i t) : B.picCurve P i t = B.picPoint P k (B.dist k t) := by
  unfold picCurve
  cases k
  · rw [if_pos hw]
  · rw [if_neg fun hf => Bool.false_ne_true (B.win_unique hab hf hw), if_pos hw]

lemma picHeight_win (hab : a ≠ b) (r : ℝ) (P : BoxPicture) {k : Bool} {i : Fin L.numCurves}
    {t : ℝ} (hw : B.Win k i t) : B.picHeight r P i t = B.picLevel r P k (B.dist k t) := by
  unfold picHeight
  cases k
  · rw [if_pos hw]
  · rw [if_neg fun hf => Bool.false_ne_true (B.win_unique hab hf hw), if_pos hw]

lemma picCurve_out (P : BoxPicture) {i : Fin L.numCurves} {t : ℝ}
    (hn : ∀ k, ¬B.Win k i t) : B.picCurve P i t = L.curve i t := by
  rw [picCurve, if_neg (hn false), if_neg (hn true)]

lemma picHeight_out (r : ℝ) (P : BoxPicture) {i : Fin L.numCurves} {t : ℝ}
    (hn : ∀ k, ¬B.Win k i t) : B.picHeight r P i t = h i t := by
  rw [picHeight, if_neg (hn false), if_neg (hn true)]

lemma picPoint_eq_curve (P : BoxPicture) (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k))
    (hp : B.pace k τ = B.reach k τ)
    (hs : B.pace k τ = 0 ∨ P.slope k (B.pace k τ) = cond k 1 (-1)) :
    B.picPoint P k τ =
      L.curve (B.idx k) (_root_.Skein.KRel.fromEnd (B.side k) τ) := by
  rw [B.curve_eq k τ hτ, picPoint, hp]
  rcases hs with h0 | h1
  · rw [hp] at h0
    simp [h0]
  · rw [hp] at h1
    rw [h1, mul_comm]

lemma picPoint_eq_curve_of_le (P : BoxPicture) (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k))
    (h' : 19 / 20 * B.len k ≤ τ) :
    B.picPoint P k τ =
      L.curve (B.idx k) (_root_.Skein.KRel.fromEnd (B.side k) τ) := by
  refine B.picPoint_eq_curve P k hτ (B.pace_eq_reach k h') (.inr (P.slope_far k _ ?_))
  linarith [B.lt_pace k hτ (by linarith [B.len_pos k])]

lemma picLevel_eq_of_le (r : ℝ) (P : BoxPicture) (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k))
    (h' : 99 / 100 * B.len k ≤ τ) :
    B.picLevel r P k τ = h (B.idx k) (_root_.Skein.KRel.fromEnd (B.side k) τ) := by
  have hl := B.len_pos k
  rw [picLevel, B.switch_eq_one k h',
    P.height_far k _ (by linarith [B.lt_pace k hτ (by linarith)])]
  ring

/-- Outside the windows before `19 / 20` of them the curves are those of the link. -/
lemma picCurve_eq_curve (hab : a ≠ b) (P : BoxPicture) {i : Fin L.numCurves} {t : ℝ}
    (hf : ∀ k, B.Win k i t → 19 / 20 * B.len k ≤ B.dist k t) :
    B.picCurve P i t = L.curve i t := by
  by_cases hw : ∃ k, B.Win k i t
  · obtain ⟨k, hk⟩ := hw
    rw [B.picCurve_win hab P hk, B.picPoint_eq_curve_of_le P k hk.2 (hf k hk), ← hk.1,
      show _root_.Skein.KRel.fromEnd (B.side k) (B.dist k t) = t from B.dist_dist k t]
  · exact B.picCurve_out P (not_exists.1 hw)

/-- Outside the windows before `99 / 100` of them the heights are those of the link. -/
lemma picHeight_eq_height (hab : a ≠ b) (r : ℝ) (P : BoxPicture) {i : Fin L.numCurves} {t : ℝ}
    (hf : ∀ k, B.Win k i t → 99 / 100 * B.len k ≤ B.dist k t) :
    B.picHeight r P i t = h i t := by
  by_cases hw : ∃ k, B.Win k i t
  · obtain ⟨k, hk⟩ := hw
    rw [B.picHeight_win hab r P hk, B.picLevel_eq_of_le r P k hk.2 (hf k hk), ← hk.1,
      show _root_.Skein.KRel.fromEnd (B.side k) (B.dist k t) = t from B.dist_dist k t]
  · exact B.picHeight_out r P (not_exists.1 hw)

/-- At the ends the curves are those of the link. -/
lemma picCurve_endParam (hab : a ≠ b) (P : BoxPicture) (i : Fin L.numCurves) (e : Bool) :
    B.picCurve P i (endParam e) = L.curve i (endParam e) := by
  by_cases hw : ∃ k, B.Win k i (endParam e)
  · obtain ⟨k, hk⟩ := hw
    have h0 : B.dist k (endParam e) = 0 := by
      have h1 := hk.2.2.trans (B.len_mem k).2
      revert h1
      simp only [dist]
      cases B.side k <;> cases e <;> simp [endParam] <;> linarith
    have he : _root_.Skein.KRel.fromEnd (B.side k) 0 = endParam e := by
      rw [← h0]
      exact B.dist_dist k _
    rw [B.picCurve_win hab P hk, h0, B.picPoint_eq_curve P k (left_mem_Icc.2 (B.len_pos k).le)
      (by rw [B.pace_zero k, B.reach_zero k]) (.inl (B.pace_zero k)), ← hk.1, he]
  · exact B.picCurve_out P (not_exists.1 hw)

end ExchangeBox

end Canon.MarkedSurface

end
