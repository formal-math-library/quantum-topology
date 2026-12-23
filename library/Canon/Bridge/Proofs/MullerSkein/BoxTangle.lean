import Canon.Bridge.Proofs.MullerSkein.BoxWindow

/-!
# The tangle of a picture in a box

For heights and a width which are valid for a link, every picture in a box at two of its ends
gives a tangle: the vertical bands over the curves of the picture at its heights.  A smooth path
of pictures gives an isotopy of these tangles.

## Main definitions and results

* `Canon.MarkedSurface.ExchangeBox.picTangle`: the tangle of a picture;
* `Canon.MarkedSurface.ExchangeBox.isotopicB_picTangle`: paths of pictures give isotopies.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open ShiftBoxes (loopOf arcOf loopOf_isArc arcOf_isArc LoopIndex ArcIndex)
open _root_.Skein.HalfPlaneBand (pt pt_val_zero pt_val_one pt_eq_iff)

variable {S : MarkedSurface} {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} {a b : L.ends}

namespace ExchangeBox

variable (B : ExchangeBox L h a b)

lemma pt_pace_val (P : BoxPicture) (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k)) :
    (pt (B.pace k τ) (B.pace k τ * P.slope k (B.pace k τ))).1 0 = B.pace k τ ∧
      (pt (B.pace k τ) (B.pace k τ * P.slope k (B.pace k τ))).1 1 =
        B.pace k τ * P.slope k (B.pace k τ) :=
  ⟨by rw [pt_val_zero, max_eq_left (B.pace_mem k hτ).1], pt_val_one _ _⟩

lemma picPoint_mem_box (P : BoxPicture) (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k)) :
    B.picPoint P k τ ∈ B.chart '' {x | x.1 0 ≤ 4 ∧ |x.1 1| ≤ 8} := by
  obtain ⟨e0, e1⟩ := B.pt_pace_val P k hτ
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · rw [e0]; exact (B.pace_mem k hτ).2
  · rw [e1, abs_mul, abs_of_nonneg (B.pace_mem k hτ).1]
    have := mul_le_mul (B.pace_mem k hτ).2 (P.abs_slope_le k (B.pace k τ)) (abs_nonneg _)
      (by norm_num)
    linarith

lemma switch_eq_zero_of_pace (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k))
    (hx : B.pace k τ < 3) : B.switch k τ = 0 :=
  B.switch_eq_zero k (by linarith [B.lt_of_pace_lt k hτ hx, B.len_pos k])

lemma abs_picLevel_le (h0 : 0 ≤ r) (hr : r ≤ 1 / 4) (P : BoxPicture) (k : Bool) {τ : ℝ}
    (hτ : τ ∈ Icc 0 (B.len k)) : |B.picLevel r P k τ| ≤ 2 := by
  rcases lt_or_ge (B.pace k τ) 3 with hx | hx
  · rw [picLevel, B.switch_eq_zero_of_pace k hτ hx, zero_mul, add_zero, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 4 * r)]
    have := mul_le_mul (by linarith : 4 * r ≤ 1) (P.abs_height_le k (B.pace k τ)) (abs_nonneg _)
      zero_le_one
    linarith
  · rw [picLevel, P.height_far k _ (by linarith), mul_zero, zero_add, abs_mul]
    have h1 : |B.switch k τ| ≤ 1 := by
      rw [switch, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have := mul_le_mul h1 (B.height_window k τ hτ) (abs_nonneg _) zero_le_one
    linarith

/-- Meeting points of the curves of a picture, one of them on an arc, have heights more than a
width apart, except equal parameters. -/
theorem picture_separated (hab : a ≠ b) (H : IsLiftHeight L h r) (hr : r ≤ 1 / 4)
    (P : BoxPicture) {i j : Fin L.numCurves} {s t : ℝ} (hi : L.isArc i = true)
    (hs : s ∈ paramDomain (L.isArc i)) (ht : t ∈ paramDomain (L.isArc j))
    (e : B.picCurve P i s = B.picCurve P j t) :
    (i = j ∧ t = s) ∨ r + r < |B.picHeight r P i s - B.picHeight r P j t| := by
  have h0 := H.width_pos
  have mixed : ∀ {k : Bool} {i j : Fin L.numCurves} {s t : ℝ}, B.Win k i s →
      t ∈ paramDomain (L.isArc j) → (∀ k', ¬B.Win k' j t) →
      B.picCurve P i s = B.picCurve P j t →
      r + r < |B.picHeight r P i s - B.picHeight r P j t| := by
    intro k i j s t hk ht hn e
    rw [B.picCurve_win hab P hk, B.picCurve_out P hn] at e
    rw [B.picHeight_win hab r P hk, B.picHeight_out r P hn]
    rcases B.height_other j t ht (e ▸ B.picPoint_mem_box P k hk.2) with
      ⟨k', rfl, τ, hτ, rfl⟩ | h5
    · exact absurd ⟨rfl, by rw [B.dist_dist]; exact hτ⟩ (hn k')
    · have h2 := B.abs_picLevel_le h0.le hr P k hk.2
      have h3 := abs_sub_abs_le_abs_sub (h j t) (B.picLevel r P k (B.dist k s))
      rw [abs_sub_comm (h j t)] at h3
      linarith
  by_cases hs' : ∃ k, B.Win k i s <;> by_cases ht' : ∃ k, B.Win k j t
  · obtain ⟨k, hk⟩ := hs'
    obtain ⟨k', hk'⟩ := ht'
    rw [B.picCurve_win hab P hk, B.picCurve_win hab P hk'] at e
    rw [B.picHeight_win hab r P hk, B.picHeight_win hab r P hk']
    obtain ⟨ex, ey⟩ := pt_eq_iff.1 (B.injective_chart e)
    rw [max_eq_left (B.pace_mem k hk.2).1, max_eq_left (B.pace_mem k' hk'.2).1] at ex
    by_cases hkk : k = k'
    · subst hkk
      refine .inl ⟨hk.1.trans hk'.1.symm, ?_⟩
      rw [← B.dist_dist k t, ← (B.strictMonoOn_pace k).injOn hk.2 hk'.2 ex, B.dist_dist]
    · have hd : B.pace k (B.dist k s) = 0 ∨ P.slope k (B.pace k (B.dist k s)) =
          P.slope k' (B.pace k (B.dist k s)) := by
        rw [← ex] at ey
        exact (mul_eq_mul_left_iff.1 ey).symm
      have hsep : 1 / 2 < |P.height k (B.pace k (B.dist k s)) -
          P.height k' (B.pace k (B.dist k s))| := by
        have := P.separated _ (B.pace_mem k hk.2)
        cases k <;> cases k' <;> first | exact absurd rfl hkk | skip
        · exact this hd
        · rw [abs_sub_comm]
          exact this (hd.imp_right Eq.symm)
      have hx : B.pace k (B.dist k s) < 29 / 10 := by
        by_contra hx
        rw [not_lt] at hx
        rcases hd with h' | h'
        · linarith
        · rw [P.slope_far k _ hx, P.slope_far k' _ hx] at h'
          cases k <;> cases k' <;> first | exact hkk rfl | norm_num at h'
      refine .inr ?_
      rw [picLevel, picLevel, B.switch_eq_zero_of_pace k hk.2 (by linarith),
        B.switch_eq_zero_of_pace k' hk'.2 (by linarith [ex]), ← ex,
        show ∀ x y u v : ℝ, 4 * r * x + 0 * u - (4 * r * y + 0 * v) = 4 * r * (x - y) from
          fun x y u v => by ring, abs_mul, abs_of_pos (by linarith : 0 < 4 * r)]
      nlinarith
  · obtain ⟨k, hk⟩ := hs'
    exact .inr (mixed hk ht (not_exists.1 ht') e)
  · obtain ⟨k, hk⟩ := ht'
    rw [abs_sub_comm]
    exact .inr (mixed hk hs (not_exists.1 hs') e.symm)
  · rw [B.picCurve_out P (not_exists.1 hs'), B.picCurve_out P (not_exists.1 ht')] at e
    rw [B.picHeight_out r P (not_exists.1 hs'), B.picHeight_out r P (not_exists.1 ht')]
    rcases H.separated hs ht e with ⟨hij, -, -, hst⟩ | hg
    · exact .inl ⟨hij, hst hi⟩
    · exact .inr hg

lemma picCurve_loop (P : BoxPicture) {i : Fin L.numCurves} (hi : L.isArc i = false) (t : ℝ) :
    B.picCurve P i t = L.curve i t :=
  B.picCurve_out P fun k hk => by
    have := B.isArc_idx k
    rw [← hk.1, hi] at this
    exact Bool.false_ne_true this

lemma picHeight_loop (P : BoxPicture) {i : Fin L.numCurves} (hi : L.isArc i = false) (t : ℝ) :
    B.picHeight r P i t = h i t :=
  B.picHeight_out r P fun k hk => by
    have := B.isArc_idx k
    rw [← hk.1, hi] at this
    exact Bool.false_ne_true this

/-- The arcs of a picture are on the boundary exactly at their ends. -/
lemma picCurve_mem_boundary_iff (hS : S.BoundaryMarked) (hab : a ≠ b) (P : BoxPicture)
    {i : Fin L.numCurves} {t : ℝ} (hi : L.isArc i = true) (ht : t ∈ Icc (0 : ℝ) 1) :
    B.picCurve P i t ∈ (𝓡∂ 2).boundary S.carrier ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun hb => ?_, fun ht' => ?_⟩
  · by_cases hw : ∃ k, B.Win k i t
    · obtain ⟨k, hk⟩ := hw
      rw [B.picCurve_win hab P hk, picPoint, B.mem_boundary_iff,
        (B.pt_pace_val P k hk.2).1, ← B.pace_zero k] at hb
      have h0 := (B.strictMonoOn_pace k).injOn hk.2 (left_mem_Icc.2 (B.len_pos k).le) hb
      rw [← B.dist_dist k t, h0]
      cases he : B.side k <;> simp [dist, he]
    · rw [B.picCurve_out P (not_exists.1 hw)] at hb
      exact (IsLiftHeight.curve_mem_boundary_iff hS L hi ht).1 hb
  · obtain ⟨e, rfl⟩ : ∃ e, t = endParam e := by
      rcases ht' with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    rw [B.picCurve_endParam hab]
    exact (IsLiftHeight.curve_mem_boundary_iff hS L hi ht).2 ht'

lemma contDiff_dist (k : Bool) : ContDiff ℝ ∞ (B.dist k) := by
  show ContDiff ℝ ∞ (_root_.Skein.KRel.fromEnd (B.side k))
  cases B.side k
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

lemma contMDiffOn_picPoint {P : ℝ → BoxPicture} (k : Bool)
    (hP : ContDiff ℝ ∞ fun q : ℝ × ℝ => (P q.1).slope k q.2) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => B.picPoint (P q.1) k (B.dist k q.2))
      (univ ×ˢ {t | B.dist k t ∈ Icc 0 (B.len k)}) := by
  have hx : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.pace k (B.dist k q.2))
      (univ ×ˢ {t | B.dist k t ∈ Icc 0 (B.len k)}) :=
    (B.contDiffOn_pace k).comp ((B.contDiff_dist k).comp contDiff_snd).contDiffOn
      fun q hq => hq.2
  have hy := hx.mul (hP.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hx))
  exact B.contMDiff_chart.comp_contMDiffOn
    (_root_.Skein.HalfPlaneBand.contMDiffOn_pt hx hy fun q hq => (B.pace_mem k hq.2).1)

lemma contDiffOn_picLevel (H : IsLiftHeight L h r) {P : ℝ → BoxPicture} (k : Bool)
    (hP : ContDiff ℝ ∞ fun q : ℝ × ℝ => (P q.1).height k q.2) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.picLevel r (P q.1) k (B.dist k q.2))
      (univ ×ˢ {t | B.dist k t ∈ Icc 0 (B.len k)}) := by
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => B.dist k q.2 := (B.contDiff_dist k).comp contDiff_snd
  have hx : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.pace k (B.dist k q.2))
      (univ ×ˢ {t | B.dist k t ∈ Icc 0 (B.len k)}) :=
    (B.contDiffOn_pace k).comp hd.contDiffOn fun q hq => hq.2
  have hh : ContDiffOn ℝ ∞ (h (B.idx k)) (Icc 0 1) := by
    have := H.contDiffOn (B.idx k)
    rwa [B.isArc_idx k] at this
  exact ((contDiffOn_const.mul (hP.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hx))).add
    (((B.contDiff_switch k).comp hd).contDiffOn.mul (hh.comp
      ((B.contDiff_dist k).comp hd).contDiffOn fun q hq =>
        B.dist_mem_Icc k ⟨hq.2.1, hq.2.2.trans (by linarith [(B.len_mem k).2])⟩)))

/-- Before the far end of a window, a parameter of the arc is in the window. -/
lemma win_of_dist_lt {k : Bool} {i : Fin L.numCurves} {t : ℝ} (hik : i = B.idx k)
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : B.dist k t < B.len k) : B.Win k i t :=
  ⟨hik, (B.dist_mem_Icc k ht).1, hd.le⟩

lemma window_mem_nhdsWithin {k : Bool} {t : ℝ} (hd : B.dist k t < B.len k) :
    {t | B.dist k t ∈ Icc 0 (B.len k)} ∈ 𝓝[Icc (0 : ℝ) 1] t := by
  filter_upwards [self_mem_nhdsWithin, ((B.contDiff_dist k).continuous.continuousAt.eventually
    (gt_mem_nhds hd)).filter_mono nhdsWithin_le_nhds] with p hp hp'
  exact ⟨(B.dist_mem_Icc k hp).1, hp'.le⟩

/-- A parameter not before the far end of a window is near such parameters only. -/
lemma eventually_far {i : Fin L.numCurves} {t : ℝ}
    (hf : ∀ k, i = B.idx k → B.len k ≤ B.dist k t) :
    ∀ᶠ p in 𝓝 t, ∀ k, B.Win k i p → 99 / 100 * B.len k ≤ B.dist k p := by
  refine eventually_all.2 fun k => ?_
  by_cases hik : i = B.idx k
  · filter_upwards [(B.contDiff_dist k).continuous.continuousAt.eventually
      (lt_mem_nhds (by linarith [B.len_pos k, hf k hik] : 99 / 100 * B.len k < B.dist k t))]
      with p hp _
    exact hp.le
  · exact Eventually.of_forall fun p hw => absurd hw.1 hik

/-- Along a smooth path of pictures the curves are smooth. -/
theorem contMDiffOn_picCurve (hab : a ≠ b) {P : ℝ → BoxPicture}
    (hP : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => (P q.1).slope k q.2) {i : Fin L.numCurves}
    (hi : L.isArc i = true) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => B.picCurve (P q.1) i q.2)
      (univ ×ˢ Icc 0 1) := by
  intro q hq
  by_cases hA : ∃ k, i = B.idx k ∧ B.dist k q.2 < B.len k
  · obtain ⟨k, hik, hd⟩ := hA
    have hmem : (univ : Set ℝ) ×ˢ {t | B.dist k t ∈ Icc 0 (B.len k)} ∈
        𝓝[univ ×ˢ Icc (0 : ℝ) 1] q := by
      rw [show q = (q.1, q.2) from rfl, nhdsWithin_prod_eq]
      exact prod_mem_prod self_mem_nhdsWithin (B.window_mem_nhdsWithin hd)
    have hw := B.win_of_dist_lt hik hq.2 hd
    refine ((B.contMDiffOn_picPoint k (hP k) q ⟨trivial, hw.2⟩).mono_of_mem_nhdsWithin
      hmem).congr_of_eventuallyEq ?_ (B.picCurve_win hab _ hw)
    filter_upwards [hmem] with p hp
    exact B.picCurve_win hab _ ⟨hik, hp.2⟩
  · simp only [not_exists, not_and, not_lt] at hA
    have hL := L.isTransverse.contMDiffOn i
    rw [hi] at hL
    refine ((hL.comp (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn (fun p hp => hp.2)) q
      hq).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [((continuous_snd (X := ℝ)).continuousAt.eventually
        (B.eventually_far hA)).filter_mono nhdsWithin_le_nhds] with p hp
      exact B.picCurve_eq_curve hab _ fun k hk => by linarith [hp k hk, B.len_pos k]
    · exact B.picCurve_eq_curve hab _ fun k hk => by linarith [hA k hk.1, B.len_pos k]

/-- Along a smooth path of pictures the heights are smooth. -/
theorem contDiffOn_picHeight (hab : a ≠ b) (H : IsLiftHeight L h r) {P : ℝ → BoxPicture}
    (hP : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => (P q.1).height k q.2) {i : Fin L.numCurves}
    (hi : L.isArc i = true) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.picHeight r (P q.1) i q.2) (univ ×ˢ Icc 0 1) := by
  intro q hq
  by_cases hA : ∃ k, i = B.idx k ∧ B.dist k q.2 < B.len k
  · obtain ⟨k, hik, hd⟩ := hA
    have hmem : (univ : Set ℝ) ×ˢ {t | B.dist k t ∈ Icc 0 (B.len k)} ∈
        𝓝[univ ×ˢ Icc (0 : ℝ) 1] q := by
      rw [show q = (q.1, q.2) from rfl, nhdsWithin_prod_eq]
      exact prod_mem_prod self_mem_nhdsWithin (B.window_mem_nhdsWithin hd)
    have hw := B.win_of_dist_lt hik hq.2 hd
    refine ((B.contDiffOn_picLevel H k (hP k) q ⟨trivial, hw.2⟩).mono_of_mem_nhdsWithin
      hmem).congr_of_eventuallyEq ?_ (B.picHeight_win hab _ _ hw)
    filter_upwards [hmem] with p hp
    exact B.picHeight_win hab _ _ ⟨hik, hp.2⟩
  · simp only [not_exists, not_and, not_lt] at hA
    have hh := H.contDiffOn i
    rw [hi] at hh
    refine ((hh.comp contDiff_snd.contDiffOn (fun p hp => hp.2)) q
      hq).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [((continuous_snd (X := ℝ)).continuousAt.eventually
        (B.eventually_far hA)).filter_mono nhdsWithin_le_nhds] with p hp
      exact B.picHeight_eq_height hab _ _ hp
    · exact B.picHeight_eq_height hab _ _ fun k hk => by linarith [hA k hk.1, B.len_pos k]

lemma hasDerivAt_dist (k : Bool) (t : ℝ) :
    HasDerivAt (B.dist k) (cond (B.side k) (-1) 1) t := by
  show HasDerivAt (_root_.Skein.KRel.fromEnd (B.side k)) _ t
  cases B.side k
  · exact hasDerivAt_id t
  · exact (hasDerivAt_id t).const_sub 1

/-- The arcs of a picture are immersed. -/
theorem mfderivWithin_picCurve_ne (hab : a ≠ b) (P : BoxPicture) {i : Fin L.numCurves} {t : ℝ}
    (hi : L.isArc i = true) (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (B.picCurve P i) (Icc 0 1) t ≠ 0 := by
  by_cases hA : ∃ k, i = B.idx k ∧ B.dist k t < B.len k
  · obtain ⟨k, hik, hd⟩ := hA
    have hw := B.win_of_dist_lt hik ht hd
    set T := {t | B.dist k t ∈ Icc 0 (B.len k)}
    have hx : HasDerivWithinAt (fun p => B.pace k (B.dist k p))
        (derivWithin (B.pace k) (Icc 0 (B.len k)) (B.dist k t) * cond (B.side k) (-1) 1) T t :=
      ((B.contDiffOn_pace k).differentiableOn (by simp) _ hw.2).hasDerivWithinAt.comp t
        (B.hasDerivAt_dist k t).hasDerivWithinAt fun p hp => hp
    have hy := hx.fun_mul (((P.contDiff_slope k).differentiable (by simp)
      (B.pace k (B.dist k t))).hasDerivAt.comp_hasDerivWithinAt t hx)
    have hD := (B.contMDiff_chart.mdifferentiableAt (x := pt (B.pace k (B.dist k t))
        (B.pace k (B.dist k t) * P.slope k (B.pace k (B.dist k t)))) (by simp)).hasMFDerivAt
      |>.comp_hasMFDerivWithinAt t
      (_root_.Skein.HalfPlaneBand.hasMFDerivWithinAt_pt (p := t) hw.2 hx.hasFDerivWithinAt
        hy.hasFDerivWithinAt fun p hp => (B.pace_mem k hp).1)
    have hD' := (hD.mono_of_mem_nhdsWithin (B.window_mem_nhdsWithin hd)).congr_of_eventuallyEq
      (f₁ := B.picCurve P i) (by
        filter_upwards [B.window_mem_nhdsWithin hd] with p hp
        exact B.picCurve_win hab P ⟨hik, hp⟩) (B.picCurve_win hab P hw)
    rw [hD'.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_Icc zero_lt_one t ht))]
    intro h0
    obtain ⟨A, hA', -⟩ := B.preserves_chart (pt (B.pace k (B.dist k t))
      (B.pace k (B.dist k t) * P.slope k (B.pace k (B.dist k t))))
    have h1 := DFunLike.congr_fun h0 (1 : ℝ)
    have h2 := (map_eq_zero_iff A A.injective).1 ((hA' _).trans h1)
    have h4 : derivWithin (B.pace k) (Icc 0 (B.len k)) (B.dist k t) *
        cond (B.side k) (-1) 1 = 0 := by
      have h3 := (_root_.Skein.HalfPlaneBand.planeMap_apply_zero (E' := ℝ) _ _ (1 : ℝ)).symm.trans
        (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2)
      rw [ContinuousLinearMap.toSpanSingleton_apply_one] at h3
      exact h3.trans (PiLp.zero_apply _ _)
    rcases mul_eq_zero.1 h4 with h3 | h3
    · exact (B.derivWithin_pace_pos k hw.2).ne' h3
    · revert h3
      cases B.side k <;> norm_num
  · simp only [not_exists, not_and, not_lt] at hA
    have hev : B.picCurve P i =ᶠ[𝓝[Icc (0 : ℝ) 1] t] L.curve i := by
      filter_upwards [(B.eventually_far hA).filter_mono nhdsWithin_le_nhds] with p hp
      exact B.picCurve_eq_curve hab P fun k hk => by linarith [hp k hk, B.len_pos k]
    rw [hev.mfderivWithin_eq (B.picCurve_eq_curve hab P fun k hk => by
      linarith [hA k hk.1, B.len_pos k])]
    intro h0
    refine L.isTransverse.2.2.1 i t (by rw [hi]; exact ht) ?_
    rw [curveVelocityWithin, hi]
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (L.curve i) (Icc 0 1) t (1 : ℝ) = 0
    rw [h0]
    rfl

/-- The bands with ends of a picture. -/
abbrev picArc (r : ℝ) (P : BoxPicture) (j : Fin (Fintype.card (ArcIndex L))) :
    ℝ × ℝ → S.carrier × ℝ :=
  _root_.Skein.verticalBand (B.picCurve P (arcOf L j)) (B.picHeight r P (arcOf L j)) r

/-- The bands of a picture parametrise a tangle with ends over the marked points. -/
theorem isTangleParam_pic (hS : S.BoundaryMarked) (hab : a ≠ b) (H : IsLiftHeight L h r)
    (hr : r ≤ 1 / 4) (P : BoxPicture) :
    _root_.Skein.IsTangleParam (𝓡∂ 2) (S.marked : Set S.carrier) (liftLoop L h r)
      (B.picArc r P) := by
  have hdom : ∀ j {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ∈ paramDomain (L.isArc (arcOf L j)) :=
    fun j _ => IsLiftHeight.mem_icc_param L j
  have hsep := fun j {i : Fin L.numCurves} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) =>
    B.picture_separated hab H hr P (i := arcOf L j) (j := i) (s := s) (t := t)
      (arcOf_isArc L j) (hdom j hs)
  have hincl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => ((0 : ℝ), t) :=
    contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)
  refine _root_.Skein.isTangleParam_verticalArcs (I := 𝓡∂ 2) (H.isTangleParam hS).1.1 ?_ ?_ ?_ ?_
    (fun _ => H.width_pos) ?_ ?_ ?_ ?_
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨i, s, σ, hσ, rfl⟩ hmem
    replace hσ : σ ∈ Icc (-1 : ℝ) 1 := abs_le.1 hσ
    obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 hmem
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    have hl := loopOf_isArc L i
    rw [← B.picCurve_loop P hl] at e1
    rw [← B.picHeight_loop P hl] at e2
    rcases hsep j hp.1 (IsLiftHeight.mem_univ_param L i s) e1 with ⟨hij, -⟩ | hg
    · rw [← hij, arcOf_isArc] at hl
      exact Bool.false_ne_true hl.symm
    · exact absurd (_root_.Skein.abs_sub_le_of_verticalArc_eq H.width_pos.le H.width_pos.le hp.2
        hσ e2) (not_le.2 hg)
  · exact fun j => (B.contMDiffOn_picCurve hab (P := fun _ => P)
      (fun k => (P.contDiff_slope k).comp contDiff_snd) (arcOf_isArc L j)).comp
      hincl.contMDiffOn fun t ht => ⟨trivial, ht⟩
  · exact fun j t ht => B.mfderivWithin_picCurve_ne hab P (arcOf_isArc L j) ht
  · exact fun j => (B.contDiffOn_picHeight hab H (P := fun _ => P)
      (fun k => (P.contDiff_height k).comp contDiff_snd) (arcOf_isArc L j)).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn fun t ht => ⟨trivial, ht⟩
  · intro j j' t ht t' ht' e
    rcases hsep j ht (hdom j' ht') e with ⟨hij, htt⟩ | hg
    · exact .inl ⟨IsLiftHeight.arcOf_injective L hij, htt.symm⟩
    · exact .inr hg
  · exact fun j t ht => B.picCurve_mem_boundary_iff hS hab P (arcOf_isArc L j) ht
  · intro j
    exact ⟨B.picCurve_endParam hab P (arcOf L j) false ▸
        L.isTransverse.end_mem_marked (arcOf_isArc L j) false,
      B.picCurve_endParam hab P (arcOf L j) true ▸
        L.isTransverse.end_mem_marked (arcOf_isArc L j) true⟩
  · intro j j' t ht t' ht' hcomp
    have hI : ∀ {x : ℝ}, x ∈ ({0, 1} : Set ℝ) → x ∈ Icc (0 : ℝ) 1 := by
      rintro x (rfl | rfl) <;> simp
    have hmem : ∀ j, ∀ x ∈ ({0, 1} : Set ℝ), B.picCurve P (arcOf L j) x ∈ S.marked := by
      rintro j x (rfl | rfl)
      · exact B.picCurve_endParam hab P (arcOf L j) false ▸
          L.isTransverse.end_mem_marked (arcOf_isArc L j) false
      · exact B.picCurve_endParam hab P (arcOf L j) true ▸
          L.isTransverse.end_mem_marked (arcOf_isArc L j) true
    have e : B.picCurve P (arcOf L j) t = B.picCurve P (arcOf L j') t' := by
      have h1 := mem_connectedComponentIn (F := (S.marked : Set S.carrier)) (hmem j t ht)
      rw [hcomp] at h1
      by_contra hne
      exact IsPreconnected.infinite_of_nontrivial isPreconnected_connectedComponentIn
        ⟨_, h1, _, mem_connectedComponentIn (hmem j' t' ht'), hne⟩
        (S.marked.finite_toSet.subset (connectedComponentIn_subset _ _))
    rcases hsep j (hI ht) (hdom j' (hI ht')) e with ⟨hij, htt⟩ | hg
    · exact .inl ⟨IsLiftHeight.arcOf_injective L hij, htt.symm⟩
    · exact .inr hg

/-- The tangle of a picture. -/
def picTangle (hS : S.BoundaryMarked) (hab : a ≠ b) (H : IsLiftHeight L h r) (hr : r ≤ 1 / 4)
    (P : BoxPicture) : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier) :=
  ⟨(_root_.Skein.bandSystemSet (liftLoop L h r) (B.picArc r P),
      _root_.Skein.bandEnds (B.picArc r P) fun _ _ => ()),
    _, _, _, _, fun _ _ => (), B.isTangleParam_pic hS hab H hr P, rfl, rfl⟩

/-- A smooth path of pictures gives an isotopy of their tangles. -/
theorem isotopicB_picTangle (hS : S.BoundaryMarked) (hab : a ≠ b) (H : IsLiftHeight L h r)
    (hr : r ≤ 1 / 4) {P : ℝ → BoxPicture}
    (hPs : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => (P q.1).slope k q.2)
    (hPh : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => (P q.1).height k q.2) :
    (B.picTangle hS hab H hr (P 0)).IsotopicB (B.picTangle hS hab H hr (P 1)) := by
  refine ⟨_, _, fun _ => liftLoop L h r, fun u => B.picArc r (P u), fun _ _ => (),
    ⟨fun i => ?_, fun j => ?_⟩, fun u _ => B.isTangleParam_pic hS hab H hr (P u), rfl, rfl⟩
  · exact ((H.isTangleParam hS).1.1.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd)
  · have hmap : MapsTo (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) ((univ : Set ℝ) ×ˢ
        _root_.Skein.bandRect) ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := fun q hq =>
      ⟨trivial, hq.2.1⟩
    have hpr : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    refine ((B.contMDiffOn_picCurve hab hPs (arcOf_isArc L j)).comp
      (contMDiff_iff_contDiff.2 hpr).contMDiffOn hmap).prodMk
      (contMDiffOn_iff_contDiffOn.2 ?_)
    exact ((B.contDiffOn_picHeight hab H hPh (arcOf_isArc L j)).comp hpr.contDiffOn hmap).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffOn

end ExchangeBox

end Canon.MarkedSurface

end
