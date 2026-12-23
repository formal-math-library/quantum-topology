import Canon.Bridge.Proofs.MullerSkein.BoxTangle

/-!
# The points of the tangle of a picture in a box

The tangle of a picture is the union of a closed set which does not depend on the picture and of
the ribbons of the picture, carried into the thickened surface by the map of the box.

## Main definitions and results

* `Canon.MarkedSurface.ExchangeBox.boxMap`: the map of the box;
* `Canon.MarkedSurface.ExchangeBox.rest`: the part which does not depend on the picture;
* `Canon.MarkedSurface.ExchangeBox.picTangle_points`: the points of the tangle of a picture;
* `Canon.MarkedSurface.ExchangeBox.isClosed_rest`,
  `Canon.MarkedSurface.ExchangeBox.disjoint_rest`: the rest is closed and misses the box.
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

/-- The map of the box at the width `r`. -/
def boxMap (r : ℝ) (p : EuclideanHalfSpace 2 × ℝ) : S.carrier × ℝ := (B.chart p.1, 4 * r * p.2)

/-- The parameters outside the windows before `5 / 6` of them. -/
def restParams (i : Fin L.numCurves) : Set ℝ :=
  {t | t ∈ paramDomain (L.isArc i) ∧ ∀ k, i = B.idx k → 5 / 6 * B.len k ≤ B.dist k t}

/-- The points of the tangles of pictures which do not depend on the picture. -/
def rest (r : ℝ) : Set (S.carrier × ℝ) :=
  {q | ∃ i, ∃ t ∈ B.restParams i, ∃ s ∈ Icc (-1 : ℝ) 1,
    q = (B.picCurve negPicture i t, B.picHeight r negPicture i t + r * s)}

lemma three_le_pace (k : Bool) {τ : ℝ} (hτ : τ ∈ Icc 0 (B.len k)) (h' : 5 / 6 * B.len k ≤ τ) :
    3 ≤ B.pace k τ := by
  by_contra hn
  exact absurd (B.lt_of_pace_lt k hτ (not_le.1 hn)) (not_lt.2 h')

lemma pic_congr (hab : a ≠ b) (P Q : BoxPicture) {i : Fin L.numCurves} {t : ℝ}
    (ht : t ∈ B.restParams i) :
    B.picCurve P i t = B.picCurve Q i t ∧ B.picHeight r P i t = B.picHeight r Q i t := by
  by_cases hw : ∃ k, B.Win k i t
  · obtain ⟨k, hk⟩ := hw
    have hx : 29 / 10 ≤ B.pace k (B.dist k t) := by
      linarith [B.three_le_pace k hk.2 (ht.2 k hk.1)]
    rw [B.picCurve_win hab P hk, B.picCurve_win hab Q hk, B.picHeight_win hab r P hk,
      B.picHeight_win hab r Q hk, picPoint, picPoint, picLevel, picLevel, P.slope_far k _ hx,
      Q.slope_far k _ hx, P.height_far k _ hx, Q.height_far k _ hx]
    exact ⟨rfl, rfl⟩
  · rw [B.picCurve_out P (not_exists.1 hw), B.picCurve_out Q (not_exists.1 hw),
      B.picHeight_out r P (not_exists.1 hw), B.picHeight_out r Q (not_exists.1 hw)]
    exact ⟨rfl, rfl⟩

variable (hS : S.BoundaryMarked) (hab : a ≠ b) (H : IsLiftHeight L h r) (hr : r ≤ 1 / 4)

/-- The points of the tangle of a picture, curve by curve. -/
lemma mem_picTangle_iff (P : BoxPicture) {q : S.carrier × ℝ} :
    q ∈ (B.picTangle hS hab H hr P).1.1 ↔
      ∃ i, ∃ t ∈ paramDomain (L.isArc i), ∃ s ∈ Icc (-1 : ℝ) 1,
        q = (B.picCurve P i t, B.picHeight r P i t + r * s) := by
  constructor
  · rintro (⟨i, t, s, hs, rfl⟩ | hq)
    · refine ⟨_, t, IsLiftHeight.mem_univ_param L i t, s, abs_le.1 hs, ?_⟩
      rw [B.picCurve_loop P (loopOf_isArc L i), B.picHeight_loop P (loopOf_isArc L i)]
      rfl
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hq
      exact ⟨_, p.1, IsLiftHeight.mem_icc_param L j hp.1, p.2, hp.2, rfl⟩
  · rintro ⟨i, t, ht, s, hs, rfl⟩
    rcases hi : L.isArc i
    · refine .inl ⟨Fintype.equivFin (LoopIndex L) ⟨i, hi⟩, t, s, abs_le.2 hs, ?_⟩
      simp [liftLoop, loopOf, _root_.Skein.verticalBand, B.picCurve_loop P hi,
        B.picHeight_loop P hi]
    · refine .inr (mem_iUnion.2 ⟨Fintype.equivFin (ArcIndex L) ⟨i, hi⟩, (t, s), ?_, ?_⟩)
      · rw [hi] at ht
        exact ⟨ht, hs⟩
      · simp [picArc, arcOf, _root_.Skein.verticalBand]

/-- The ends of the tangle of a picture are its points over the marked points. -/
lemma mem_picTangle_ends_iff (P : BoxPicture) (l : Unit) {q : S.carrier × ℝ} :
    q ∈ (B.picTangle hS hab H hr P).1.2 l ↔
      q ∈ (B.picTangle hS hab H hr P).1.1 ∧ q.1 ∈ S.marked := by
  constructor
  · rintro ⟨j, s, hs, hq⟩
    have hq' : ∃ e : Bool, B.picArc r P j (endParam e, s) = q := by
      rcases hq with ⟨-, e⟩ | ⟨-, e⟩
      · exact ⟨false, e⟩
      · exact ⟨true, e⟩
    obtain ⟨e, rfl⟩ := hq'
    refine ⟨.inr (mem_iUnion.2 ⟨j, _, ⟨?_, hs⟩, rfl⟩), ?_⟩
    · cases e <;> simp [endParam]
    · show B.picCurve P (arcOf L j) (endParam e) ∈ S.marked
      rw [B.picCurve_endParam hab]
      exact L.isTransverse.end_mem_marked (arcOf_isArc L j) e
  · rintro ⟨hq, hm⟩
    obtain ⟨i, t, ht, s, hs, rfl⟩ := (B.mem_picTangle_iff hS hab H hr P).1 hq
    obtain ⟨hi, e, rfl⟩ : L.isArc i = true ∧ ∃ e, t = endParam e := by
      rcases hi : L.isArc i
      · rw [B.picCurve_loop P hi] at hm
        exact absurd ((L.isTransverse.mem_marked_iff ht).1 hm).1 (by simp [hi])
      · refine ⟨rfl, ?_⟩
        rw [hi] at ht
        rcases (B.picCurve_mem_boundary_iff hS hab P hi ht).1 (hS hm) with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
    refine ⟨Fintype.equivFin (ArcIndex L) ⟨i, hi⟩, s, hs, ?_⟩
    cases e
    · exact .inl ⟨Subsingleton.elim _ _, by
        simp [picArc, arcOf, _root_.Skein.verticalBand, endParam]⟩
    · exact .inr ⟨Subsingleton.elim _ _, by
        simp [picArc, arcOf, _root_.Skein.verticalBand, endParam]⟩

/-- The points of the tangle of a picture: the rest and the ribbons in the box. -/
theorem picTangle_points (P : BoxPicture) :
    (B.picTangle hS hab H hr P).1.1 = B.rest r ∪ B.boxMap r '' P.ribbons := by
  have h0 := H.width_pos
  ext q
  rw [B.mem_picTangle_iff hS hab H hr P]
  constructor
  · rintro ⟨i, t, ht, s, hs, rfl⟩
    by_cases hf : ∀ k, i = B.idx k → 5 / 6 * B.len k ≤ B.dist k t
    · left
      refine ⟨i, t, ⟨ht, hf⟩, s, hs, ?_⟩
      rw [(B.pic_congr (r := r) hab P negPicture ⟨ht, hf⟩).1,
        (B.pic_congr (r := r) hab P negPicture ⟨ht, hf⟩).2]
    · right
      push Not at hf
      obtain ⟨k, hik, hlt⟩ := hf
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rwa [hik, B.isArc_idx k] at ht
      have hk := B.win_of_dist_lt hik ht' (by linarith [B.len_pos k])
      obtain ⟨e0, e1⟩ := B.pt_pace_val P k hk.2
      refine ⟨(pt (B.pace k (B.dist k t)) (B.pace k (B.dist k t) *
        P.slope k (B.pace k (B.dist k t))), P.height k (B.pace k (B.dist k t)) + s / 4), ?_, ?_⟩
      · refine ⟨by rw [e0]; exact B.pace_le k hlt.le, k, by rw [e1, e0], ?_⟩
        rw [e0, add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact div_le_div_of_nonneg_right (abs_le.2 hs) (by norm_num)
      · rw [B.picCurve_win hab P hk, B.picHeight_win hab r P hk, picLevel,
          B.switch_eq_zero k (by linarith [B.len_pos k]), boxMap, picPoint]
        exact Prod.ext rfl (by ring)
  · rintro (⟨i, t, ht, s, hs, rfl⟩ | ⟨p, ⟨hp3, k, hp1, hp2⟩, rfl⟩)
    · refine ⟨i, t, ht.1, s, hs, ?_⟩
      rw [(B.pic_congr (r := r) hab P negPicture ht).1,
        (B.pic_congr (r := r) hab P negPicture ht).2]
    · have hl := B.len_pos k
      set x := p.1.1 0
      have hx : 0 ≤ x := p.1.2
      set τ := 5 / 18 * B.len k * x with hτdef
      have hτ0 : 0 ≤ τ := by positivity
      have hτ : τ ≤ 5 / 6 * B.len k := by
        rw [hτdef]
        nlinarith
      have hpace : B.pace k τ = x := by
        rw [B.pace_eq_linear k (by linarith), hτdef]
        field_simp
      have hdist : B.dist k (B.dist k τ) = τ := B.dist_dist k τ
      have hk : B.Win k (B.idx k) (B.dist k τ) :=
        ⟨rfl, by rw [hdist]; exact ⟨hτ0, by linarith⟩⟩
      refine ⟨B.idx k, B.dist k τ, ?_, 4 * (p.2 - P.height k x), ?_, ?_⟩
      · rw [B.isArc_idx k]
        exact B.win_mem_Icc hk
      · refine abs_le.1 ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · rw [B.picCurve_win hab P hk, B.picHeight_win hab r P hk, hdist, picPoint, picLevel,
          B.switch_eq_zero k (by linarith), hpace, boxMap]
        refine Prod.ext (congrArg B.chart ?_) (by ring)
        refine EuclideanHalfSpace.ext _ _ ?_
        ext l
        fin_cases l
        · show x = (pt x _).1 0
          rw [pt_val_zero, max_eq_left hx]
        · show p.1.1 1 = (pt x _).1 1
          rw [pt_val_one, hp1]

include hab H hr in
/-- The rest misses the box. -/
theorem disjoint_rest : Disjoint (B.rest r)
    (B.boxMap r '' {p | p.1.1 0 < 3 ∧ |p.1.1 1| ≤ 8 ∧ |p.2| ≤ 3}) := by
  have h0 := H.width_pos
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨i, t, ht, s, hs, rfl⟩ ⟨p, ⟨hx, hy, hz⟩, he⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj he
  by_cases hw : ∃ k, B.Win k i t
  · obtain ⟨k, hk⟩ := hw
    have e1' : B.chart p.1 = B.picPoint negPicture k (B.dist k t) :=
      e1.trans (B.picCurve_win hab negPicture hk)
    rw [B.injective_chart e1', (B.pt_pace_val negPicture k hk.2).1] at hx
    linarith [B.three_le_pace k hk.2 (ht.2 k hk.1)]
  · rw [B.picCurve_out _ (not_exists.1 hw)] at e1
    rw [B.picHeight_out r _ (not_exists.1 hw)] at e2
    rcases B.height_other i t ht.1 ⟨p.1, ⟨by linarith, hy⟩, e1⟩ with
      ⟨k', rfl, τ, hτ, rfl⟩ | h5
    · exact hw ⟨k', rfl, by rw [B.dist_dist]; exact hτ⟩
    · have h1 : |h i t| ≤ |4 * r * p.2| + |r * s| := by
        rw [show h i t = 4 * r * p.2 - r * s by linarith]
        exact abs_sub _ _
      rw [abs_mul, abs_mul r, abs_of_pos (by linarith : 0 < 4 * r), abs_of_pos h0] at h1
      have := mul_le_mul (by linarith : 4 * r ≤ 1) hz (abs_nonneg _) zero_le_one
      have := mul_le_mul hr (abs_le.2 hs) (abs_nonneg _) (by norm_num)
      linarith

include hab H in
/-- The rest is closed. -/
theorem isClosed_rest : IsClosed (B.rest r) := by
  set F : Fin L.numCurves → ℝ × ℝ → S.carrier × ℝ := fun i q =>
    (B.picCurve negPicture i q.1, B.picHeight r negPicture i q.1 + r * q.2)
  set K : Fin L.numCurves → Set (ℝ × ℝ) := fun i =>
    (Icc 0 1 ∩ ⋂ k, {t | i = B.idx k → 5 / 6 * B.len k ≤ B.dist k t}) ×ˢ Icc (-1) 1
  have hK : ∀ i, IsCompact (K i) := fun i => by
    refine (isCompact_Icc.inter_right (isClosed_iInter fun k => ?_)).prod isCompact_Icc
    by_cases hik : i = B.idx k
    · simp only [hik, true_implies]
      exact isClosed_le continuous_const (B.contDiff_dist k).continuous
    · simp [hik]
  have hrest : B.rest r = ⋃ i, F i '' K i := by
    ext q
    simp only [rest, mem_iUnion, mem_image, K, mem_prod, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      F, Prod.exists]
    constructor
    · rintro ⟨i, t, ⟨ht, hf⟩, s, hs, rfl⟩
      rcases hi : L.isArc i
      · refine ⟨i, Int.fract t, s, ⟨⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
            fun k hik => ?_⟩,
          hs⟩, ?_⟩
        · exact absurd (B.isArc_idx k) (by simp [← hik, hi])
        · rw [B.picCurve_loop _ hi, B.picCurve_loop _ hi, B.picHeight_loop _ hi,
            B.picHeight_loop _ hi, Int.fract, sub_eq_add_neg, ← Int.cast_neg]
          have hp1 := ((L.isTransverse.periodic hi).int_mul (-⌊t⌋)) t
          have hp2 := ((H.periodic i hi).int_mul (-⌊t⌋)) t
          rw [mul_one] at hp1 hp2
          rw [hp1, hp2]
      · rw [hi] at ht
        exact ⟨i, t, s, ⟨⟨ht, hf⟩, hs⟩, rfl⟩
    · rintro ⟨i, t, s, ⟨⟨ht, hf⟩, hs⟩, rfl⟩
      refine ⟨i, t, ⟨?_, hf⟩, s, hs, rfl⟩
      cases L.isArc i
      · exact mem_univ t
      · exact ht
  rw [hrest]
  refine isClosed_iUnion_of_finite fun i => ((hK i).image_of_continuousOn ?_).isClosed
  have hmaps : MapsTo (fun q : ℝ × ℝ => q.1) (K i) (Icc 0 1) := fun q hq => hq.1.1
  refine ContinuousOn.prodMk ?_ (ContinuousOn.add ?_ (by fun_prop))
  · rcases hi : L.isArc i
    · simp only [B.picCurve_loop _ hi]
      have := (L.isTransverse.contMDiffOn i).continuousOn
      rw [hi] at this
      exact this.comp continuous_fst.continuousOn fun q _ => mem_univ _
    · exact ((B.contMDiffOn_picCurve hab (P := fun _ => negPicture)
        (fun k => (negPicture.contDiff_slope k).comp contDiff_snd) hi).continuousOn).comp
        (continuous_const.prodMk continuous_fst).continuousOn
        (fun q hq => ⟨mem_univ (0 : ℝ), hmaps hq⟩)
  · rcases hi : L.isArc i
    · simp only [B.picHeight_loop _ hi]
      have := (H.contDiffOn i).continuousOn
      rw [hi] at this
      exact this.comp continuous_fst.continuousOn fun q _ => mem_univ _
    · exact ((B.contDiffOn_picHeight hab H (P := fun _ => negPicture)
        (fun k => (negPicture.contDiff_height k).comp contDiff_snd) hi).continuousOn).comp
        (continuous_const.prodMk continuous_fst).continuousOn
        (fun q hq => ⟨mem_univ (0 : ℝ), hmaps hq⟩)

end ExchangeBox

end Canon.MarkedSurface

end
