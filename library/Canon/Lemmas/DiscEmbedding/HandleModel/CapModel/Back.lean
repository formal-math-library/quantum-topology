/-
The back of the embedded kinky handle.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Face
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Thicken

/-!
# The back of the embedded kinky handle

In a box the kinky handle lies where the product of the two radii is at most the width of the box,
and on the band where the fibre radius is at most that of the band; on its back both are attained.
They are attained on the face of the twisted child, too.  So points of the back or of the face
pushed up by different amounts differ, also in the plumbed disc.

## Main definitions

* `DiscEmbedding.CapModel.IsTopPoint`: the points of the back and of the face.

## Main results

* `DiscEmbedding.CapModel.mem_kinkBody_box_or_band`: the two kinds of points, with their heights.
* `DiscEmbedding.CapModel.eq_of_thicken_eq`: pushes of the back and of the face are apart.
-/

open Set Metric ComplexConjugate

namespace DiscEmbedding

namespace CapModel

open StageHandle SaddleBlock

noncomputable section

variable {n : ℤ}

theorem norm_mul_eq_orbit (a : ℂ × ℂ) : ‖a.1‖ * ‖a.2‖ = ‖(orbit a).2‖ := by
  simp [orbit]

theorem norm_mul_boxStage (hn : n = 1 ∨ n = -1) {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) {e : ℂ}
    (he : ‖e‖ ≤ 1) : ‖(boxStage n (p, e)).1‖ * ‖(boxStage n (p, e)).2‖ =
      boxWidth * ‖(stageLevel (boxHeight p.2.1) (square e).1, (n : ℝ) * (square e).2)‖ := by
  obtain ⟨hl, hv⟩ := stage_bounds hn hp he
  simp only [boxStage]
  rw [(norm_boxTurn n _).1, (norm_boxTurn n _).2, norm_mul, norm_mul, norm_stripPhase hp, one_mul,
    one_mul, norm_mul_eq_orbit, orbit_boxPoint hv (ne_zero_of_faceLevel_le hl), boxOrbit,
    norm_boxFibre]

/-- In a box the lower child lies below the width of the box, its back at the width. -/
theorem norm_mul_boxBase (n : ℤ) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) :
    ‖(boxBase n z).1‖ * ‖(boxBase n z).2‖ ≤ boxWidth ∧
      (‖z.2‖ = 1 → ‖(boxBase n z).1‖ * ‖(boxBase n z).2‖ = boxWidth) := by
  set p := childSpin n z
  have hp : ‖p‖ = ‖z‖ := norm_childSpin n z
  obtain ⟨q, ⟨hq, -, -⟩, ho, hface, hside⟩ := exists_bay_eq p
  have he : ‖(boxBase n z).1‖ * ‖(boxBase n z).2‖ = ‖p‖ ^ 2 * ‖q.2‖ := by
    rw [boxBase, (norm_boxTurn n _).1, (norm_boxTurn n _).2, norm_mul_eq_orbit, ho,
      Prod.smul_snd, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  rw [he]
  have hz1 : ‖p‖ ≤ 1 := hp.trans_le (norm_pair_of_mem hc hb)
  refine ⟨(mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)).trans hq,
    fun h1 => ?_⟩
  have hp1 : ‖p‖ = 1 := le_antisymm hz1 (hp ▸ h1 ▸ norm_snd_le z)
  rw [hp1, one_pow, one_mul]
  have hwidth : ∀ {w : ℂ}, ‖w‖ ≤ 1 → ‖(sideOrbit w).2‖ = boxWidth := fun hw => by
    rw [sideOrbit, boxOrbit, norm_boxFibre,
      (sideSquare_spec (abs_boxHeight_le (side_bounds hw).1) (side_bounds hw).2).1, mul_one]
  have hp2 : ‖p.2‖ = 1 := by
    simp [p, childSpin, norm_unitPoint, norm_fibreSign, h1]
  have hp1' : ‖p.1‖ ≤ 1 := (norm_fst_le p).trans hz1
  rcases le_or_gt ‖p.2‖ ‖p.1‖ with h | h
  · have hd : ‖p.2 / p.1‖ = 1 := by
      rw [norm_div, hp2, le_antisymm hp1' (hp2 ▸ h), div_one]
    rw [hface h, ← Complex.conj_conj (p.2 / p.1),
      ← sideOrbit_eq_of_norm_eq_one (by rw [Complex.norm_conj, hd]),
      hwidth (by rw [Complex.norm_conj, hd])]
  · rw [hside h, hwidth (by rw [norm_div]; exact div_le_one_of_le₀ h.le (norm_nonneg _))]

/-- On the back a stage point comes from the rim of its fibre, off the attaching region of the
lower child from the top or a side of the square. -/
theorem back_stage {p : ℝ × ℝ × ℝ} (hp : p ∈ surface) {e : ℂ} (he : ‖e‖ ≤ 1)
    (hback : ‖(twistedStage n (p, e)).2‖ = 1) :
    ‖e‖ = 1 ∧ (p ∈ stripA → twistedStage n (p, e) ∉
      childCore false '' (closedBall 0 1 ×ˢ closedBall 0 1) →
        (square e).1 = 1 ∨ |(square e).2| = 1) := by
  have hP := stagePoint_mem_offHole (z := (p, e)) hp he
  have he1 : ‖e‖ = 1 := norm_eq_one_of_norm_stageCore_snd hp he
    ((norm_toHandle_twist_snd_eq_one_iff n hP).1 hback)
  refine ⟨he1, fun hA hnot => ?_⟩
  obtain ⟨h1, h2⟩ := abs_square_le he
  rcases (norm_square_eq_one_iff h1 h2).1 ((norm_square e).trans he1) with h | h
  · rcases (abs_eq zero_le_one).1 h with h | h
    · exact Or.inl h
    · refine absurd ?_ hnot
      exact mem_childCore_false_of_holeA (mapsTo_twist n hP).1
        (twist_mem_holeA n hP ((move_mem_holeA_iff (square_fst_mem he) hp).2 ⟨h, hA⟩))
  · exact Or.inr h

/-- A point of the back or of the face of the twisted child. -/
def IsTopPoint (n : ℤ) (w : ℂ × ℂ) : Prop :=
  ‖w.2‖ = 1 ∨ ∃ c b : ℂ, ‖c‖ = 1 ∧ ‖b‖ ≤ 1 ∧ w = kinkCore n (c, b)

/-- A stage point on the face comes from the top of the square. -/
theorem face_stage {p : ℝ × ℝ × ℝ} (hp : p ∈ surface) {e : ℂ} (he : ‖e‖ ≤ 1) {c b : ℂ}
    (hc : ‖c‖ = 1) (hb : ‖b‖ ≤ 1) (h : twistedStage n (p, e) = kinkCore n (c, b)) :
    ‖e‖ = 1 ∧ (square e).1 = 1 := by
  obtain ⟨p', hp', -, -, -, h'⟩ := exists_faceStage n hc hb
  obtain ⟨-, hU⟩ := abs_faceSquare_le n c hb
  have hr : ‖round (1, (faceSquare n c b).2)‖ = 1 := by
    rw [norm_round]
    simp [Prod.norm_def, hU]
  obtain rfl : e = round (1, (faceSquare n c b).2) := (Prod.ext_iff.1
    (injOn_twistedStage n ⟨hp, mem_closedBall_zero_iff.2 he⟩
      ⟨hp', mem_closedBall_zero_iff.2 hr.le⟩ (h.trans h'.symm))).2
  exact ⟨hr, by rw [square_round]⟩

/-- **A point of the kinky handle** is in a box below its width, or on the band below its fibre
radius; on the back and on the face these are attained. -/
theorem mem_kinkBody_box_or_band (hn : n = 1 ∨ n = -1) {w : ℂ × ℂ} (hw : w ∈ kinkBody n) :
    (∃ a : ℂ × ℂ, ‖a.1‖ ≤ 1 ∧ ‖a.2‖ ≤ 1 ∧ kinkPlace n w = boxPlace a ∧
      ‖a.1‖ * ‖a.2‖ ≤ boxWidth ∧ (IsTopPoint n w → ‖a.1‖ * ‖a.2‖ = boxWidth)) ∨
    ∃ l φ : ℝ, ∃ e : ℂ, l ∈ Icc (-3 : ℝ) 3 ∧ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      ‖e‖ ≤ 1 ∧ (IsTopPoint n w → ‖e‖ = 1) ∧ kinkPlace n w = bandMap n ((l, φ), e) ∧
      1 < ‖bandPoint l φ + 4‖ ∧ 1 < ‖4 - bandPoint l φ‖ := by
  by_cases h : w ∈ childCore false '' (closedBall 0 1 ×ˢ closedBall 0 1)
  · obtain ⟨z, hz, rfl⟩ := h
    obtain ⟨hc, hb⟩ := mem_handle_fibre hz
    obtain ⟨h1, h2⟩ := norm_boxBase_le n (norm_pair_of_mem hc hb)
    obtain ⟨g1, g2⟩ := norm_mul_boxBase n hc hb
    refine Or.inl ⟨_, h1, h2, kinkPlace_childCore n hc hb, g1, fun htop => ?_⟩
    rcases htop with hback | ⟨c, b, hc', hb', he⟩
    · exact g2 ((norm_childCore_snd_eq_one_iff false hc hb).1 hback)
    · exact absurd (mem_image_of_mem (childCore false) hz) (he ▸
        disjoint_left.1 (disjoint_kinkCore_childCore n) (mem_image_of_mem (kinkCore n)
          (show ((c, b) : ℂ × ℂ) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 from
            ⟨mem_closedBall_zero_iff.2 hc'.le, mem_closedBall_zero_iff.2 hb'⟩)))
  obtain ⟨⟨p, e⟩, ⟨hp, he⟩, rfl⟩ := hw.resolve_right h
  rw [mem_closedBall_zero_iff] at he
  by_cases hA : p ∈ stripA
  · obtain ⟨h1, h2⟩ := norm_boxStage_le hn hA he
    obtain ⟨-, hv⟩ := stage_bounds hn hA he
    refine Or.inl ⟨boxStage n (p, e), h1, h2, ?_, ?_, fun hback => ?_⟩
    · rw [kinkPlace_twistedStage hn hp he, stagePlace, if_pos hA]
    · rw [norm_mul_boxStage hn hA he]
      exact mul_le_of_le_one_right boxWidth_pos.le hv
    · rw [norm_mul_boxStage hn hA he, mul_eq_left₀ boxWidth_pos.ne']
      refine le_antisymm hv ?_
      have htu : (square e).1 = 1 ∨ |(square e).2| = 1 := by
        rcases hback with hback | ⟨c, b, hc, hb, he'⟩
        · exact (back_stage hp he hback).2 hA h
        · exact Or.inl (face_stage hp he hc hb he').2
      rcases htu with ht | hu
      · refine le_trans ?_ (norm_fst_le _)
        simp only [stageLevel, ht]
        rw [show faceLevel (boxHeight p.2.1) + (1 - faceLevel (boxHeight p.2.1)) * (1 + 1) / 2 = 1
          by ring]
        simp
      · refine le_trans ?_ (norm_snd_le _)
        rcases hn with rfl | rfl <;> simp [hu]
  · have hb := surface_cases hp hA
    have hm := bandCoord_mem hb
    obtain ⟨g1, g2⟩ := one_lt_norm_bandPoint hp hA
    exact Or.inr ⟨(bandCoord p).1, (bandCoord p).2, e, hm.1, hm.2, he,
      fun hback => hback.elim (fun hback => (back_stage hp he hback).1)
        fun ⟨_, _, hc, hb, he'⟩ => (face_stage hp he hc hb he').1,
      by rw [kinkPlace_twistedStage hn hp he, stagePlace, if_neg hA], g1, g2⟩

theorem mem_domain_kinkPlace (hn : n = 1 ∨ n = -1) {w : ℂ × ℂ} (hw : w ∈ kinkBody n) :
    kinkPlace n w ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 := mapsTo_kinkPlace hn hw

/-- In a box, less pushed is higher. -/
theorem boxWidth_lt_of_pushBall_eq {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (h' : 0 ≤ s') (hlt : s' < s)
    {a b : ℂ × ℂ} (ha1 : ‖a.1‖ ≤ 1) (ha2 : ‖a.2‖ ≤ 1) (ha : ‖a.1‖ * ‖a.2‖ = boxWidth)
    (h1 : pushBall s a.1 = pushBall s' b.1) (h2 : pushBall s a.2 = pushBall s' b.2) :
    boxWidth < ‖b.1‖ * ‖b.2‖ := by
  have hpos : 0 < ‖a.1‖ * ‖a.2‖ := ha ▸ boxWidth_pos
  have p1 : 0 < ‖a.1‖ := pos_of_mul_pos_left hpos (norm_nonneg _)
  have p2 : 0 < ‖a.2‖ := pos_of_mul_pos_right hpos (norm_nonneg _)
  have key : ∀ {x y : ℂ}, 0 < ‖x‖ → ‖x‖ ≤ 1 → pushBall s x = pushBall s' y → ‖x‖ ≤ ‖y‖ :=
    fun {x y} hx hx1 e => by
      rcases hx1.eq_or_lt with e1 | e1
      · rw [pushBall_of_one_le s e1.ge] at e
        by_contra hle
        rw [not_le] at hle
        have hn := congrArg norm e
        rw [norm_pushBall h', e1] at hn
        have := (strictMono_pushRadius ⟨h', hlt.trans hs.2⟩) (norm_nonneg y)
          (mem_Ici.2 zero_le_one) (hle.trans_eq e1)
        simp only [← hn, sub_self, max_self, mul_zero, add_zero, mul_one, lt_self_iff_false] at this
      · exact (norm_lt_of_pushBall_eq hs h' hlt e hx e1).le
  rw [← ha]
  rcases ha1.eq_or_lt with e | e
  · have : ‖a.2‖ < 1 := by
      rw [e, one_mul, boxWidth] at ha
      rw [ha]; norm_num
    exact mul_lt_mul' (key p1 ha1 h1) (norm_lt_of_pushBall_eq hs h' hlt h2 p2 this) p2.le
      (p1.trans_le (key p1 ha1 h1))
  · exact mul_lt_mul (norm_lt_of_pushBall_eq hs h' hlt h1 p1 e) (key p2 ha2 h2) p2 (norm_nonneg _)

theorem thicken_bandMap (s : ℝ) {l φ : ℝ} (h1 : 1 < ‖bandPoint l φ + 4‖)
    (h2 : 1 < ‖4 - bandPoint l φ‖) (e : ℂ) :
    thicken s (bandMap n ((l, φ), e)) =
      (bandPoint l φ, pushBall s (bandMap n ((l, φ), e)).2) := by
  simp only [thicken, bandMap, pushDisc_of_far s h1.le h2.le]

/-- Less pushed on the band is higher. -/
theorem pushBall_band_ne {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (h' : 0 ≤ s') (hlt : s' < s) {l φ : ℝ}
    (hl : l ∈ Icc (-3 : ℝ) 3) {e e' : ℂ} (he : ‖e‖ = 1) (he' : ‖e'‖ ≤ 1) :
    pushBall s (bandMap n ((l, φ), e)).2 ≠ pushBall s' (bandMap n ((l, φ), e')).2 := fun h => by
  have hsc := bandScale_pos hl
  have hn : ∀ x : ℂ, ‖(bandMap n ((l, φ), x)).2‖ = bandScale l * ‖x‖ := fun x => by
    simp only [bandMap, bandTurn, norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Real.norm_of_nonneg hsc.le]
  have := norm_lt_of_pushBall_eq hs h' hlt h (by rw [hn, he]; linarith)
    ((norm_bandMap_snd_le (n := n) (φ := φ) hl he.le).trans_lt (by norm_num [boxWidth]))
  rw [hn, hn, he, mul_one] at this
  nlinarith

/-- **Pushes of the back and of the face are apart**, in the plumbed disc too. -/
theorem eq_of_thicken_eq {X : Type*} [TopologicalSpace X] (hn : n = 1 ∨ n = -1) {K : ℂ × ℂ → X}
    (hK : IsPlumbed n K) {w w' : ℂ × ℂ} (hw : w ∈ kinkBody n) (hw' : w' ∈ kinkBody n) {s s' : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1) (hb : 0 < s → IsTopPoint n w)
    (hb' : 0 < s' → IsTopPoint n w')
    (h : K (thicken s (kinkPlace n w)) = K (thicken s' (kinkPlace n w'))) : s = s' ∧ w = w' := by
  wlog hle : s' ≤ s generalizing w w' s s'
  · obtain ⟨e1, e2⟩ := this hw' hw hs' hs hb' hb h.symm (le_of_not_ge hle)
    exact ⟨e1.symm, e2.symm⟩
  rcases hle.eq_or_lt with rfl | hlt
  · refine ⟨rfl, injOn_comp_kinkPlace hn hK hw hw' ?_⟩
    show K (kinkPlace n w) = K (kinkPlace n w')
    rcases hK.eq_imp _ (mapsTo_thicken hs' (mem_domain_kinkPlace hn hw)) _
        (mapsTo_thicken hs' (mem_domain_kinkPlace hn hw')) h with e | ⟨a, a1, a2, e⟩
    · exact congrArg K (thicken_injOn hs' (mem_domain_kinkPlace hn hw)
        (mem_domain_kinkPlace hn hw') e)
    · obtain ⟨b, b1, b2, rfl⟩ := exists_pushPair s' a1 a2
      have p1 := mem_domain_boxPlace b1 b2
      have p2 := mem_domain_plumbMate n b1 b2
      rw [← boxPlace, ← thicken_boxPlace s' b1, ← thicken_plumbMate s' n b2] at e
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        rw [thicken_injOn hs' (mem_domain_kinkPlace hn ‹_›) p1 e1,
          thicken_injOn hs' (mem_domain_kinkPlace hn ‹_›) p2 e2]
      · exact hK.plumbed b b1 b2
      · exact (hK.plumbed b b1 b2).symm
  exfalso
  have hback := hb (hs'.1.trans_lt hlt)
  rcases mem_kinkBody_box_or_band hn hw with ⟨a, a1, a2, ha, -, hlev⟩ |
      ⟨l, φ, e, hl, hφ, -, hlev, ha, g1, g2⟩ <;>
    rcases mem_kinkBody_box_or_band hn hw' with ⟨b, b1, b2, hbb, hbl, -⟩ |
      ⟨l', φ', e', hl', hφ', he', -, hbb, g1', g2'⟩ <;>
    rw [ha, hbb] at h
  · rw [thicken_boxPlace s a1, thicken_boxPlace s' b1] at h
    have := eq_of_boxPlace hK (norm_pushBall_le_one hs a1) (norm_pushBall_le_one hs a2)
      (norm_pushBall_le_one hs' b1) (norm_pushBall_le_one hs' b2) h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
    exact absurd hbl (not_le.2 (boxWidth_lt_of_pushBall_eq hs hs'.1 hlt a1 a2 (hlev hback) e1 e2))
  · rw [thicken_boxPlace s a1, thicken_bandMap s' g1' g2'] at h
    exact box_ne_band hK (norm_pushBall_le_one hs a1) (norm_pushBall_le_one hs a2) g1' g2'
      (mem_closedBall_zero_iff.2 (norm_bandPoint_le hl' (Real.cos_pos_of_mem_Ioo hφ').le))
      (norm_pushBall_le_one hs' ((norm_bandMap_snd_le hl' he').trans (by norm_num [boxWidth]))) h
  · rw [thicken_bandMap s g1 g2, thicken_boxPlace s' b1] at h
    exact box_ne_band hK (norm_pushBall_le_one hs' b1) (norm_pushBall_le_one hs' b2) g1 g2
      (mem_closedBall_zero_iff.2 (norm_bandPoint_le hl (Real.cos_pos_of_mem_Ioo hφ).le))
      (norm_pushBall_le_one hs ((norm_bandMap_snd_le hl (hlev hback).le).trans
        (by norm_num [boxWidth]))) h.symm
  · rw [thicken_bandMap s g1 g2, thicken_bandMap s' g1' g2'] at h
    have hd : ∀ {l φ : ℝ} {s : ℝ} {x : ℂ}, l ∈ Icc (-3 : ℝ) 3 →
        φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) → s ∈ Ico (0 : ℝ) 1 → ‖x‖ ≤ 1 →
        (bandPoint l φ, pushBall s (bandMap n ((l, φ), x)).2) ∈
          closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 := fun hl hφ hs hx =>
      ⟨mem_closedBall_zero_iff.2 (norm_bandPoint_le hl (Real.cos_pos_of_mem_Ioo hφ).le),
        mem_closedBall_zero_iff.2 (norm_pushBall_le_one hs
          ((norm_bandMap_snd_le hl hx).trans (by norm_num [boxWidth])))⟩
    rcases hK.eq_imp _ (hd hl hφ hs (hlev hback).le) _ (hd hl' hφ' hs' he') h with
      e | ⟨c, c1, c2, ⟨e1, -⟩ | ⟨e1, -⟩⟩
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨rfl, rfl⟩ := bandPoint_injective hl hl' hφ hφ' e1
      exact pushBall_band_ne hs hs'.1 hlt hl (hlev hback) he' e2
    · have := congrArg Prod.fst e1
      simp only at this
      rw [this, add_comm, add_neg_cancel_left] at g1
      exact absurd c1 (not_le.2 g1)
    · have := congrArg Prod.fst e1
      simp only at this
      rw [this, add_comm, add_neg_cancel_left] at g1'
      exact absurd c1 (not_le.2 g1')

end

end CapModel

end DiscEmbedding
