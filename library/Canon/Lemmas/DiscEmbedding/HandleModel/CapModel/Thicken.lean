/-
Thickening the embedded kinky handle along its back.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.KinkEmbedding

/-!
# Thickening the embedded kinky handle

In the plumbed disc the fibre radius and, in the two boxes, the radius about the preimage of the
double point are pushed up, fixing the circles of radius one.  The push respects the plumbing, and
on the back of the kinky handle different pushes give different points, since there the product
of the two radii in the box and the fibre radius on the band are largest.

## Main definitions

* `DiscEmbedding.CapModel.pushBall`, `DiscEmbedding.CapModel.thicken`: the pushes.

## Main results

* `DiscEmbedding.CapModel.thicken_plumbMate`: the push respects the plumbing.
-/

open Set Metric

namespace DiscEmbedding

namespace CapModel

open StageHandle SaddleBlock

noncomputable section

/-- The radial push of the unit disc, fixing its circle and the outside. -/
def pushBall (s : ℝ) (z : ℂ) : ℂ := (1 + s * max 0 (1 - ‖z‖)) • z

/-- The push of the two discs about `-4` and `4`. -/
def pushDisc (s : ℝ) (x : ℂ) : ℂ :=
  if x.re ≤ 0 then -4 + pushBall s (x + 4) else 4 + pushBall s (x - 4)

/-- The push of the plumbed disc. -/
def thicken (s : ℝ) (z : ℂ × ℂ) : ℂ × ℂ := (pushDisc s z.1, pushBall s z.2)

variable {s : ℝ} {z : ℂ}

theorem pushBall_zero_left (z : ℂ) : pushBall 0 z = z := by simp [pushBall]

theorem pushBall_of_one_le (s : ℝ) (h : 1 ≤ ‖z‖) : pushBall s z = z := by
  simp [pushBall, max_eq_left (by linarith : 1 - ‖z‖ ≤ 0)]

theorem pushFactor_pos (hs : 0 ≤ s) (z : ℂ) : 0 < 1 + s * max 0 (1 - ‖z‖) := by positivity

theorem norm_pushBall (hs : 0 ≤ s) (z : ℂ) :
    ‖pushBall s z‖ = (1 + s * max 0 (1 - ‖z‖)) * ‖z‖ := by
  rw [pushBall, norm_smul, Real.norm_of_nonneg (pushFactor_pos hs z).le]

theorem pushBall_sheetFlip (s : ℝ) (b : Bool) (z : ℂ) :
    pushBall s (sheetFlip b z) = sheetFlip b (pushBall s z) := by
  cases b <;> simp [pushBall, sheetFlip]

theorem strictMono_pushRadius (h : s ∈ Ico (0 : ℝ) 1) :
    StrictMonoOn (fun r : ℝ => (1 + s * max 0 (1 - r)) * r) (Ici 0) := fun a ha b hb hab => by
  obtain ⟨h0, h1⟩ := h
  show (1 + s * max 0 (1 - a)) * a < (1 + s * max 0 (1 - b)) * b
  have ha' : (0 : ℝ) ≤ a := ha
  rcases le_total b 1 with hb1 | hb1
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 h1), mul_nonneg (mul_nonneg h0 (sub_nonneg.2 hb1))
      (sub_pos.2 hab).le, mul_nonneg (mul_nonneg h0 (sub_nonneg.2 (hab.le.trans hb1)))
      (sub_pos.2 hab).le]
  · rw [max_eq_left (show 1 - b ≤ 0 by linarith), mul_zero, add_zero, one_mul]
    rcases le_total a 1 with ha1 | ha1
    · rw [max_eq_right (by linarith)]
      rcases ha1.eq_or_lt with rfl | ha2
      · linarith
      · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 ha2), mul_nonneg h0 (sub_nonneg.2 ha1),
          mul_nonneg (mul_nonneg h0 (sub_nonneg.2 ha1)) (sub_nonneg.2 ha1)]
    · rw [max_eq_left (by linarith)]
      linarith

theorem norm_pushBall_le_one (h : s ∈ Ico (0 : ℝ) 1) (hz : ‖z‖ ≤ 1) : ‖pushBall s z‖ ≤ 1 := by
  rw [norm_pushBall h.1]
  refine ((strictMono_pushRadius h).monotoneOn (norm_nonneg z) (mem_Ici.2 zero_le_one) hz).trans ?_
  simp

theorem pushBall_injective (h : s ∈ Ico (0 : ℝ) 1) : Function.Injective (pushBall s) :=
  fun z w he => by
    have hn := congrArg norm he
    rw [norm_pushBall h.1, norm_pushBall h.1] at hn
    have hzw := (strictMono_pushRadius h).injOn (norm_nonneg z) (norm_nonneg w) hn
    simp only [pushBall, hzw] at he
    exact smul_right_injective ℂ (pushFactor_pos h.1 w).ne' he

theorem continuous_pushBall : Continuous fun q : ℝ × ℂ => pushBall q.1 q.2 := by
  unfold pushBall
  fun_prop

/-- Pushed less far, a point is pushed up less. -/
theorem norm_lt_of_pushBall_eq {s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (h' : 0 ≤ s') (hlt : s' < s)
    {w : ℂ} (he : pushBall s z = pushBall s' w) (hz : 0 < ‖z‖) (hz1 : ‖z‖ < 1) : ‖z‖ < ‖w‖ := by
  by_contra hle
  rw [not_lt] at hle
  have hn := congrArg norm he
  rw [norm_pushBall hs.1, norm_pushBall h'] at hn
  have hm := (strictMono_pushRadius ⟨h', hlt.trans hs.2⟩).monotoneOn (norm_nonneg w) hz.le hle
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - ‖z‖)] at hn
  simp only [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - ‖z‖)] at hm
  nlinarith [mul_pos (mul_pos (sub_pos.2 hlt) (sub_pos.2 hz1)) hz]

/-! ### The plumbed disc -/

theorem pushDisc_left (s : ℝ) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    pushDisc s (-4 + a) = -4 + pushBall s a := by
  have h : (-4 + a : ℂ).re ≤ 0 := by
    simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat]
    linarith [(Complex.re_le_norm a).trans ha]
  rw [pushDisc, if_pos h, add_comm (-4 : ℂ) a, add_assoc, neg_add_cancel, add_zero]

theorem pushDisc_right (s : ℝ) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    pushDisc s (4 + a) = 4 + pushBall s a := by
  have h : ¬(4 + a : ℂ).re ≤ 0 := by
    simp only [Complex.add_re, Complex.re_ofNat, not_le]
    linarith [abs_le.1 ((Complex.abs_re_le_norm a).trans ha)]
  rw [pushDisc, if_neg h, add_sub_cancel_left]

theorem pushDisc_of_far (s : ℝ) {x : ℂ} (h1 : 1 ≤ ‖x + 4‖) (h2 : 1 ≤ ‖4 - x‖) :
    pushDisc s x = x := by
  unfold pushDisc
  split_ifs
  · rw [pushBall_of_one_le s h1]; ring
  · rw [pushBall_of_one_le s (by rwa [norm_sub_rev])]; ring

theorem thicken_zero (z : ℂ × ℂ) : thicken 0 z = z := by
  simp [thicken, pushDisc, pushBall_zero_left]

theorem thicken_boxPlace (s : ℝ) {a : ℂ × ℂ} (h1 : ‖a.1‖ ≤ 1) :
    thicken s (boxPlace a) = boxPlace (pushBall s a.1, pushBall s a.2) := by
  simp [thicken, boxPlace, pushDisc_left s h1]

theorem thicken_plumbMate (s : ℝ) (n : ℤ) {a : ℂ × ℂ} (h2 : ‖a.2‖ ≤ 1) :
    thicken s (plumbMate n a) = plumbMate n (pushBall s a.1, pushBall s a.2) := by
  simp only [thicken, plumbMate, pushDisc_right s (a := sheetFlip (decide (n = -1)) a.2)
    (by rw [sheetFlip]; split_ifs <;> simpa using h2), pushBall_sheetFlip]

theorem continuous_thicken : Continuous fun q : ℝ × ℂ × ℂ => thicken q.1 q.2 := by
  refine (Continuous.if_le ?_ ?_ (Complex.continuous_re.comp continuous_snd.fst) continuous_const
    fun q hq => ?_).prodMk (continuous_pushBall.comp (continuous_fst.prodMk continuous_snd.snd))
  · exact continuous_const.add (continuous_pushBall.comp
      (continuous_fst.prodMk (continuous_snd.fst.add continuous_const)))
  · exact continuous_const.add (continuous_pushBall.comp
      (continuous_fst.prodMk (continuous_snd.fst.sub continuous_const)))
  · have hq' : q.2.1.re = 0 := hq
    rw [pushBall_of_one_le _ (le_trans (by simp [hq']) (Complex.re_le_norm _)),
      pushBall_of_one_le _ (le_trans (by simp [hq']) (Complex.abs_re_le_norm _))]
    ring

theorem mapsTo_thicken (hs : s ∈ Ico (0 : ℝ) 1) :
    MapsTo (thicken s) (closedBall 0 6 ×ˢ closedBall 0 1) (closedBall 0 6 ×ˢ closedBall 0 1) := by
  rintro ⟨x, v⟩ ⟨hx, hv⟩
  refine ⟨?_, mem_closedBall_zero_iff.2 (norm_pushBall_le_one hs (mem_closedBall_zero_iff.1 hv))⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  by_cases h1 : 1 ≤ ‖x + 4‖
  · by_cases h2 : 1 ≤ ‖4 - x‖
    · show ‖pushDisc s x‖ ≤ 6
      rwa [pushDisc_of_far s h1 h2]
    · have hlt : ‖x - 4‖ ≤ 1 := by rw [norm_sub_rev]; exact (not_le.1 h2).le
      show ‖pushDisc s x‖ ≤ 6
      rw [show x = 4 + (x - 4) by ring, pushDisc_right s hlt]
      refine (norm_add_le _ _).trans ?_
      have := norm_pushBall_le_one hs hlt
      norm_num
      linarith
  · show ‖pushDisc s x‖ ≤ 6
    rw [show x = -4 + (x + 4) by ring, pushDisc_left s (not_le.1 h1).le]
    refine (norm_add_le _ _).trans ?_
    have := norm_pushBall_le_one hs (not_le.1 h1).le
    norm_num
    linarith

/-- Every point of the unit disc is pushed from one. -/
theorem exists_pushBall_eq (s : ℝ) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ pushBall s z = y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, by simp, by simp [pushBall]⟩
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := intermediate_value_Icc zero_le_one
    (f := fun r : ℝ => (1 + s * max 0 (1 - r)) * r) (by fun_prop)
    (show ‖y‖ ∈ Icc _ _ from ⟨by simp, by simpa using hy⟩)
  have hr' : (1 + s * max 0 (1 - r)) * r = ‖y‖ := hr
  have hn : ‖(r / ‖y‖) • y‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy0)]
  refine ⟨(r / ‖y‖) • y, hn.trans_le hr1, ?_⟩
  rw [pushBall, hn, smul_smul, ← mul_div_assoc, hr', div_self (norm_ne_zero_iff.2 hy0), one_smul]

theorem exists_pushPair (s : ℝ) {a : ℂ × ℂ} (h1 : ‖a.1‖ ≤ 1) (h2 : ‖a.2‖ ≤ 1) :
    ∃ b : ℂ × ℂ, ‖b.1‖ ≤ 1 ∧ ‖b.2‖ ≤ 1 ∧ (pushBall s b.1, pushBall s b.2) = a := by
  obtain ⟨x, hx, hx'⟩ := exists_pushBall_eq s h1
  obtain ⟨y, hy, hy'⟩ := exists_pushBall_eq s h2
  exact ⟨(x, y), hx, hy, Prod.ext hx' hy'⟩

theorem pushDisc_injective (hs : s ∈ Ico (0 : ℝ) 1) : Function.Injective (pushDisc s) := by
  -- a side is kept, since only points of the two discs move
  have side : ∀ x : ℂ, (x.re ≤ 0 → (pushDisc s x).re ≤ 0) ∧
      (¬x.re ≤ 0 → ¬(pushDisc s x).re ≤ 0) := fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩ <;>
      simp only [pushDisc, hx, if_true, if_false, not_le] <;>
      [rcases le_or_gt ‖x + 4‖ 1 with h | h; rcases le_or_gt ‖x - 4‖ 1 with h | h]
    · have := (Complex.re_le_norm _).trans (norm_pushBall_le_one hs h)
      simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat]
      linarith
    · rw [pushBall_of_one_le s h.le]
      simpa using hx
    · have := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_pushBall_le_one hs h))
      simp only [Complex.add_re, Complex.re_ofNat]
      linarith
    · rw [pushBall_of_one_le s h.le]
      simpa using not_le.1 hx
  intro x y h
  by_cases hx : x.re ≤ 0 <;> by_cases hy : y.re ≤ 0
  · simp only [pushDisc, hx, hy, if_true] at h
    exact add_right_cancel (pushBall_injective hs (add_left_cancel h))
  · exact absurd (h ▸ (side x).1 hx) ((side y).2 hy)
  · exact absurd (h.symm ▸ (side y).1 hy) ((side x).2 hx)
  · simp only [pushDisc, hx, hy, if_false] at h
    exact sub_left_injective (pushBall_injective hs (add_left_cancel h))

theorem thicken_injOn (hs : s ∈ Ico (0 : ℝ) 1) {D : Set (ℂ × ℂ)} : InjOn (thicken s) D :=
  fun _ _ _ _ h => Prod.ext (pushDisc_injective hs (congrArg Prod.fst h))
    (pushBall_injective hs (congrArg Prod.snd h))

theorem mem_domain_plumbMate (n : ℤ) {a : ℂ × ℂ} (h1 : ‖a.1‖ ≤ 1) (h2 : ‖a.2‖ ≤ 1) :
    plumbMate n a ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 := by
  have hf : ∀ z : ℂ, ‖sheetFlip (decide (n = -1)) z‖ = ‖z‖ := fun z => by
    rw [sheetFlip]; split_ifs <;> simp
  refine ⟨mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_),
    mem_closedBall_zero_iff.2 ((hf _).trans_le h1)⟩
  rw [hf, Complex.norm_ofNat]
  linarith

variable {X : Type*} [TopologicalSpace X] {n : ℤ} {K : ℂ × ℂ → X}

/-- One box is embedded. -/
theorem eq_of_boxPlace (hK : IsPlumbed n K) {a b : ℂ × ℂ} (a1 : ‖a.1‖ ≤ 1) (a2 : ‖a.2‖ ≤ 1)
    (b1 : ‖b.1‖ ≤ 1) (b2 : ‖b.2‖ ≤ 1) (h : K (boxPlace a) = K (boxPlace b)) : a = b := by
  rcases hK.eq_imp _ (mem_domain_boxPlace a1 a2) _ (mem_domain_boxPlace b1 b2) h with
    e | ⟨c, c1, c2, ⟨-, e⟩ | ⟨-, e⟩⟩
  · exact boxPlace_injective e
  · exact absurd e (boxPlace_ne_plumbMate b1 c2)
  · exact absurd e (boxPlace_ne_plumbMate a1 c2)

/-- The box meets nothing outside the two discs. -/
theorem box_ne_band (hK : IsPlumbed n K) {a : ℂ × ℂ} (a1 : ‖a.1‖ ≤ 1) (a2 : ‖a.2‖ ≤ 1) {x v : ℂ}
    (g1 : 1 < ‖x + 4‖) (g2 : 1 < ‖4 - x‖) (hx : x ∈ closedBall (0 : ℂ) 6) (hv : ‖v‖ ≤ 1) :
    K (boxPlace a) ≠ K (x, v) := fun h => by
  rcases hK.eq_imp _ (mem_domain_boxPlace a1 a2) _ ⟨hx, mem_closedBall_zero_iff.2 hv⟩ h with
    e | ⟨c, c1, c2, ⟨-, e⟩ | ⟨e, -⟩⟩
  · have := congrArg Prod.fst e
    simp only [boxPlace] at this
    rw [← this, add_comm, add_neg_cancel_left] at g1
    exact absurd a1 (not_le.2 g1)
  · have := congrArg Prod.fst e
    simp only [plumbMate] at this
    rw [this, sub_add_cancel_left, norm_neg] at g2
    refine absurd c2 (not_le.2 (g2.trans_le (le_of_eq ?_)))
    rw [sheetFlip]; split_ifs <;> simp
  · have := congrArg Prod.fst e
    simp only at this
    rw [this, add_comm, add_neg_cancel_left] at g1
    exact absurd c1 (not_le.2 g1)

end

end CapModel

end DiscEmbedding
