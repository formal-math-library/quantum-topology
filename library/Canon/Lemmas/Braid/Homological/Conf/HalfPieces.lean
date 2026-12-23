import Canon.Lemmas.Braid.Homological.Conf.RayPieces

/-!
# Half strips and cut regions next to two punctures

The pieces on which a straight ray is compared with a curved ray, and the segment between two
punctures with a pair of curved rays.

## Main definitions and results

* `Braid.Config.leftHalfPiece`, `Braid.Config.rightHalfPiece`, `Braid.Config.leftHalfRayPiece`,
  `Braid.Config.rightHalfRayPiece`, `Braid.Config.cutPiece`, `Braid.Config.cutRaysPiece`.
* `Braid.Config.mem_leftHalfRegion`, `Braid.Config.mem_rightHalfRegion`,
  `Braid.Config.mem_cutDomain`: the closed sets over which they differ.
-/

open Complex Set Metric

namespace Braid

namespace Config

variable {n : ℕ}

/-- The set between a straight ray and the left ray next to it is closed. -/
theorem isClosed_leftStraightSet (n i : ℕ) (c : ℝ) :
    IsClosed {z : ℂ | z.im ≤ 0 ∧ twistCoord n i z ∈ Ray.straightSet c} :=
  (isClosed_le continuous_im continuous_const).inter
    ((Ray.isClosed_straightSet c).preimage (continuous_twistCoord n i))

/-- The set between a straight ray and the right ray next to it is closed. -/
theorem isClosed_rightStraightSet (n i : ℕ) (c : ℝ) :
    IsClosed {z : ℂ | z.im ≤ 0 ∧
      Ray.mirror (twistCoord n i z) ∈ Ray.straightSet (-Real.pi - c)} :=
  (isClosed_le continuous_im continuous_const).inter
    ((Ray.isClosed_straightSet _).preimage
      ((continuous_star.neg : Continuous Ray.mirror).comp (continuous_twistCoord n i)))

variable (i : Fin (n - 1))

/-- The half strip left of the midpoint. -/
def leftHalfRegion : Set ℂ :=
  {z | z.im < 0 ∧ -(5 / 2) < (twistCoord n i z).re ∧ (twistCoord n i z).re < 0}

/-- The half strip right of the midpoint. -/
def rightHalfRegion : Set ℂ :=
  {z | z.im < 0 ∧ 0 < (twistCoord n i z).re ∧ (twistCoord n i z).re < 5 / 2}

/-- The half strips are open. -/
theorem isOpen_leftHalfRegion : IsOpen (leftHalfRegion i) :=
  (isOpen_lt continuous_im continuous_const).inter
    ((isOpen_lt continuous_const (continuous_re.comp (continuous_twistCoord n i))).inter
      (isOpen_lt (continuous_re.comp (continuous_twistCoord n i)) continuous_const))

/-- The half strips are open. -/
theorem isOpen_rightHalfRegion : IsOpen (rightHalfRegion i) :=
  (isOpen_lt continuous_im continuous_const).inter
    ((isOpen_lt continuous_const (continuous_re.comp (continuous_twistCoord n i))).inter
      (isOpen_lt (continuous_re.comp (continuous_twistCoord n i)) continuous_const))

/-- The left half strip contains the unmarked points between its straight ray and its left
rays. -/
theorem mem_leftHalfRegion {c : ℝ} (hc : -(Real.pi / 2) - angleTol n ≤ c)
    (hc' : c < -(Real.pi / 2)) {z : ℂ} (hn : ‖z‖ ≤ 1)
    (hp : z ∉ punctures (standardPunctures n))
    (hz : z.im ≤ 0 ∧ twistCoord n i z ∈ Ray.straightSet c) : z ∈ leftHalfRegion i := by
  have := angleTol_lt n
  have him : z.im < 0 := by
    refine lt_of_le_of_ne hz.1 fun e => hp (mem_punctures_of_twistCoord i ?_)
    have e0 : (twistCoord n i z).im = 0 := by rw [twistCoord_im, e, zero_mul]
    exact (Ray.eq_or_eq_of_mem_straightSet (by linarith) (by linarith [Real.pi_pos]) hz.2 e0).symm
  exact ⟨him, re_mem_of_mem_straightSet_of_norm_le_one i.isLt hc hc' hn hz.2 him⟩

/-- The right half strip contains the unmarked points between its straight ray and its right
rays. -/
theorem mem_rightHalfRegion {c : ℝ} (hc : -(Real.pi / 2) < c)
    (hc' : c ≤ -(Real.pi / 2) + angleTol n) {z : ℂ} (hn : ‖z‖ ≤ 1)
    (hp : z ∉ punctures (standardPunctures n))
    (hz : z.im ≤ 0 ∧ Ray.mirror (twistCoord n i z) ∈ Ray.straightSet (-Real.pi - c)) :
    z ∈ rightHalfRegion i := by
  have := angleTol_lt n
  have him : z.im < 0 := by
    refine lt_of_le_of_ne hz.1 fun e => hp (mem_punctures_of_twistCoord i ?_)
    have e0 : (twistCoord n i z).im = 0 := by rw [twistCoord_im, e, zero_mul]
    rcases Ray.eq_or_eq_of_mem_straightSet (by linarith) (by linarith [Real.pi_pos]) hz.2
      (by rw [Ray.mirror_im, e0]) with h | h
    · refine Or.inl (Complex.ext ?_ (by simpa using e0))
      have := congrArg Complex.re h
      simp at this
      simp
      linarith
    · refine Or.inr (Complex.ext ?_ (by simpa using e0))
      have := congrArg Complex.re h
      simp at this
      simp
      linarith
  have h := Ray.re_mem_of_mem_straightSet (angleTol_lt n) (by linarith) (by linarith) hz.2
    (by rw [Ray.mirror_im]; exact (twistCoord_im_neg_iff n i z).2 him)
    ((Ray.norm_mirror _).trans_le (norm_twistCoord_le i.isLt hn))
  rw [Ray.mirror_re] at h
  have h2 : 2 * ((n : ℝ) + 1) * angleTol n = 1 / 4 := by
    rw [angleTol]
    field_simp
    ring
  exact ⟨him, by linarith [h.2], by linarith [h.1]⟩

/-- The left half strip with the straight ray. -/
noncomputable def leftHalfPiece : Piece n where
  region := leftHalfRegion i
  isOpen_region := isOpen_leftHalfRegion i
  region_subset := fun _ h => mem_rayDomain_of_im_neg h.1
  height z := z.re - standardCoord n i
  continuous_height := continuous_re.sub continuous_const
  isClosed_zero := isClosed_zero_of (C := {z | z.im ≤ 0 ∧ z.re - standardCoord n i = 0})
    ((isClosed_le continuous_im continuous_const).inter
      (isClosed_eq (continuous_re.sub continuous_const) continuous_const))
    (fun _ hz _ h0 => ⟨hz.1.le, h0⟩) fun z hz _ hp => by
      have e : (twistCoord n i z).re = -1 := by
        have h := congrArg Complex.re (twistCoord_sub i z (standardCoord n i : ℂ))
        rw [re_mul_ofReal, twistCoord_left, sub_re, sub_re, ofReal_re, hz.2, zero_mul, neg_re,
          one_re] at h
        linarith
      refine ⟨⟨lt_of_le_of_ne hz.1 fun e0 => hp (mem_punctures_of_twistCoord i (Or.inl ?_)),
        by linarith, by linarith⟩, hz.2⟩
      exact Complex.ext (by simpa using e) (by rw [twistCoord_im, e0]; simp)

/-- The right half strip with the straight ray. -/
noncomputable def rightHalfPiece : Piece n where
  region := rightHalfRegion i
  isOpen_region := isOpen_rightHalfRegion i
  region_subset := fun _ h => mem_rayDomain_of_im_neg h.1
  height z := z.re - standardCoord n (i + 1)
  continuous_height := continuous_re.sub continuous_const
  isClosed_zero := isClosed_zero_of (C := {z | z.im ≤ 0 ∧ z.re - standardCoord n (i + 1) = 0})
    ((isClosed_le continuous_im continuous_const).inter
      (isClosed_eq (continuous_re.sub continuous_const) continuous_const))
    (fun _ hz _ h0 => ⟨hz.1.le, h0⟩) fun z hz _ hp => by
      have e : (twistCoord n i z).re = 1 := by
        have h := congrArg Complex.re (twistCoord_sub i z (standardCoord n (i + 1) : ℂ))
        rw [re_mul_ofReal, twistCoord_right, sub_re, sub_re, ofReal_re, hz.2, zero_mul,
          one_re] at h
        linarith
      refine ⟨⟨lt_of_le_of_ne hz.1 fun e0 => hp (mem_punctures_of_twistCoord i (Or.inr ?_)),
        by linarith, by linarith⟩, hz.2⟩
      exact Complex.ext (by simpa using e) (by rw [twistCoord_im, e0]; simp)

/-- The left half strip with a left ray. -/
noncomputable def leftHalfRayPiece (c : ℝ) (hc : -(Real.pi / 2) - angleTol n ≤ c)
    (hc' : c < -(Real.pi / 2)) : Piece n where
  region := leftHalfRegion i
  isOpen_region := isOpen_leftHalfRegion i
  region_subset := fun _ h => mem_rayDomain_of_im_neg h.1
  height := leftSide n i c
  continuous_height := continuous_leftSide n i c
  isClosed_zero := isClosed_zero_of (isClosed_leftBetween n i c c)
    (fun z hz _ h0 => ⟨hz.1.le, by
      by_contra hlt
      have := (twistCoord_im_neg_iff n i z).2 hz.1
      rw [leftSide, Ray.leftGraph_of_le_one c (not_le.1 hlt).le, Ray.side_eq] at h0
      simp at h0
      linarith, h0.ge, h0.le⟩)
    fun z hz hn hp => by
      refine ⟨mem_leftHalfRegion i hc hc' hn hp ⟨hz.1,
        ((twistCoord_im n i z).trans_le (mul_nonpos_of_nonpos_of_nonneg hz.1 (by positivity))),
        hz.2.1, ?_⟩, le_antisymm hz.2.2.2 hz.2.2.1⟩
      rcases le_total 0 ((twistCoord n i z).re + 1) with h | h
      · exact Or.inl ⟨h, hz.2.2.2⟩
      · exact Or.inr ⟨h, hz.2.2.1⟩

/-- The right half strip with a right ray. -/
noncomputable def rightHalfRayPiece (c : ℝ) (hc : -(Real.pi / 2) < c)
    (hc' : c ≤ -(Real.pi / 2) + angleTol n) : Piece n where
  region := rightHalfRegion i
  isOpen_region := isOpen_rightHalfRegion i
  region_subset := fun _ h => mem_rayDomain_of_im_neg h.1
  height := rightSide n i c
  continuous_height := continuous_rightSide n i c
  isClosed_zero := isClosed_zero_of (isClosed_rightBetween n i c c)
    (fun z hz _ h0 => ⟨hz.1.le, by
      by_contra hlt
      have := (twistCoord_im_neg_iff n i z).2 hz.1
      rw [rightSide, Ray.rightGraph_of_le_one c (not_le.1 hlt).le, Ray.side_eq] at h0
      simp at h0
      linarith, h0.ge, h0.le⟩)
    fun z hz hn hp => by
      have hside : rightSide n i c z = 0 := le_antisymm hz.2.2.2 hz.2.2.1
      have hs : Ray.side (Ray.leftGraph (-Real.pi - c) ‖Ray.mirror (twistCoord n i z)‖)
          (Ray.mirror (twistCoord n i z)) = 0 := by
        rw [Ray.norm_mirror, Ray.side_mirror, ← Ray.neg_pi_sub_rightGraph, sub_sub_cancel]
        exact neg_eq_zero.2 hside
      refine ⟨mem_rightHalfRegion i hc hc' hn hp ⟨hz.1, ?_, ?_, ?_⟩, hside⟩
      · rw [Ray.mirror_im, twistCoord_im]
        exact mul_nonpos_of_nonpos_of_nonneg hz.1 (by positivity)
      · rw [Ray.norm_mirror]
        exact hz.2.1
      rcases le_total 0 ((Ray.mirror (twistCoord n i z)).re + 1) with h | h
      · exact Or.inl ⟨h, hs.le⟩
      · exact Or.inr ⟨h, hs.ge⟩

/-- The cut region around the segment between the punctures and two rays. -/
def cutDomain (a b : ℝ) : Set ℂ :=
  {z | twistCoord n i z ∈ Ray.cutRegion a b} ∩ activeStrip n i

/-- It is open. -/
theorem isOpen_cutDomain (a b : ℝ) : IsOpen (cutDomain i a b) :=
  ((Ray.isOpen_cutRegion a b).preimage (continuous_twistCoord n i)).inter (isOpen_activeStrip n i)

/-- It lies in the domain of the branch at the punctures. -/
theorem cutDomain_subset (a b : ℝ) : cutDomain i a b ⊆ rayDomain n := fun z hz => by
  rcases hz.1 with h | h
  · exact (discPiece i).region_subset h
  · exact mem_rayDomain_of_im_neg ((twistCoord_im_neg_iff n i z).1 h.1)

/-- The set over which the segment and two rays differ is closed. -/
theorem isClosed_cutClosed (c₁ c₂ : ℝ) :
    IsClosed {z : ℂ | z.im ≤ 0 ∧ twistCoord n i z ∈ Ray.cutSet c₁ c₂} :=
  (isClosed_le continuous_im continuous_const).inter
    ((Ray.isClosed_cutSet c₁ c₂).preimage (continuous_twistCoord n i))

/-- Its unmarked points lie in the cut region around it. -/
theorem mem_cutDomain {a b c₁ c₂ : ℝ} (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c₁)
    (hc₁ : c₁ ≤ -(Real.pi / 2) + angleTol n) (hc₂ : -(Real.pi / 2) - angleTol n ≤ c₂)
    (hcb : c₂ < b) (hb : b ≤ -(Real.pi / 2) + angleTol n) {z : ℂ} (hn : ‖z‖ ≤ 1)
    (hp : z ∉ punctures (standardPunctures n))
    (hz : z.im ≤ 0 ∧ twistCoord n i z ∈ Ray.cutSet c₁ c₂) : z ∈ cutDomain i a b := by
  have := angleTol_lt n
  have hm : twistCoord n i z ∈ Ray.cutRegion a b :=
    Ray.mem_cutRegion_of_mem_cutSet (by linarith) hac (by linarith) (by linarith) hcb
      (by linarith) hz.2 (fun e => hp (mem_punctures_of_twistCoord i (Or.inr e)))
      fun e => hp (mem_punctures_of_twistCoord i (Or.inl e))
  refine ⟨hm, ?_⟩
  rcases lt_or_ge ‖twistCoord n i z‖ 2 with h | h
  · exact (abs_re_le_norm _).trans_lt (h.trans (by norm_num))
  obtain ⟨-, h1 | ⟨hL, hR⟩⟩ := hz.2
  · linarith
  have hw : z ∈ leftBetween n i c₁ c₂ := ⟨hz.1, by linarith, hL, by
    rwa [leftSide, Ray.leftGraph_of_two_le _ h, ← Ray.rightGraph_of_two_le c₂ h]⟩
  rcases le_total a b with hab | hab
  · exact mem_activeStrip_of_window i ha hb hab hn (Or.inl
      (between_mem_leftWindow i (by linarith) hac (by linarith) (by linarith) hcb
        (by linarith) hw hp))
  · exfalso
    have hu : (twistCoord n i z).im < 0 ∧ 1 < ‖twistCoord n i z‖ :=
      im_neg_and_one_lt_of_between i ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (Or.inl hw) hp
    have h1 := hw.2.2.1
    have h2 := hw.2.2.2
    rw [leftSide, Ray.leftGraph_of_two_le _ h, Ray.side_nonneg_iff (by linarith) (by linarith)
      hu.1] at h1
    rw [leftSide, Ray.leftGraph_of_two_le _ h, Ray.side_nonpos_iff (by linarith) (by linarith)
      hu.1] at h2
    linarith

/-- A cut region with the segment. -/
noncomputable def cutPiece (a b : ℝ) : Piece n where
  region := cutDomain i a b
  isOpen_region := isOpen_cutDomain i a b
  region_subset := cutDomain_subset i a b
  height z := z.im
  continuous_height := continuous_im
  isClosed_zero := isClosed_zero_of (C := {z | z.im = 0 ∧ ‖twistCoord n i z‖ ≤ 1})
    ((isClosed_eq continuous_im continuous_const).inter
      (isClosed_le (continuous_twistCoord n i).norm continuous_const))
    (fun z hz _ h0 => ⟨h0, by
      rcases hz.1 with h | h
      · exact le_of_lt h
      · exact absurd h.1 (by rw [twistCoord_im, h0, zero_mul]; exact lt_irrefl 0)⟩)
    fun z hz _ hp => by
      have h : ‖twistCoord n i z‖ < 1 := by
        refine lt_of_le_of_ne hz.2 fun e => hp ?_
        have h0 : (twistCoord n i z).im = 0 := by rw [twistCoord_im, hz.1, zero_mul]
        exact mem_punctures_of_twistCoord i
          (Ray.eq_or_eq_of_im_zero h0 ((Ray.norm_eq_abs_re h0).symm.trans e)).symm
      exact ⟨⟨Or.inl h, (abs_re_le_norm _).trans_lt (h.trans (by norm_num))⟩, hz.1⟩

/-- A cut region with the two rays. -/
noncomputable def cutRaysPiece (a b c₁ c₂ : ℝ) (ha : -(Real.pi / 2) - angleTol n ≤ a)
    (hac : a < c₁) (hc₁ : c₁ ≤ -(Real.pi / 2) + angleTol n)
    (hc₂ : -(Real.pi / 2) - angleTol n ≤ c₂) (hcb : c₂ < b)
    (hb : b ≤ -(Real.pi / 2) + angleTol n) : Piece n where
  region := cutDomain i a b
  isOpen_region := isOpen_cutDomain i a b
  region_subset := cutDomain_subset i a b
  height z := Ray.cutFun c₁ c₂ (twistCoord n i z)
  continuous_height := (Ray.continuous_cutFun c₁ c₂).comp (continuous_twistCoord n i)
  isClosed_zero := isClosed_zero_of (R := cutDomain i a b)
    (f := fun z => Ray.cutFun c₁ c₂ (twistCoord n i z))
    (C := {z | z.im ≤ 0 ∧ 1 ≤ ‖twistCoord n i z‖ ∧ Ray.cutFun c₁ c₂ (twistCoord n i z) = 0})
    ((isClosed_le continuous_im continuous_const).inter
      ((isClosed_le continuous_const (continuous_twistCoord n i).norm).inter
        (isClosed_eq ((Ray.continuous_cutFun c₁ c₂).comp (continuous_twistCoord n i))
          continuous_const)))
    (fun z hz _ h0 => by
      rcases le_or_gt ‖twistCoord n i z‖ 1 with h | h
      · exact absurd h0 (Ray.cutFun_pos_of_norm_le_one h
          (hz.1.imp id fun h' => h'.1)).ne'
      · exact ⟨((twistCoord_im_neg_iff n i z).1 (hz.1.resolve_left
          fun h' => absurd h' h.le.not_gt).1).le, h.le, h0⟩)
    fun z hz hn hp => by
      refine ⟨mem_cutDomain i ha hac hc₁ hc₂ hcb hb hn hp ⟨hz.1, ?_, ?_⟩, hz.2.2⟩
      · rw [twistCoord_im]
        exact mul_nonpos_of_nonpos_of_nonneg hz.1 (by positivity)
      rcases le_or_gt ‖twistCoord n i z‖ 1 with h | h
      · exact Or.inl h
      refine Or.inr ⟨?_, ?_⟩ <;> by_contra hcon
      · exact ((Ray.cutFun_sign_of_one_lt h).2.2 (Or.inl (not_le.1 hcon))).ne hz.2.2
      · exact ((Ray.cutFun_sign_of_one_lt h).2.2 (Or.inr (not_le.1 hcon))).ne hz.2.2

end Config

end Braid
