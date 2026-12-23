import Canon.Lemmas.Braid.Homological.Conf.ActiveSlots

/-!
# Moves of pieces next to two punctures

The moves that keep the intersection classes: a piece shrinks around its zero set, or its
coordinate changes without changing its sign outside a closed set.  By such moves a straight ray
becomes a curved one, a window widens, a curved ray changes its final angle and a segment becomes a
pair of curved rays.  The branches centred at one of two moving points are defined on the products
of pieces where these moves take place.

## Main definitions and results

* `Braid.Config.Piece.Shrinks`, `Braid.Config.Piece.SameSign`, `Braid.Config.Piece.neg`.
* `Braid.Config.TwistSetting.classOf_eq_of_shrinks`,
  `Braid.Config.TwistSetting.classOf_eq_of_sameSign`.
* `Braid.Config.centredSep`, `Braid.Config.swappedSep`: the centred branches.
-/

open Complex Set Metric

namespace Braid

open LKCover

namespace Config

variable {n m : ℕ}

namespace Piece

/-- `A'` is `A` on a smaller region that still contains the zero set. -/
structure Shrinks (A' A : Piece n) : Prop where
  /-- Inside the disc the region is smaller, with the same coordinate. -/
  subset : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ A'.region →
    z ∈ A.region ∧ A'.height z = A.height z
  /-- It contains the zeros. -/
  zero_mem : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ A.region →
    A.height z = 0 → z ∈ A'.region

/-- A piece shrinks to itself. -/
theorem Shrinks.refl (A : Piece n) : Shrinks A A :=
  ⟨fun _ _ _ h => ⟨h, rfl⟩, fun _ _ _ h _ => h⟩

/-- `A'` has the region of `A`, and its coordinate has the same sign outside a closed set inside
the region. -/
structure SameSign (A' A : Piece n) : Prop where
  /-- The regions agree. -/
  region_eq : A'.region = A.region
  /-- The signs agree outside a closed set. -/
  exists_closed : ∃ K : Set (UnmarkedPoint (standardPunctures n)), IsClosed K ∧
    ∀ z, (z ∈ K → (z.1 : ℂ) ∈ A.region) ∧
      ((z.1 : ℂ) ∈ A.region → z ∉ K → 0 < A.height z.1 * A'.height z.1)

/-- A piece has its own signs. -/
theorem SameSign.refl (A : Piece n) : SameSign A A :=
  ⟨rfl, _, A.isClosed_zero, fun _ =>
    ⟨fun h => h.1, fun h hK => mul_self_pos.2 fun h0 => hK ⟨h, h0⟩⟩⟩

/-- The signs agree outside a closed set of the plane. -/
theorem SameSign.of_isClosed {A' A : Piece n} (he : A'.region = A.region) {K : Set ℂ}
    (hK : IsClosed K)
    (hsub : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ K → z ∈ A.region)
    (hsign : ∀ z, ‖z‖ ≤ 1 → z ∈ A.region → z ∉ K → 0 < A.height z * A'.height z) :
    SameSign A' A :=
  ⟨he, (fun z : UnmarkedPoint (standardPunctures n) => (z.1 : ℂ)) ⁻¹' K,
    hK.preimage (continuous_subtype_val.comp continuous_subtype_val), fun z =>
      ⟨hsub _ (mem_closedBall_zero_iff.1 z.1.2) z.2, hsign _ (mem_closedBall_zero_iff.1 z.1.2)⟩⟩

/-- Coordinates of the same sign everywhere on a common region. -/
theorem SameSign.of_iff {A' A : Piece n} (he : A'.region = A.region)
    (hpos : ∀ z ∈ A.region, 0 < A.height z → 0 < A'.height z)
    (hneg : ∀ z ∈ A.region, A.height z < 0 → A'.height z < 0) : SameSign A' A :=
  ⟨he, _, A.isClosed_zero, fun z => ⟨fun h => h.1, fun h hK => by
    rcases lt_trichotomy (A.height z.1) 0 with h' | h' | h'
    · exact mul_pos_of_neg_of_neg h' (hneg _ h h')
    · exact absurd ⟨h, h'⟩ hK
    · exact mul_pos h' (hpos _ h h')⟩⟩

/-- The opposite coordinate. -/
noncomputable def neg (A : Piece n) : Piece n where
  region := A.region
  isOpen_region := A.isOpen_region
  region_subset := A.region_subset
  height z := -A.height z
  continuous_height := A.continuous_height.neg
  isClosed_zero := by
    simpa only [neg_eq_zero] using A.isClosed_zero

/-- Another coordinate with the same zeros. -/
noncomputable def withHeight (A : Piece n) (f : ℂ → ℝ) (hf : Continuous f)
    (h : ∀ z ∈ A.region, f z = 0 ↔ A.height z = 0) : Piece n where
  region := A.region
  isOpen_region := A.isOpen_region
  region_subset := A.region_subset
  height := f
  continuous_height := hf
  isClosed_zero := by
    convert A.isClosed_zero using 1
    ext z
    exact and_congr_right fun hz => h _ hz

/-- Two pieces with a common coordinate, as one. -/
noncomputable def union (A B : Piece n) (f : ℂ → ℝ) (hf : Continuous f)
    (hA : ∀ z ∈ A.region, f z = 0 ↔ A.height z = 0)
    (hB : ∀ z ∈ B.region, f z = 0 ↔ B.height z = 0) : Piece n where
  region := A.region ∪ B.region
  isOpen_region := A.isOpen_region.union B.isOpen_region
  region_subset := union_subset A.region_subset B.region_subset
  height := f
  continuous_height := hf
  isClosed_zero := by
    convert (A.withHeight f hf hA).isClosed_zero.union (B.withHeight f hf hB).isClosed_zero using 1
    ext z
    exact or_and_right

end Piece

namespace TwistSetting

variable (S : TwistSetting n m) (R : Type) [CommRing R] {X X' : ActivePair S.left}

/-- Shrinking both pieces keeps the class. -/
theorem classOf_eq_of_shrinks (hA : X'.fst.Shrinks X.fst) (hB : X'.snd.Shrinks X.snd)
    (hS : ∀ z ∈ X'.fst.region, ∀ w ∈ X'.snd.region, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      X'.sep z w = X.sep z w) : S.classOf X' R = S.classOf X R :=
  S.classOf_eq_of_subset R hA.subset hB.subset hS hA.zero_mem hB.zero_mem

/-- Coordinates of the same signs give the same class. -/
theorem classOf_eq_of_sameSign (hA : X'.fst.SameSign X.fst) (hB : X'.snd.SameSign X.snd)
    (hS : ∀ z ∈ X'.fst.region, ∀ w ∈ X'.snd.region, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      X'.sep z w = X.sep z w) : S.classOf X' R = S.classOf X R := by
  obtain ⟨KA, hKA, hA'⟩ := hA.exists_closed
  obtain ⟨KB, hKB, hB'⟩ := hB.exists_closed
  exact S.classOf_eq_of_sign R hA.region_eq hB.region_eq hS KA KB hKA hKB hA' hB'

end TwistSetting

variable (i : Fin (n - 1))

/-! ### The position of the regions -/

/-- The real part of the coordinate plus or minus one, in units of the disc. -/
theorem twistCoord_re_sub (j : ℕ) (z : ℂ) :
    (twistCoord n i z).re - (twistCoord n i (standardCoord n j : ℂ)).re =
      (z.re - standardCoord n j) * ((n : ℝ) + 1) := by
  simp only [twistCoord_re, ofReal_re]
  ring

/-- Left windows that end before `-π / 2` lie left of the midpoint. -/
theorem re_neg_of_mem_leftRegion {a b : ℝ} (ha : -Real.pi ≤ a) (hab : a ≤ b)
    (hb : b ≤ -(Real.pi / 2)) {z : ℂ} (hz : z ∈ leftRegion n i a b) :
    z ∈ leftHalfRegion i := by
  obtain ⟨⟨him, hr, -, h2⟩, hact⟩ := hz
  set u := twistCoord n i z with hu
  have g := Ray.leftGraph_mem (ha.trans hab) ‖u‖
  rw [Ray.side_neg_iff g.1 (by linarith [Real.pi_pos]) him] at h2
  refine ⟨(twistCoord_im_neg_iff n i z).1 him, (abs_lt.1 hact).1, ?_⟩
  rw [← hu, ← norm_mul_cos_arg, ← Real.cos_neg]
  exact mul_neg_of_pos_of_neg (by linarith) (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
    (by linarith [(Ray.arg_mem_of_im_neg him).1, Real.pi_pos]))

/-- Right windows that start after `-π / 2` lie right of the midpoint. -/
theorem re_pos_of_mem_rightRegion {a b : ℝ} (ha : -(Real.pi / 2) ≤ a) (hab : a ≤ b) (hb : b ≤ 0)
    {z : ℂ} (hz : z ∈ rightRegion n i a b) : z ∈ rightHalfRegion i := by
  obtain ⟨⟨him, hr, h1, -⟩, hact⟩ := hz
  set u := twistCoord n i z with hu
  have g := Ray.rightGraph_mem (hab.trans hb) ‖u‖
  rw [Ray.side_pos_iff (by linarith [Real.pi_pos]) g.2 him] at h1
  refine ⟨(twistCoord_im_neg_iff n i z).1 him, ?_, (abs_lt.1 hact).2⟩
  rw [← hu, ← norm_mul_cos_arg]
  exact mul_pos (by linarith) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith, by linarith [(Ray.arg_mem_of_im_neg him).2, Real.pi_pos]⟩)

/-- A left graph stays before the right graph of a later final angle. -/
theorem leftGraph_le_rightGraph {a b : ℝ} (h : a ≤ b) (r : ℝ) :
    Ray.leftGraph a r ≤ Ray.rightGraph b r := by
  unfold Ray.leftGraph Ray.rightGraph
  nlinarith [Real.pi_pos, Ray.ramp_nonneg r, Ray.ramp_le_one r]

/-- A cut region and a right window beyond it are disjoint, and a point of the cut region is
nearer to the midpoint or has another argument. -/
theorem isCentred_of_cutDomain_rightRegion {a b a' b' : ℝ} (hb : -Real.pi ≤ b) (hba : b ≤ a')
    (hab' : a' ≤ b') (hb' : b' ≤ 0) (hb0 : b < 0) {z w : ℂ} (hz : z ∈ cutDomain i a b)
    (hw : w ∈ rightRegion n i a' b') :
    z ≠ w ∧ IsCentred (twistCoord n i z) (twistCoord n i w) := by
  obtain ⟨him, hr, h1, -⟩ := hw.1
  set u := twistCoord n i z with hu
  set v := twistCoord n i w with hv
  have g' := Ray.rightGraph_mem (hab'.trans hb') ‖v‖
  rw [Ray.side_pos_iff (by linarith) g'.2 him] at h1
  have hmono := Ray.rightGraph_mono hba ‖v‖
  have key : ‖u‖ < ‖v‖ ∨ arg u ≠ arg v := by
    rcases hz.1 with hd | ⟨himu, -, h2⟩
    · exact Or.inl (lt_trans hd hr)
    by_contra hcon
    obtain ⟨hcase, he⟩ := not_or.1 hcon
    rw [not_lt] at hcase
    rw [ne_eq, not_not] at he
    rw [← hu] at himu h2
    have g := Ray.rightGraph_mem hb0.le ‖u‖
    rw [Ray.side_neg_iff (by linarith) g.2 himu, he] at h2
    have hlt : b * Ray.ramp ‖v‖ < b * Ray.ramp ‖u‖ := by
      show Ray.rightGraph b ‖v‖ < Ray.rightGraph b ‖u‖
      linarith
    have hr' : Ray.ramp ‖v‖ ≤ Ray.ramp ‖u‖ := by
      unfold Ray.ramp
      exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
    nlinarith
  refine ⟨fun e => ?_, him, key⟩
  rcases key with h | h
  · simp [u, v, e] at h
  · exact h (by simp [u, v, e])

/-- A cut region and a left window before it are disjoint, and a point of the cut region is
nearer to the midpoint or has another argument. -/
theorem isCentred_of_cutDomain_leftRegion {a b a' b' : ℝ} (ha' : -Real.pi ≤ a') (hab' : a' ≤ b')
    (hba : b' ≤ a) (ha0 : -Real.pi < a) (ha1 : a ≤ 0) {z w : ℂ} (hz : z ∈ cutDomain i a b)
    (hw : w ∈ leftRegion n i a' b') :
    z ≠ w ∧ IsCentred (twistCoord n i z) (twistCoord n i w) := by
  obtain ⟨him, hr, -, h2⟩ := hw.1
  set u := twistCoord n i z with hu
  set v := twistCoord n i w with hv
  have g' := Ray.leftGraph_mem (ha'.trans hab') ‖v‖
  rw [Ray.side_neg_iff g'.1 (by linarith) him] at h2
  have hmono := Ray.leftGraph_mono hba ‖v‖
  have key : ‖u‖ < ‖v‖ ∨ arg u ≠ arg v := by
    rcases hz.1 with hd | ⟨himu, h1, -⟩
    · exact Or.inl (lt_trans hd hr)
    by_contra hcon
    obtain ⟨hcase, he⟩ := not_or.1 hcon
    rw [not_lt] at hcase
    rw [ne_eq, not_not] at he
    rw [← hu] at himu h1
    have g := Ray.leftGraph_mem ha0.le ‖u‖
    rw [Ray.side_pos_iff g.1 (by linarith) himu, he] at h1
    have hlt : Ray.leftGraph a ‖u‖ < Ray.leftGraph a ‖v‖ := by linarith
    have hr' : Ray.ramp ‖v‖ ≤ Ray.ramp ‖u‖ := by
      unfold Ray.ramp
      exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
    unfold Ray.leftGraph at hlt
    nlinarith
  refine ⟨fun e => ?_, him, key⟩
  rcases key with h | h
  · simp [u, v, e] at h
  · exact h (by simp [u, v, e])

/-- Consecutive left windows are disjoint. -/
theorem disjoint_leftRegion {a b a' b' : ℝ} (hb : -Real.pi ≤ b) (hba : b ≤ a') (ha' : a' ≤ 0) :
    Disjoint (leftRegion n i a b) (leftRegion n i a' b') := by
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨him, -, -, h2⟩ := hz.1
  obtain ⟨-, -, h1, -⟩ := hz'.1
  have g := Ray.leftGraph_mem hb ‖twistCoord n i z‖
  have g' := Ray.leftGraph_mem (hb.trans hba) ‖twistCoord n i z‖
  rw [Ray.side_neg_iff g.1 (by linarith) him] at h2
  rw [Ray.side_pos_iff g'.1 (by linarith) him] at h1
  linarith [Ray.leftGraph_mono hba ‖twistCoord n i z‖]

/-- A left window and a right window after it are disjoint. -/
theorem disjoint_leftRegion_rightRegion {a b a' b' : ℝ} (hb : -Real.pi ≤ b) (hba : b ≤ a')
    (ha' : a' ≤ 0) : Disjoint (leftRegion n i a b) (rightRegion n i a' b') := by
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨him, -, -, h2⟩ := hz.1
  obtain ⟨-, -, h1, -⟩ := hz'.1
  have g := Ray.leftGraph_mem hb ‖twistCoord n i z‖
  have g' := Ray.rightGraph_mem ha' ‖twistCoord n i z‖
  rw [Ray.side_neg_iff g.1 (by linarith) him] at h2
  rw [Ray.side_pos_iff (by linarith) g'.2 him] at h1
  linarith [leftGraph_le_rightGraph hba ‖twistCoord n i z‖]

/-- The two half strips are disjoint. -/
theorem disjoint_halfRegion : Disjoint (leftHalfRegion i) (rightHalfRegion i) :=
  Set.disjoint_left.2 fun _ h h' => lt_asymm h.2.2 h'.2.1

/-! ### The moves -/

/-- The strip below the left puncture inside the left half strip. -/
theorem stripPiece_shrinks_leftHalfPiece {a : Fin n} (ha : (a : ℕ) = i) :
    (stripPiece a).Shrinks (leftHalfPiece i) := by
  refine ⟨fun z _ _ hz => ?_, fun z _ _ hz h0 => ⟨hz.1, ?_⟩⟩
  · refine ⟨⟨hz.1, ?_⟩, by simp [stripPiece, leftHalfPiece, ha]⟩
    have h := abs_lt.1 (show |(z.re - standardCoord n i) * ((n : ℝ) + 1)| < 1 / 2 by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity), ← ha]
      exact hz.2)
    have e := twistCoord_re_sub i i z
    rw [twistCoord_left, neg_re, one_re] at e
    constructor <;> linarith
  · simp only [leftHalfPiece] at h0
    rw [ha, h0]
    norm_num

/-- The strip below the right puncture inside the right half strip. -/
theorem stripPiece_shrinks_rightHalfPiece {b : Fin n} (hb : (b : ℕ) = i + 1) :
    (stripPiece b).Shrinks (rightHalfPiece i) := by
  refine ⟨fun z _ _ hz => ?_, fun z _ _ hz h0 => ⟨hz.1, ?_⟩⟩
  · refine ⟨⟨hz.1, ?_⟩, by simp [stripPiece, rightHalfPiece, hb]⟩
    have h := abs_lt.1 (show |(z.re - standardCoord n (i + 1)) * ((n : ℝ) + 1)| < 1 / 2 by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity), ← hb]
      exact hz.2)
    have e := twistCoord_re_sub i (i + 1) z
    rw [twistCoord_right, one_re] at e
    constructor <;> linarith
  · simp only [rightHalfPiece] at h0
    rw [hb, h0]
    norm_num

/-- The straight ray below the left puncture and a curved one have the same sign. -/
theorem leftHalfRayPiece_sameSign {c : ℝ} (hc : -(Real.pi / 2) - angleTol n ≤ c)
    (hc' : c < -(Real.pi / 2)) :
    (leftHalfRayPiece i c hc hc').SameSign (leftHalfPiece i) := by
  refine Piece.SameSign.of_isClosed rfl (isClosed_leftStraightSet n i c)
    (fun z hn hp hz => mem_leftHalfRegion i hc hc' hn hp hz) fun z _ hz hK => ?_
  have him := (twistCoord_im_neg_iff n i z).2 hz.1
  have h := Ray.straight_mul_side_pos him fun hh => hK ⟨hz.1.le, hh⟩
  have e := twistCoord_re_sub i i z
  rw [twistCoord_left, neg_re, one_re, sub_neg_eq_add] at e
  rw [e, mul_right_comm] at h
  exact pos_of_mul_pos_left h (by positivity)

/-- The straight ray below the right puncture and a curved one have the same sign. -/
theorem rightHalfRayPiece_sameSign {c : ℝ} (hc : -(Real.pi / 2) < c)
    (hc' : c ≤ -(Real.pi / 2) + angleTol n) :
    (rightHalfRayPiece i c hc hc').SameSign (rightHalfPiece i) := by
  refine Piece.SameSign.of_isClosed rfl (isClosed_rightStraightSet n i c)
    (fun z hn hp hz => mem_rightHalfRegion i hc hc' hn hp hz) fun z _ hz hK => ?_
  have him := (twistCoord_im_neg_iff n i z).2 hz.1
  have h := Ray.straight_mul_side_pos' him fun hh => hK ⟨hz.1.le, hh⟩
  have e := twistCoord_re_sub i (i + 1) z
  rw [twistCoord_right, one_re] at e
  rw [e, mul_right_comm] at h
  exact pos_of_mul_pos_left h (by positivity)

/-- A window that ends before `-π / 2` inside the left half strip. -/
theorem leftPiece_shrinks_leftHalfRayPiece {a b c : ℝ} (ha : -(Real.pi / 2) - angleTol n ≤ a)
    (hac : a < c) (hcb : c < b) (hb : b ≤ -(Real.pi / 2) + angleTol n)
    (hb0 : b ≤ -(Real.pi / 2)) :
    (leftPiece i a b c ha hac hcb hb).Shrinks
      (leftHalfRayPiece i c (ha.trans hac.le) (hcb.trans_le hb0)) := by
  have := angleTol_lt n
  refine ⟨fun z _ _ hz =>
      ⟨re_neg_of_mem_leftRegion i (by linarith) (hac.le.trans hcb.le) hb0 hz, rfl⟩,
    fun z hn hp hz h0 => ?_⟩
  have h1 : 1 ≤ ‖twistCoord n i z‖ := by
    by_contra hlt
    have := (twistCoord_im_neg_iff n i z).2 hz.1
    change leftSide n i c z = 0 at h0
    rw [leftSide, Ray.leftGraph_of_le_one c (not_le.1 hlt).le, Ray.side_eq] at h0
    simp at h0
    linarith
  have hm := between_mem_leftWindow i (z := z) (by linarith) hac (by linarith) (by linarith) hcb
    (by linarith [Real.pi_pos]) ⟨hz.1.le, h1, h0.ge, h0.le⟩ hp
  exact ⟨hm, mem_activeStrip_of_window i ha hb (hac.le.trans hcb.le) hn (Or.inl hm)⟩

/-- A window that starts after `-π / 2` inside the right half strip. -/
theorem rightPiece_shrinks_rightHalfRayPiece {a b c : ℝ} (ha : -(Real.pi / 2) - angleTol n ≤ a)
    (hac : a < c) (hcb : c < b) (hb : b ≤ -(Real.pi / 2) + angleTol n)
    (ha0 : -(Real.pi / 2) ≤ a) :
    (rightPiece i a b c ha hac hcb hb).Shrinks
      (rightHalfRayPiece i c (ha0.trans_lt hac) (hcb.le.trans hb)) := by
  have := angleTol_lt n
  refine ⟨fun z _ _ hz =>
      ⟨re_pos_of_mem_rightRegion i ha0 (hac.le.trans hcb.le) (by linarith) hz, rfl⟩,
    fun z hn hp hz h0 => ?_⟩
  have h1 : 1 ≤ ‖twistCoord n i z‖ := by
    by_contra hlt
    have := (twistCoord_im_neg_iff n i z).2 hz.1
    change rightSide n i c z = 0 at h0
    rw [rightSide, Ray.rightGraph_of_le_one c (not_le.1 hlt).le, Ray.side_eq] at h0
    simp at h0
    linarith
  have hm := between_mem_rightWindow i (z := z) (by linarith) hac (by linarith) (by linarith) hcb
    (by linarith) ⟨hz.1.le, h1, h0.ge, h0.le⟩ hp
  exact ⟨hm, mem_activeStrip_of_window i ha hb (hac.le.trans hcb.le) hn (Or.inr hm)⟩

/-- A window inside a wider one. -/
theorem leftPiece_shrinks {a b a' b' c : ℝ} (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c)
    (hcb : c < b) (hb : b ≤ -(Real.pi / 2) + angleTol n)
    (ha' : -(Real.pi / 2) - angleTol n ≤ a') (hb' : b' ≤ -(Real.pi / 2) + angleTol n)
    (haa : a' ≤ a) (hbb : b ≤ b') :
    (leftPiece i a b c ha hac hcb hb).Shrinks
      (leftPiece i a' b' c ha' (haa.trans_lt hac) (hcb.trans_le hbb) hb') := by
  have := angleTol_lt n
  refine ⟨fun z _ _ hz => ⟨⟨?_, hz.2⟩, rfl⟩, fun z hn hp hz h0 => ?_⟩
  · obtain ⟨him, hr, h1, h2⟩ := hz.1
    refine ⟨him, hr, ?_, ?_⟩
    · rw [Ray.side_pos_iff (Ray.leftGraph_mem (by linarith) _).1
        (by linarith [(Ray.leftGraph_mem (c := a') (by linarith) ‖twistCoord n i z‖).2]) him]
      rw [Ray.side_pos_iff (Ray.leftGraph_mem (by linarith) _).1
        (by linarith [(Ray.leftGraph_mem (c := a) (by linarith) ‖twistCoord n i z‖).2]) him] at h1
      exact (Ray.leftGraph_mono haa _).trans_lt h1
    · rw [Ray.side_neg_iff (Ray.leftGraph_mem (by linarith) _).1
        (by linarith [(Ray.leftGraph_mem (c := b') (by linarith) ‖twistCoord n i z‖).2]) him]
      rw [Ray.side_neg_iff (Ray.leftGraph_mem (by linarith) _).1
        (by linarith [(Ray.leftGraph_mem (c := b) (by linarith) ‖twistCoord n i z‖).2]) him] at h2
      exact h2.trans_le (Ray.leftGraph_mono hbb _)
  · have hm := between_mem_leftWindow i (z := z) (by linarith) hac (by linarith) (by linarith) hcb
      (by linarith) ⟨((twistCoord_im_neg_iff n i z).1 hz.1.1).le, hz.1.2.1.le, h0.ge, h0.le⟩ hp
    exact ⟨hm, mem_activeStrip_of_window i ha hb (hac.le.trans hcb.le) hn (Or.inl hm)⟩

/-- A curved ray may change its final angle within its window. -/
theorem leftPiece_sameSign {a b c c' : ℝ} (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c)
    (hcb : c < b) (hb : b ≤ -(Real.pi / 2) + angleTol n) (hac' : a < c') (hcb' : c' < b) :
    (leftPiece i a b c' ha hac' hcb' hb).SameSign (leftPiece i a b c ha hac hcb hb) := by
  have := angleTol_lt n
  refine Piece.SameSign.of_isClosed rfl (isClosed_leftBetween n i (min c c') (max c c'))
    (fun z hn hp hz => ?_) fun z _ hz hK => ?_
  · have hm := between_mem_leftWindow i (a := a) (b := b) (by linarith) (lt_min hac hac')
      (min_lt_of_left_lt (by linarith)) (lt_max_of_lt_left (by linarith)) (max_lt hcb hcb')
      (by linarith) hz hp
    exact ⟨hm, mem_activeStrip_of_window i ha hb (hac.le.trans hcb.le) hn (Or.inl hm)⟩
  · obtain ⟨him, hr, -, -⟩ := hz.1
    set u := twistCoord n i z with hu
    have hcs : ∀ {x : ℝ}, a < x → x < b →
        -Real.pi ≤ Ray.leftGraph x ‖u‖ ∧ Ray.leftGraph x ‖u‖ ≤ 0 := fun h h' =>
      ⟨(Ray.leftGraph_mem (by linarith) _).1,
        by linarith [(Ray.leftGraph_mem (c := _) (by linarith : -Real.pi ≤ _) ‖u‖).2]⟩
    have g := hcs hac hcb
    have g' := hcs hac' hcb'
    show 0 < leftSide n i c z * leftSide n i c' z
    rw [leftSide, leftSide, ← hu]
    rcases lt_or_ge (Ray.side (Ray.leftGraph (min c c') ‖u‖) u) 0 with h | h
    · rw [Ray.side_neg_iff (hcs (lt_min hac hac') (min_lt_of_left_lt hcb)).1
        (hcs (lt_min hac hac') (min_lt_of_left_lt hcb)).2 him] at h
      refine mul_pos_of_neg_of_neg ?_ ?_
      · rw [Ray.side_neg_iff g.1 g.2 him]
        exact h.trans_le (Ray.leftGraph_mono (min_le_left _ _) _)
      · rw [Ray.side_neg_iff g'.1 g'.2 him]
        exact h.trans_le (Ray.leftGraph_mono (min_le_right _ _) _)
    · have h' : 0 < Ray.side (Ray.leftGraph (max c c') ‖u‖) u := by
        by_contra h'
        exact hK ⟨((twistCoord_im_neg_iff n i z).1 him).le, hr.le, h, not_lt.1 h'⟩
      rw [Ray.side_pos_iff (hcs (lt_max_of_lt_left hac) (max_lt hcb hcb')).1
        (hcs (lt_max_of_lt_left hac) (max_lt hcb hcb')).2 him] at h'
      refine mul_pos ?_ ?_
      · rw [Ray.side_pos_iff g.1 g.2 him]
        exact (Ray.leftGraph_mono (le_max_left _ _) _).trans_lt h'
      · rw [Ray.side_pos_iff g'.1 g'.2 him]
        exact (Ray.leftGraph_mono (le_max_right _ _) _).trans_lt h'

/-- The disc of the two punctures inside a cut region. -/
theorem discPiece_shrinks_cutPiece (a b : ℝ) : (discPiece i).Shrinks (cutPiece i a b) := by
  refine ⟨fun z _ _ hz => ⟨⟨Or.inl hz, (abs_re_le_norm _).trans_lt
      ((hz : ‖twistCoord n i z‖ < 1).trans (by norm_num))⟩, rfl⟩, fun z _ _ hz h0 => ?_⟩
  rcases hz.1 with h | h
  · exact h
  · exact absurd h.1 (by
      rw [twistCoord_im, show z.im = 0 from h0, zero_mul]
      exact lt_irrefl 0)

/-- The segment and a pair of curved rays have the same sign. -/
theorem cutRaysPiece_sameSign {a b c₁ c₂ : ℝ} (ha : -(Real.pi / 2) - angleTol n ≤ a)
    (hac : a < c₁) (hc₁ : c₁ ≤ -(Real.pi / 2) + angleTol n)
    (hc₂ : -(Real.pi / 2) - angleTol n ≤ c₂) (hcb : c₂ < b)
    (hb : b ≤ -(Real.pi / 2) + angleTol n) :
    (cutRaysPiece i a b c₁ c₂ ha hac hc₁ hc₂ hcb hb).SameSign (cutPiece i a b) := by
  refine Piece.SameSign.of_isClosed rfl (isClosed_cutClosed i c₁ c₂)
    (fun z hn hp hz => mem_cutDomain i ha hac hc₁ hc₂ hcb hb hn hp hz) fun z _ hz hK => ?_
  have hK' : twistCoord n i z ∉ Ray.cutSet c₁ c₂ := fun h => hK ⟨by
    by_contra hlt
    have := h.1
    rw [twistCoord_im] at this
    nlinarith [n.cast_nonneg (α := ℝ), not_le.1 hlt], h⟩
  show 0 < z.im * Ray.cutFun c₁ c₂ (twistCoord n i z)
  rcases Ray.edgeFun_neg_and_cutFun_neg hz.1 hK' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine mul_pos_of_neg_of_neg ((twistCoord_im_neg_iff n i z).1 ?_) h2
    rcases hz.1 with h | h
    · rcases min_lt_iff.1 h1 with h' | h'
      · exact h'
      · rw [Set.mem_ofPred_eq] at h
        linarith
    · exact h.1
  · have h' := (lt_min_iff.1 h1).1
    rw [twistCoord_im] at h'
    exact mul_pos (pos_of_mul_pos_left h' (by positivity)) h2

/-! ### The centred branches -/

/-- Twice the logarithm centred at the second point. -/
noncomputable def centredSep (n i : ℕ) (z w : ℂ) : ℂ :=
  2 * pairLog n i z w

/-- Twice the logarithm centred at the first point, moved by a half turn. -/
noncomputable def swappedSep (n i : ℕ) (z w : ℂ) : ℂ :=
  2 * (pairLog n i w z + Real.pi * I)

/-- The centred logarithm in the units of the disc. -/
theorem exp_pairLog {z w : ℂ} (h : IsCentred (twistCoord n i z) (twistCoord n i w)) :
    exp (pairLog n i z w) = w - z := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [pairLog, exp_sub, exp_centredLog h, ← ofReal_exp, Real.exp_log hpos, twistCoord_sub,
    mul_div_assoc, div_self (by exact_mod_cast hpos.ne'), mul_one]

/-- The centred branch is a branch where pairs are centred at the second point. -/
theorem isSepBranch_centredSep {A B : Set ℂ}
    (h : ∀ z ∈ A, ∀ w ∈ B, IsCentred (twistCoord n i z) (twistCoord n i w)) :
    IsSepBranch A B (centredSep n i) := by
  refine ⟨fun q hq => ?_, fun z hz w hw => ?_⟩
  · refine (continuousAt_const.mul (ContinuousAt.sub ?_ continuousAt_const)).continuousWithinAt
    exact ContinuousAt.comp (f := fun q : ℂ × ℂ => (twistCoord n i q.1, twistCoord n i q.2))
      (g := fun q : ℂ × ℂ => centredLog q.1 q.2) (continuousAt_centredLog (h _ hq.1 _ hq.2))
      (((continuous_twistCoord n i).comp continuous_fst).prodMk
        ((continuous_twistCoord n i).comp continuous_snd)).continuousAt
  · rw [centredSep, two_mul, exp_add, exp_pairLog i (h z hz w hw)]
    ring

/-- The swapped branch is a branch where pairs are centred at the first point. -/
theorem isSepBranch_swappedSep {A B : Set ℂ}
    (h : ∀ z ∈ A, ∀ w ∈ B, IsCentred (twistCoord n i w) (twistCoord n i z)) :
    IsSepBranch A B (swappedSep n i) := by
  refine ⟨fun q hq => ?_, fun z hz w hw => ?_⟩
  · refine (continuousAt_const.mul
      ((ContinuousAt.sub ?_ continuousAt_const).add continuousAt_const)).continuousWithinAt
    exact ContinuousAt.comp (f := fun q : ℂ × ℂ => (twistCoord n i q.2, twistCoord n i q.1))
      (g := fun q : ℂ × ℂ => centredLog q.1 q.2) (continuousAt_centredLog (h _ hq.1 _ hq.2))
      (((continuous_twistCoord n i).comp continuous_snd).prodMk
        ((continuous_twistCoord n i).comp continuous_fst)).continuousAt
  · rw [swappedSep, two_mul, exp_add, exp_add, exp_pairLog i (h z hz w hw), exp_pi_mul_I]
    ring

/-- `lowerLog` of a positive multiple. -/
theorem lowerLog_mul_ofReal {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    lowerLog (w * r) = lowerLog w + Real.log r := by
  rw [lowerLog, lowerLog, ← mul_assoc, mul_comm (I * w), log_ofReal_mul hr
    (mul_ne_zero I_ne_zero hw)]
  ring

/-- On either side of the midpoint the centred branch is the branch `lowerLog`. -/
theorem centredSep_eq_lowerSep {z w : ℂ}
    (h : (z ∈ leftHalfRegion i ∧ w ∈ rightHalfRegion i) ∨
      (z ∈ rightHalfRegion i ∧ w ∈ leftHalfRegion i)) :
    centredSep n i z w = lowerSep z w := by
  have hne : w - z ≠ 0 := sub_ne_zero.2 fun e => by
    subst e
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [lt_asymm h1.2.2 h2.2.1, lt_asymm h1.2.1 h2.2.2]
  have key : centredLog (twistCoord n i z) (twistCoord n i w) =
      lowerLog (twistCoord n i w - twistCoord n i z) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact centredLog_eq_lowerLog_of_re_neg_of_re_pos ((twistCoord_im_neg_iff n i w).2 h2.1)
        ((twistCoord_im_neg_iff n i z).2 h1.1) h1.2.2 h2.2.1
    · exact centredLog_eq_lowerLog_of_re_pos_of_re_neg ((twistCoord_im_neg_iff n i w).2 h2.1)
        ((twistCoord_im_neg_iff n i z).2 h1.1) h1.2.1 h2.2.2
  rw [centredSep, lowerSep, pairLog, key, twistCoord_sub,
    lowerLog_mul_ofReal (by positivity) hne, add_sub_cancel_right]

/-- The branch `lowerLog` for two points in the wrong order is a turn below. -/
theorem lowerSep_eq_of_re_lt {z w : ℂ} (h : w.re < z.re) :
    lowerSep z w = lowerSep w z + ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
  rw [lowerSep, lowerSep, ← neg_sub z w, lowerLog_neg_of_re_pos (by rw [sub_re]; linarith)]
  push_cast
  ring

end Config

end Braid
