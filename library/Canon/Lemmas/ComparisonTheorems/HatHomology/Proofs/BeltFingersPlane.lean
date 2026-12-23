/-
Pieces of the plane between two round circles without small boxes on the circles.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerQuarters

/-!
# The places of two fingers of a round circle

The circles of radius one about `± 1 / 2` cut out the half moon, the lens and the tip.  Two fingers
of the right circle start in small boxes about its leftmost and its rightmost point.  The tip and
the half moon without these boxes are still connected and come near to the rest of the circle, and
so are the lens without the origin and the part outside both discs.

## Main definitions

* `ComparisonTheorems.HatHomology.tipCore`: the tip without the two boxes and their mirror images.
* `ComparisonTheorems.HatHomology.leftBox`, `ComparisonTheorems.HatHomology.rightBox`: the boxes.

## Main results

* `ComparisonTheorems.HatHomology.isPreconnected_tipCore`: the tip stays connected.
* `ComparisonTheorems.HatHomology.isPreconnected_ball_diff`: the plane outside a star of radius less than
  two.
-/

open Set Metric Topology Filter

noncomputable section

namespace ComparisonTheorems.HatHomology

open FloerAnalysis.BP

/-- A plane set is connected if it contains a curve that meets every horizontal line of the strip
`-1 < im z < 1`, and with every point the horizontal segment to the curve. -/
theorem isPreconnected_of_slices {X : Set ℂ} {κ : ℝ → ℝ} (hκ : Continuous κ)
    (him : ∀ z ∈ X, z.im ∈ Ioo (-1 : ℝ) 1) (hmem : ∀ y ∈ Ioo (-1 : ℝ) 1, (⟨κ y, y⟩ : ℂ) ∈ X)
    (hseg : ∀ z ∈ X, ∀ x ∈ uIcc z.re (κ z.im), (⟨x, z.im⟩ : ℂ) ∈ X) : IsPreconnected X := by
  have hmk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  refine isPreconnected_of_forall (⟨κ 0, 0⟩ : ℂ) fun z hz => ?_
  refine ⟨(fun x : ℝ => (⟨x, z.im⟩ : ℂ)) '' uIcc z.re (κ z.im) ∪
    (fun y : ℝ => (⟨κ y, y⟩ : ℂ)) '' Ioo (-1) 1, ?_, Or.inr ⟨0, by norm_num, rfl⟩,
    Or.inl ⟨z.re, left_mem_uIcc, rfl⟩, ?_⟩
  · rintro w (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [hseg z hz x hx, hmem y hy]
  · exact (isPreconnected_uIcc.image _
      (hmk.comp (continuous_id.prodMk continuous_const)).continuousOn).union
      (⟨κ z.im, z.im⟩ : ℂ) ⟨_, right_mem_uIcc, rfl⟩ ⟨z.im, him z hz, rfl⟩
      (isPreconnected_Ioo.image _ (hmk.comp (hκ.prodMk continuous_id)).continuousOn)

/-- The open disc of radius two without a star about the origin of radius at most `3 / 2` is
connected. -/
theorem isPreconnected_ball_diff {C : Set ℂ} (h0 : (0 : ℂ) ∈ C) (hC : StarConvex ℝ 0 C)
    (hC' : C ⊆ closedBall 0 (3 / 2)) : IsPreconnected (ball (0 : ℂ) 2 \ C) := by
  have hsub : ball (0 : ℂ) 2 \ closedBall 0 (3 / 2) ⊆ ball (0 : ℂ) 2 \ C :=
    sdiff_subset_sdiff_right hC'
  have hy : ∀ z : ℂ, z ≠ 0 → ‖((7 / 4 / ‖z‖ : ℝ) : ℂ) * z‖ = 7 / 4 := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]
  have hy' : ∀ w : ℂ, ‖w‖ = 7 / 4 → w ∈ ball (0 : ℂ) 2 \ closedBall 0 (3 / 2) := fun w hw => by
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hw]
    norm_num
  refine isPreconnected_of_forall ((7 / 4 : ℝ) : ℂ) fun z hz => ?_
  have hz0 : z ≠ 0 := fun h => hz.2 (h ▸ h0)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  by_cases hzn : 7 / 4 ≤ ‖z‖
  · exact ⟨_, hsub, hy' _ (by rw [Complex.norm_real]; norm_num), ⟨hz.1, by
      rw [mem_closedBall_zero_iff]; linarith⟩, isPreconnected_ball_diff_closedBall 0 (by norm_num)⟩
  rw [not_le] at hzn
  refine ⟨(fun s : ℝ => (s : ℂ) * z) '' Icc 1 (7 / 4 / ‖z‖) ∪
    (ball (0 : ℂ) 2 \ closedBall 0 (3 / 2)), union_subset ?_ hsub,
    Or.inr (hy' _ (by rw [Complex.norm_real]; norm_num)),
    Or.inl ⟨1, ⟨le_rfl, (one_le_div hn).2 hzn.le⟩, by simp⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 < s := one_pos.trans_le hs.1
    refine ⟨?_, fun h => hz.2 ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have := mul_le_mul_of_nonneg_right hs.2 hn.le
      rw [div_mul_cancel₀ _ hn.ne'] at this
      linarith
    · have h1 := hC h (a := 1 - 1 / s) (b := 1 / s)
        (sub_nonneg.2 ((div_le_one hs0).2 hs.1)) (by positivity) (by ring)
      rwa [smul_zero, zero_add, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        one_div_mul_cancel hs0.ne', Complex.ofReal_one, one_mul] at h1
  · exact (isPreconnected_Icc.image _ (by fun_prop)).union (((7 / 4 / ‖z‖ : ℝ) : ℂ) * z)
      ⟨_, ⟨(one_le_div hn).2 hzn.le, le_rfl⟩, rfl⟩ (hy' _ (hy z hz0))
      (isPreconnected_ball_diff_closedBall 0 (by norm_num))

/-- The discs of radius one about `± 1 / 2`, and so their union, are stars about the origin. -/
theorem starConvex_closedBall {c : ℂ} (hc : ‖c‖ = 1 / 2) :
    (0 : ℂ) ∈ closedBall c 1 ∧ StarConvex ℝ 0 (closedBall c 1) ∧
      closedBall c 1 ⊆ closedBall (0 : ℂ) (3 / 2) := by
  have h0 : (0 : ℂ) ∈ closedBall c 1 := by
    rw [mem_closedBall_iff_norm, zero_sub, norm_neg, hc]; norm_num
  exact ⟨h0, (convex_closedBall c 1).starConvex h0, closedBall_subset_closedBall' (by
    rw [dist_zero_right, hc]; norm_num)⟩

/-- The inner side of the right circle without the tip, and the outer side without the half moon,
are connected. -/
theorem isPreconnected_rests :
    IsPreconnected ((ball (1 / 2 : ℂ) 1 \ {0}) \ (closedBall (1 / 2) 1 \ ball (-(1 / 2)) 1)) ∧
      IsPreconnected ((ball (0 : ℂ) 2 \ closedBall (1 / 2) 1) \
        (closedBall (-(1 / 2)) 1 \ ball (1 / 2) 1)) := by
  have e1 : (ball (1 / 2 : ℂ) 1 \ {0}) \ (closedBall (1 / 2) 1 \ ball (-(1 / 2)) 1) =
      lensSet \ {0} := by
    ext z
    refine ⟨fun hz =>
        ⟨⟨by_contra fun h => hz.2 ⟨ball_subset_closedBall hz.1.1, h⟩, hz.1.1⟩, hz.1.2⟩,
      fun hz => ⟨⟨hz.1.2, hz.2⟩, fun h => h.2 hz.1.1⟩⟩
  have e2 : (ball (0 : ℂ) 2 \ closedBall (1 / 2) 1) \ (closedBall (-(1 / 2)) 1 \ ball (1 / 2) 1) =
      ball (0 : ℂ) 2 \ (closedBall (1 / 2) 1 ∪ closedBall (-(1 / 2)) 1) := by
    ext z
    refine ⟨fun hz => ⟨hz.1.1, fun h => h.elim hz.1.2 fun h => hz.2 ⟨h, fun h' =>
      hz.1.2 (ball_subset_closedBall h')⟩⟩, fun hz => ⟨⟨hz.1, fun h => hz.2 (Or.inl h)⟩,
        fun h => hz.2 (Or.inr h.1)⟩⟩
  rw [e1, e2]
  constructor
  · have hb : ball (0 : ℂ) (1 / 2) ⊆ lensSet := subset_inter
      (ball_subset_ball' (by simp; norm_num)) (ball_subset_ball' (by simp; norm_num))
    refine isPreconnected_diff_of_neighbourhood pieces_open.2.2.2.2.2 isClosed_singleton isOpen_ball
      (singleton_subset_iff.2 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))) hb ?_
    simpa using isPreconnected_ball_diff_closedBall (0 : ℂ) (r := 0) (R := 1 / 2) le_rfl
  · obtain ⟨h1, h2, h3⟩ := starConvex_closedBall (c := 1 / 2) (by simp)
    obtain ⟨-, h5, h6⟩ := starConvex_closedBall (c := -(1 / 2)) (by simp)
    exact isPreconnected_ball_diff (Or.inl h1) (h2.union h5) (union_subset h3 h6)

/-- The closed tip and the closed half moon lie in the disc of radius two without its centre. -/
theorem closed_pieces_subset :
    closedBall (1 / 2 : ℂ) 1 \ ball (-(1 / 2)) 1 ⊆ ball (0 : ℂ) 2 \ {0} ∧
      closedBall (-(1 / 2) : ℂ) 1 \ ball (1 / 2) 1 ⊆ ball (0 : ℂ) 2 \ {0} := by
  have hc : ∀ c : ℂ, ‖c‖ = 1 / 2 → closedBall c 1 ⊆ ball (0 : ℂ) 2 ∧ (0 : ℂ) ∈ ball c 1 :=
    fun c hc => ⟨closedBall_subset_ball' (by rw [dist_zero_right, hc]; norm_num), by
      rw [mem_ball, dist_zero_left, hc]; norm_num⟩
  exact ⟨fun v hv => ⟨(hc _ (by simp)).1 hv.1, fun h0 => hv.2 (h0 ▸ (hc _ (by simp)).2)⟩,
    fun v hv => ⟨(hc _ (by simp)).1 hv.1, fun h0 => hv.2 (h0 ▸ (hc _ (by simp)).2)⟩⟩

/-- The box about the leftmost point of the circle about `1 / 2`. -/
def leftBox : Set ℂ :=
  Ioo (-(5 / 8)) (-(3 / 8)) ×ℂ Ioo (-(1 / 8)) (1 / 8)

/-- The box about the rightmost point of the circle about `1 / 2`. -/
def rightBox : Set ℂ :=
  Ioo (11 / 8) (13 / 8) ×ℂ Ioo (-(1 / 8)) (1 / 8)

/-- The lens and the box about the leftmost point. -/
def leftPart : Set ℂ :=
  lensSet ∪ leftBox

/-- The part outside both discs and the box about the rightmost point. -/
def rightPart : Set ℂ :=
  (closedBall (1 / 2) 1 ∪ closedBall (-(1 / 2)) 1)ᶜ ∪ rightBox

/-- The tip without the boxes about `1 / 2` and `3 / 2`. -/
def tipCore : Set ℂ :=
  {z ∈ fingerTip | |z.im| ≤ 1 / 8 → 5 / 8 < z.re ∧ z.re < 11 / 8}

/-- The three discs in coordinates. -/
theorem mem_discs_iff {z : ℂ} :
    ((z ∈ ball (1 / 2 : ℂ) 1 ↔ (z.re - 1 / 2) ^ 2 + z.im ^ 2 < 1) ∧
      (z ∈ closedBall (1 / 2 : ℂ) 1 ↔ (z.re - 1 / 2) ^ 2 + z.im ^ 2 ≤ 1) ∧
      (z ∈ sphere (1 / 2 : ℂ) 1 ↔ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1)) ∧
    (z ∈ ball (-(1 / 2) : ℂ) 1 ↔ (z.re + 1 / 2) ^ 2 + z.im ^ 2 < 1) ∧
      (z ∈ closedBall (-(1 / 2) : ℂ) 1 ↔ (z.re + 1 / 2) ^ 2 + z.im ^ 2 ≤ 1) ∧
      (z ∈ sphere (-(1 / 2) : ℂ) 1 ↔ (z.re + 1 / 2) ^ 2 + z.im ^ 2 = 1) := by
  have h1 := mem_balls_real (c := 1 / 2) (z := z)
  have h2 := mem_balls_real (c := -(1 / 2)) (z := z)
  push_cast at h1 h2
  simp only [sub_neg_eq_add] at h2
  exact ⟨h1, h2⟩

/-- The tip without the boxes in coordinates. -/
theorem mem_tipCore_iff {z : ℂ} : z ∈ tipCore ↔
    ((z.re - 1 / 2) ^ 2 + z.im ^ 2 < 1 ∧ 1 < (z.re + 1 / 2) ^ 2 + z.im ^ 2) ∧
      (|z.im| ≤ 1 / 8 → 5 / 8 < z.re ∧ z.re < 11 / 8) := by
  simp only [tipCore, fingerTip, Set.mem_sdiff, mem_ofPred_eq, mem_discs_iff.1.1,
    mem_discs_iff.2.2.1, not_le]

/-- **The tip without the boxes is connected.** -/
theorem isPreconnected_tipCore : IsPreconnected tipCore := by
  have hs : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < √(1 - y ^ 2) ∧ √(1 - y ^ 2) ^ 2 = 1 - y ^ 2 := fun y hy =>
    ⟨Real.sqrt_pos.2 (by nlinarith [hy.1, hy.2]), Real.sq_sqrt (by nlinarith [hy.1, hy.2])⟩
  have him : ∀ z ∈ tipCore, z.im ∈ Ioo (-1 : ℝ) 1 := fun z hz => by
    obtain ⟨⟨h1, -⟩, -⟩ := mem_tipCore_iff.1 hz
    exact ⟨by nlinarith [sq_nonneg (z.re - 1 / 2)], by nlinarith [sq_nonneg (z.re - 1 / 2)]⟩
  have hsmall : ∀ y : ℝ, |y| ≤ 1 / 8 → 3 / 4 < √(1 - y ^ 2) := fun y hy =>
    Real.lt_sqrt_of_sq_lt (by nlinarith [abs_nonneg y, sq_abs y])
  refine isPreconnected_of_slices (κ := fun y => 1 / 2 + √(1 - y ^ 2) / 2) (by fun_prop) him
    (fun y hy => ?_) fun z hz x hx => ?_
  · obtain ⟨h0, h2⟩ := hs y hy
    refine mem_tipCore_iff.2 ⟨⟨by simp only; nlinarith, by simp only; nlinarith⟩, fun h => ?_⟩
    have := hsmall y h
    exact ⟨by simp only; linarith, by simp only; nlinarith⟩
  · obtain ⟨h0, h2⟩ := hs z.im (him z hz)
    obtain ⟨⟨h3, h4⟩, h5⟩ := mem_tipCore_iff.1 hz
    have hre : -(1 / 2) < z.re := by nlinarith [sq_nonneg z.im]
    have hκ1 : √(1 - z.im ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg z.im])
    refine mem_tipCore_iff.2 ⟨⟨?_, ?_⟩, fun h => ?_⟩
    · simp only
      rcases mem_uIcc.1 hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · rcases le_total x (1 / 2) with h | h <;> nlinarith
      · rcases le_total x (1 / 2) with h | h <;> nlinarith
    · simp only
      rcases mem_uIcc.1 hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> nlinarith
    · have h6 := hsmall _ h
      have h7 := h5 h
      simp only
      rcases mem_uIcc.1 hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩

/-- The boxes are open, connected and lie in the disc of radius two without its centre. -/
theorem boxes_spec : (IsOpen leftBox ∧ IsPreconnected leftBox ∧ leftBox ⊆ ball (0 : ℂ) 2 \ {0}) ∧
    IsOpen rightBox ∧ IsPreconnected rightBox ∧ rightBox ⊆ ball (0 : ℂ) 2 \ {0} := by
  have hpre : ∀ a b c d : ℝ, IsPreconnected (Ioo a b ×ℂ Ioo c d) := fun a b c d =>
    (((convex_Ioo a b).linear_preimage Complex.reLm).inter
      ((convex_Ioo c d).linear_preimage Complex.imLm)).isPreconnected
  have hsub : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 < 4 → z.re ≠ 0 → z ∈ ball (0 : ℂ) 2 \ {0} :=
    fun z hz hz0 => ⟨by
      rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg z) zero_le_two, Complex.sq_norm,
        Complex.normSq_apply]
      linarith, fun h => hz0 (by rw [mem_singleton_iff.1 h, Complex.zero_re])⟩
  exact ⟨⟨isOpen_Ioo.reProdIm isOpen_Ioo, hpre _ _ _ _, fun z ⟨⟨h1, h2⟩, h3, h4⟩ =>
      hsub z (by nlinarith) (by linarith)⟩, isOpen_Ioo.reProdIm isOpen_Ioo, hpre _ _ _ _,
    fun z ⟨⟨h1, h2⟩, h3, h4⟩ => hsub z (by nlinarith) (by linarith)⟩

/-- The two parts in coordinates. -/
theorem mem_parts_iff {z : ℂ} :
    (z ∈ leftPart ↔ ((z.re + 1 / 2) ^ 2 + z.im ^ 2 < 1 ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 < 1) ∨
      (-(5 / 8) < z.re ∧ z.re < -(3 / 8)) ∧ -(1 / 8) < z.im ∧ z.im < 1 / 8) ∧
    (z ∈ rightPart ↔ (1 < (z.re - 1 / 2) ^ 2 + z.im ^ 2 ∧ 1 < (z.re + 1 / 2) ^ 2 + z.im ^ 2) ∨
      (11 / 8 < z.re ∧ z.re < 13 / 8) ∧ -(1 / 8) < z.im ∧ z.im < 1 / 8) := by
  constructor
  · simp only [leftPart, lensSet, leftBox, mem_union, mem_inter_iff, mem_discs_iff.1.1,
      mem_discs_iff.2.1, Complex.mem_reProdIm, mem_Ioo]
  · simp only [rightPart, rightBox, mem_union, mem_compl_iff, mem_discs_iff.1.2.1,
      mem_discs_iff.2.2.1, Complex.mem_reProdIm, mem_Ioo, not_or, not_le]

/-- The two parts are disjoint. -/
theorem disjoint_parts : Disjoint leftPart rightPart := by
  refine disjoint_left.2 fun z hz hz' => ?_
  rcases mem_parts_iff.1.1 hz with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ <;>
    rcases mem_parts_iff.2.1 hz' with ⟨h5, h6⟩ | ⟨⟨h5, h6⟩, h7, h8⟩ <;> nlinarith

/-- The parts miss the left circle, and of the right one they hold only points near the leftmost and
the rightmost one. -/
theorem mem_parts_of_mem_sphere {z : ℂ} :
    (z ∈ sphere (-(1 / 2) : ℂ) 1 → z ∉ leftPart ∧ z ∉ rightPart) ∧
      (z ∈ sphere (1 / 2 : ℂ) 1 → (z ∈ leftPart → z.re < -(3 / 8)) ∧
        (z ∈ rightPart → 11 / 8 < z.re)) := by
  rw [mem_discs_iff.1.2.2, mem_discs_iff.2.2.2, mem_parts_iff.1, mem_parts_iff.2]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;>
    rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) <;> nlinarith

/-- The parts miss the tip and the half moon without the boxes. -/
theorem notMem_parts_of_tipCore {z : ℂ} (hz : z ∈ tipCore ∨ -z ∈ tipCore) :
    z ∉ leftPart ∧ z ∉ rightPart := by
  rw [mem_parts_iff.1, mem_parts_iff.2]
  simp only [mem_tipCore_iff, Complex.neg_re, Complex.neg_im, abs_neg] at hz
  constructor
  · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · rcases hz with ⟨⟨h5, h6⟩, -⟩ | ⟨⟨h5, h6⟩, -⟩ <;> nlinarith
    · have := abs_le.2 ⟨h3.le, h4.le⟩
      rcases hz with ⟨-, h7⟩ | ⟨-, h7⟩ <;> linarith [(h7 this).1, (h7 this).2]
  · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · rcases hz with ⟨⟨h5, h6⟩, -⟩ | ⟨⟨h5, h6⟩, -⟩ <;> nlinarith
    · have := abs_le.2 ⟨h3.le, h4.le⟩
      rcases hz with ⟨-, h7⟩ | ⟨-, h7⟩ <;> linarith [(h7 this).1, (h7 this).2]

end ComparisonTheorems.HatHomology
