/-
The pieces of a finger disc and the quarters where its circles meet.
-/
import Canon.Lemmas.FloerAnalysis.BP.CrossingSigns
import Canon.Lemmas.FloerAnalysis.BP.FingerDisc
import Canon.Lemmas.FloerAnalysis.BP.FingerPlaneArcs
import Canon.Lemmas.FloerAnalysis.BP.PairPeriodic
import Canon.Lemmas.Jordan.Arc

/-!
# The pieces of a finger disc

The images of the half moon, the tip and the lens of a finger disc are open, the first and the
last meet no circle of the larger diagram, and they end at the two new circles.  At the common
points of the new circles the quarters are, in turn, in the lens, the half moon, the part outside
and the tip; so the disc is a finger at the basepoint of the region of its leftmost part.

## Main results

* `FloerAnalysis.BP.IsFingerDisc.mem_lower_iff`, `FloerAnalysis.BP.IsFingerDisc.mem_upper_iff`:
  the circles in the disc.
* `FloerAnalysis.BP.IsFingerDisc.isFinger`: the finger.
-/

open Set Metric Filter Topology Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.BP

/-- The pieces and their closures lie in the disc of radius two, and the part outside too. -/
theorem pieces_subset :
    halfMoon ⊆ closedBall (0 : ℂ) 2 ∧ fingerTip ⊆ closedBall (0 : ℂ) 2 ∧
      lensSet ⊆ closedBall (0 : ℂ) 2 ∧ outerSet ⊆ closedBall (0 : ℂ) 2 := by
  obtain ⟨h1, -, -⟩ := ball_half_subset (c := -(1 / 2)) (by simp)
  have h1' : ball (-(1 / 2) : ℂ) 1 ⊆ closedBall (0 : ℂ) 2 :=
    (ball_subset_ball (by norm_num)).trans h1
  have h2 : ball (1 / 2 : ℂ) 1 ⊆ closedBall (0 : ℂ) 2 :=
    (ball_subset_ball (by norm_num)).trans (ball_half_subset (c := 1 / 2) (by simp)).1
  exact ⟨fun w hw => h1' hw.1, fun w hw => h2 hw.1, fun w hw => h1' hw.1, fun w hw => h1 hw.1.1⟩

/-- The pieces are open and connected. -/
theorem pieces_open :
    IsOpen halfMoon ∧ IsOpen fingerTip ∧ IsOpen lensSet ∧ IsPreconnected halfMoon ∧
      IsPreconnected fingerTip ∧ IsPreconnected lensSet := by
  refine ⟨isOpen_ball.sdiff isClosed_closedBall, isOpen_ball.sdiff isClosed_closedBall,
    isOpen_ball.inter isOpen_ball, ?_, ?_, ?_⟩
  · obtain ⟨E, hc, -, hop, -⟩ := exists_halfMoon_disc
    exact hop ▸ (convex_ball _ _).isPreconnected.image E (hc.mono ball_subset_closedBall)
  · obtain ⟨E, hc, -, hop, -⟩ := exists_fingerTip_disc
    exact hop ▸ (convex_ball _ _).isPreconnected.image E (hc.mono ball_subset_closedBall)
  · exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected

/-- The pieces miss the two round circles and one another. -/
theorem pieces_notMem_sphere {w : ℂ} (hw : w ∈ halfMoon ∨ w ∈ fingerTip ∨ w ∈ lensSet ∨
    w ∈ outerSet) : w ∉ sphere (-(1 / 2) : ℂ) 1 ∧ w ∉ sphere (1 / 2 : ℂ) 1 := by
  simp only [halfMoon, fingerTip, lensSet, outerSet, mem_inter_iff, Set.mem_sdiff, mem_ball,
    mem_closedBall, mem_sphere, not_le] at hw ⊢
  rcases hw with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨⟨-, h⟩, h'⟩ <;> constructor <;> intro e <;> linarith

namespace IsFingerDisc

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {O : Set ℂ}

/-- In the disc of radius two the lower circles are the left round circle and the old ones. -/
theorem mem_lower_iff (h : IsFingerDisc D R φ O) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 2) :
    φ w ∈ circleSet h.pairData.addPair.lower ↔
      w ∈ sphere (-(1 / 2) : ℂ) 1 ∨ φ w ∈ circleSet D.lower := by
  rw [h.pairData.circleSet_lower, mem_union,
    show range h.pairData.a = φ '' sphere (-(1 / 2)) 1 from range_discCircle φ _]
  exact or_congr_left ((h.isDisc.injOn.mono h.subset).mem_image_iff
    (ball_half_subset (by simp)).2.1 hw)

/-- In the disc of radius two the upper circles are the right round circle. -/
theorem mem_upper_iff (h : IsFingerDisc D R φ O) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 2) :
    φ w ∈ circleSet h.pairData.addPair.upper ↔ w ∈ sphere (1 / 2 : ℂ) 1 := by
  have hold : φ w ∉ circleSet D.upper := fun hu =>
    disjoint_left.1 h.avoids (mem_image_of_mem φ hw) (Or.inl (Or.inl hu))
  rw [h.pairData.circleSet_upper, mem_union,
    show range h.pairData.b = φ '' sphere (1 / 2) 1 from range_discCircle φ _,
    or_iff_left hold]
  exact (h.isDisc.injOn.mono h.subset).mem_image_iff (ball_half_subset (by simp)).2.1 hw

/-- The old lower circles miss the part about `-1 / 2`. -/
theorem notMem_lower_of_left (h : IsFingerDisc D R φ O) {w : ℂ}
    (hw : w ∈ closedBall (-(1 / 2) : ℂ) (7 / 5)) : φ w ∉ circleSet D.lower :=
  fun hl => disjoint_left.1 h.avoids_lower (mem_image_of_mem φ hw) hl

/-- The half moon, the lens and the part outside meet no circle. -/
theorem notMem_circles (h : IsFingerDisc D R φ O) {w : ℂ}
    (hw : w ∈ halfMoon ∨ w ∈ lensSet ∨ w ∈ outerSet) :
    φ w ∉ circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper := by
  obtain ⟨s1, -, s3, s4⟩ := pieces_subset
  have h2 : w ∈ closedBall (0 : ℂ) 2 := by
    rcases hw with hw | hw | hw
    exacts [s1 hw, s3 hw, s4 hw]
  obtain ⟨hna, hnb⟩ := pieces_notMem_sphere (hw.imp_right Or.inr)
  have hsub : w ∈ closedBall (-(1 / 2) : ℂ) (7 / 5) := by
    rcases hw with hw | hw | hw
    exacts [closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hw.1),
      closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hw.1),
      ball_subset_closedBall hw.1.1]
  rw [mem_union, h.mem_lower_iff h2, h.mem_upper_iff h2]
  exact not_or.2 ⟨not_or.2 ⟨hna, h.notMem_lower_of_left hsub⟩, hnb⟩

/-- The two common points of the new circles. -/
theorem range_inter_eq (h : IsFingerDisc D R φ O) :
    range h.pairData.a ∩ range h.pairData.b = {φ crossPoint, φ (-crossPoint)} ∧
      φ crossPoint ≠ φ (-crossPoint) := by
  have hs : ∀ c : ℂ, ‖c‖ = 1 / 2 → sphere c 1 ⊆ O := fun c hc =>
    (ball_half_subset hc).2.1.trans h.subset
  obtain ⟨heq, hne⟩ := sphere_inter_sphere
  have hmem : ∀ w ∈ ({crossPoint, -crossPoint} : Set ℂ), w ∈ O := fun w hw =>
    hs _ (by simp) (heq.ge hw).2
  refine ⟨?_, fun he => hne (h.isDisc.injOn (hmem _ (Or.inl rfl)) (hmem _ (Or.inr rfl)) he)⟩
  rw [show range h.pairData.a = φ '' sphere (-(1 / 2)) 1 from range_discCircle φ _,
    show range h.pairData.b = φ '' sphere (1 / 2) 1 from range_discCircle φ _,
    ← (h.isDisc.injOn).image_inter (hs _ (by simp)) (hs _ (by simp)), heq, image_pair]

/-- The closure of the image of a piece is the image of its closed piece, and what is added lies
on the new circles. -/
theorem closure_piece (h : IsFingerDisc D R φ O) {G K : Set ℂ} (hK : IsCompact K)
    (hK2 : K ⊆ closedBall (0 : ℂ) 2) (hGK : G ⊆ K)
    (hdiff : K \ G ⊆ sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1) :
    closure (φ '' G) ⊆ φ '' K ∧
      φ '' K \ φ '' G ⊆ range h.pairData.a ∪ range h.pairData.b := by
  have hc : IsClosed (φ '' K) :=
    (hK.image_of_continuousOn
      (h.isDisc.contMDiffOn.continuousOn.mono (hK2.trans h.subset))).isClosed
  refine ⟨closure_minimal (image_mono hGK) hc, ?_⟩
  rintro _ ⟨⟨w, hw, rfl⟩, hwG⟩
  rw [show range h.pairData.a = φ '' sphere (-(1 / 2)) 1 from range_discCircle φ _,
    show range h.pairData.b = φ '' sphere (1 / 2) 1 from range_discCircle φ _, ← image_union]
  exact mem_image_of_mem φ (hdiff ⟨hw, fun hG => hwG (mem_image_of_mem φ hG)⟩)

/-- The three closed pieces. -/
theorem closed_pieces :
    (IsCompact (closedBall (-(1 / 2) : ℂ) 1 \ ball (1 / 2) 1) ∧
      IsCompact (closedBall (1 / 2 : ℂ) 1 \ ball (-(1 / 2)) 1)) ∧
    (closedBall (-(1 / 2) : ℂ) 1 \ ball (1 / 2) 1) \ halfMoon ⊆
      sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1 ∧
    (closedBall (1 / 2 : ℂ) 1 \ ball (-(1 / 2)) 1) \ fingerTip ⊆
      sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1 := by
  refine ⟨⟨(isCompact_closedBall _ _).diff isOpen_ball,
      (isCompact_closedBall _ _).diff isOpen_ball⟩,
    ?_, ?_⟩ <;> rintro w ⟨⟨h1, h2⟩, h3⟩ <;>
    simp only [halfMoon, fingerTip, Set.mem_sdiff, mem_ball, mem_closedBall, mem_sphere, not_and,
      not_not, mem_union, not_lt] at h1 h2 h3 ⊢
  · rcases h1.lt_or_eq with h | h
    exacts [Or.inr (le_antisymm (h3 h) h2), Or.inl h]
  · rcases h1.lt_or_eq with h | h
    exacts [Or.inl (le_antisymm (h3 h) h2), Or.inr h]

/-- **A finger disc is a finger.** -/
theorem isFinger (h : IsFingerDisc D R φ O) {j : Fin D.k}
    (hj : φ (-(9 / 5)) ∈ connectedComponentIn
      (circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper)ᶜ (D.w j)) :
    h.pairData.IsFinger (φ '' halfMoon) (φ '' fingerTip) j := by
  obtain ⟨o1, o2, -, -⟩ := pieces_open
  obtain ⟨s1, s2, s3, s4⟩ := pieces_subset
  obtain ⟨⟨k1, k2⟩, d1, d2⟩ := closed_pieces
  have hinj := h.isDisc.injOn.mono h.subset
  have hfr : ∀ {G K : Set ℂ}, IsOpen G → G ⊆ O → IsCompact K → K ⊆ closedBall (0 : ℂ) 2 → G ⊆ K →
      K \ G ⊆ sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1 →
      frontier (φ '' G) ⊆ range h.pairData.a ∪ range h.pairData.b := by
    intro G K hG hGO hK hK2 hGK hdiff x hx
    rw [(h.isDisc.isOpen_image hG hGO).frontier_eq] at hx
    obtain ⟨c1, c2⟩ := h.closure_piece hK hK2 hGK hdiff
    exact c2 ⟨c1 hx.1, hx.2⟩
  refine ⟨h.isDisc.isOpen_image o1 (s1.trans h.subset),
    h.isDisc.isOpen_image o2 (s2.trans h.subset),
    hfr o1 (s1.trans h.subset) k1 (sdiff_subset.trans (ball_half_subset (by simp)).2.2)
      (fun w hw => ⟨ball_subset_closedBall hw.1, fun hb => hw.2 (ball_subset_closedBall hb)⟩) d1,
    hfr o2 (s2.trans h.subset) k2 (sdiff_subset.trans (ball_half_subset (by simp)).2.2)
      (fun w hw => ⟨ball_subset_closedBall hw.1, fun hb => hw.2 (ball_subset_closedBall hb)⟩) d2,
    ?_, ?_, fun m => ?_, fun e he => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hV
    exact hw.2 (ball_subset_closedBall ((hinj.mem_image_iff s2 (s1 hw)).1 hV).1)
  · have h0 : ∀ c : ℂ, ‖c‖ = 1 / 2 → (0 : ℂ) ∈ closedBall c 1 := fun c hc => by
      rw [mem_closedBall_iff_norm, zero_sub, norm_neg, hc]; norm_num
    rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · obtain rfl := hinj (s1 hw) (mem_closedBall_self zero_le_two) he
      exact hw.2 (h0 _ (by simp))
    · obtain rfl := hinj (s2 hw) (mem_closedBall_self zero_le_two) he
      exact hw.2 (h0 _ (by simp))
  · have hw' : ∀ {G : Set ℂ}, G ⊆ closedBall (0 : ℂ) 2 → D.w m ∉ φ '' G := fun hG hmem =>
      disjoint_left.1 h.avoids (image_mono hG hmem) (Or.inl (Or.inr ⟨m, rfl⟩))
    exact fun hm => hm.elim (hw' s1) (hw' s2)
  · -- the quarters
    rw [h.range_inter_eq.1] at he
    obtain ⟨z, hz, rfl⟩ : ∃ z : ℂ, (z.re = 0 ∧ z.im ^ 2 = 3 / 4) ∧ φ z = e := by
      rcases he with he | he
      · exact ⟨crossPoint, ⟨rfl, crossPoint_im_sq⟩, he.symm⟩
      · exact ⟨-crossPoint, ⟨neg_zero, by rw [Complex.neg_im, neg_sq]; exact crossPoint_im_sq⟩,
          (mem_singleton_iff.1 he).symm⟩
    obtain ⟨hzre, hzim⟩ := hz
    have eN : ∀ v : ℂ, ‖v + 1 / 2‖ ^ 2 = (v.re + 1 / 2) ^ 2 + v.im ^ 2 ∧
        ‖v - 1 / 2‖ ^ 2 = (v.re - 1 / 2) ^ 2 + v.im ^ 2 := fun v => by
      constructor <;> rw [Complex.sq_norm, Complex.normSq_apply] <;> norm_num <;> ring
    have hza : ‖z + 1 / 2‖ = 1 ∧ ‖z - 1 / 2‖ = 1 := by
      obtain ⟨q1, q2⟩ := eN z
      rw [hzre, hzim] at q1 q2
      exact ⟨by nlinarith [norm_nonneg (z + 1 / 2)], by nlinarith [norm_nonneg (z - 1 / 2)]⟩
    have hball : ball z (1 / 5) ⊆ ball (-(1 / 2) : ℂ) (7 / 5) := ball_subset_ball' (by
      rw [dist_eq_norm, sub_neg_eq_add, hza.1]; norm_num)
    have hb2 : ball z (1 / 5) ⊆ closedBall (0 : ℂ) 2 :=
      hball.trans (ball_half_subset (c := -(1 / 2)) (by simp)).1
    set U := φ '' ball z (1 / 5)
    have hU : U ∈ 𝓝 (φ z) := (h.isDisc.isOpen_image isOpen_ball (hb2.trans h.subset)).mem_nhds
      ⟨z, mem_ball_self (by norm_num), rfl⟩
    set g := Function.invFunOn φ (closedBall (0 : ℂ) 2)
    have hg : ContinuousOn g U := (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _)
      (h.isDisc.contMDiffOn.continuousOn.mono h.subset) hinj).mono (image_mono hb2)
    have hgl : ∀ w ∈ closedBall (0 : ℂ) 2, g (φ w) = w := fun w hw => hinj.leftInvOn_invFunOn hw
    have hza' : ∀ x ∈ U, x ∈ circleSet h.pairData.addPair.lower ↔ 1 - ‖g x + 1 / 2‖ = 0 := by
      rintro _ ⟨w, hw, rfl⟩
      rw [h.mem_lower_iff (hb2 hw), or_iff_left
        (h.notMem_lower_of_left (ball_subset_closedBall (hball hw))), hgl w (hb2 hw),
        mem_sphere_iff_norm, sub_neg_eq_add, sub_eq_zero, eq_comm]
    have hzb' : ∀ x ∈ U, x ∈ circleSet h.pairData.addPair.upper ↔ 1 - ‖g x - 1 / 2‖ = 0 := by
      rintro _ ⟨w, hw, rfl⟩
      rw [h.mem_upper_iff (hb2 hw), hgl w (hb2 hw), mem_sphere_iff_norm, sub_eq_zero, eq_comm]
    have hnear : ∀ i : ZMod 4, ∃ᶠ x in 𝓝 (φ z),
        0 < (-1 : ℝ) ^ ((i.val + 1) / 2) * (1 - ‖g x - 1 / 2‖) ∧
          0 < (-1 : ℝ) ^ (i.val / 2) * (1 - ‖g x + 1 / 2‖) := by
      -- points of all four kinds near the common point
      intro i
      obtain ⟨α, β, hsign⟩ : ∃ α β : ℝ, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
          0 < (-1 : ℝ) ^ ((i.val + 1) / 2) * (1 - ‖(⟨α * δ, z.im * (1 + β * δ)⟩ : ℂ) - 1 / 2‖) ∧
          0 < (-1 : ℝ) ^ (i.val / 2) * (1 - ‖(⟨α * δ, z.im * (1 + β * δ)⟩ : ℂ) + 1 / 2‖) := by
        have key : ∀ α β δ : ℝ,
            ‖(⟨α * δ, z.im * (1 + β * δ)⟩ : ℂ) + 1 / 2‖ ^ 2 - 1 =
                α * δ + (α * δ) ^ 2 + 3 / 4 * (2 * β * δ + (β * δ) ^ 2) ∧
              ‖(⟨α * δ, z.im * (1 + β * δ)⟩ : ℂ) - 1 / 2‖ ^ 2 - 1 =
                -(α * δ) + (α * δ) ^ 2 + 3 / 4 * (2 * β * δ + (β * δ) ^ 2) := fun α β δ => by
          obtain ⟨q1, q2⟩ := eN ⟨α * δ, z.im * (1 + β * δ)⟩
          rw [q1, q2, mul_pow, hzim]
          constructor <;> ring
        have hh : ∀ v : ℂ, (‖v‖ ^ 2 - 1 < 0 → 0 < 1 - ‖v‖) ∧
            (0 < ‖v‖ ^ 2 - 1 → 0 < -1 * (1 - ‖v‖)) := fun v =>
          ⟨fun e => by nlinarith [norm_nonneg v], fun e => by nlinarith [norm_nonneg v]⟩
        rcases quarter_cases i with rfl | rfl | rfl | rfl
        · refine ⟨0, -1, fun δ hδ => ?_⟩
          obtain ⟨k1, k2⟩ := key 0 (-1) δ
          simp only [ZMod.val_zero, Nat.reduceAdd, Nat.reduceDiv, pow_zero, one_mul]
          refine ⟨(hh _).1 ?_, (hh _).1 ?_⟩ <;> nlinarith [hδ.1, hδ.2]
        · refine ⟨-1, 0, fun δ hδ => ?_⟩
          obtain ⟨k1, k2⟩ := key (-1) 0 δ
          simp only [show (1 : ZMod 4).val = 1 from rfl, Nat.reduceAdd, Nat.reduceDiv, pow_one,
            pow_zero, one_mul]
          refine ⟨(hh _).2 ?_, (hh _).1 ?_⟩ <;> nlinarith [hδ.1, hδ.2]
        · refine ⟨0, 1, fun δ hδ => ?_⟩
          obtain ⟨k1, k2⟩ := key 0 1 δ
          simp only [show (2 : ZMod 4).val = 2 from rfl, Nat.reduceAdd, Nat.reduceDiv, pow_one]
          refine ⟨(hh _).2 ?_, (hh _).2 ?_⟩ <;> nlinarith [hδ.1, hδ.2]
        · refine ⟨1, 0, fun δ hδ => ?_⟩
          obtain ⟨k1, k2⟩ := key 1 0 δ
          simp only [show (3 : ZMod 4).val = 3 from rfl, Nat.reduceAdd, Nat.reduceDiv, pow_one]
          have e2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
          rw [e2, one_mul]
          refine ⟨(hh _).1 ?_, (hh _).2 ?_⟩ <;> nlinarith [hδ.1, hδ.2]
      set W : ℝ → ℂ := fun δ => ⟨α * δ, z.im * (1 + β * δ)⟩ with hW
      have hWc : Continuous W := Complex.equivRealProdCLM.symm.continuous.comp
        (by fun_prop : Continuous fun δ : ℝ => (α * δ, z.im * (1 + β * δ)))
      have hW0 : Tendsto W (𝓝[>] 0) (𝓝 z) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds (hWc.tendsto' 0 z ?_)
        simp only [hW, mul_zero, add_zero, mul_one]
        exact Complex.ext hzre.symm rfl
      refine ((h.isDisc.contMDiffOn.continuousOn.continuousAt (h.isDisc.isOpen.mem_nhds
        (h.subset (hb2 (mem_ball_self (by norm_num)))))).tendsto.comp hW0).frequently
        (Eventually.frequently ?_)
      filter_upwards [hW0.eventually (isOpen_ball.mem_nhds (mem_ball_self (by norm_num :
        (0 : ℝ) < 1 / 5))), Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ hδ'
      simp only [Function.comp_apply, hgl _ (hb2 hδ)]
      exact hsign δ hδ'
    obtain ⟨c, hc, hsub⟩ := exists_chart_of_signs h.pairData.addPair (p := φ z) (U := U)
      (sa := fun x => 1 - ‖g x + 1 / 2‖) (sb := fun x => 1 - ‖g x - 1 / 2‖)
      ⟨(h.mem_lower_iff (hb2 (mem_ball_self (by norm_num)))).2
          (Or.inl (by rw [mem_sphere_iff_norm, sub_neg_eq_add]; exact hza.1)),
        (h.mem_upper_iff (hb2 (mem_ball_self (by norm_num)))).2
          (by rw [mem_sphere_iff_norm]; exact hza.2)⟩
      hU (by fun_prop) (by fun_prop) hza' hzb' hnear
    refine ⟨c, hc, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨w, hw, rfl⟩, hb, ha⟩ := hsub 0 hx
      simp [hgl w (hb2 hw)] at ha hb
      refine ((pieces_open.2.2.2.2.2).image φ
        (h.isDisc.contMDiffOn.continuousOn.mono (s3.trans h.subset))).subset_connectedComponentIn
        ⟨0, ?_, rfl⟩ ?_ ⟨w, ?_, rfl⟩
      · refine ⟨?_, ?_⟩ <;> rw [mem_ball_iff_norm, zero_sub, norm_neg] <;> norm_num
      · rintro _ ⟨v, hv, rfl⟩
        exact h.notMem_circles (Or.inr (Or.inl hv))
      · exact ⟨by rw [mem_ball_iff_norm, sub_neg_eq_add]; simpa using ha,
          by rw [mem_ball_iff_norm]; simpa using hb⟩
    · intro x hx
      obtain ⟨⟨w, hw, rfl⟩, hb, ha⟩ := hsub 1 hx
      simp [hgl w (hb2 hw), show (1 : ZMod 4).val = 1 from rfl] at ha hb
      exact ⟨w, ⟨by rw [mem_ball_iff_norm, sub_neg_eq_add]; simpa using ha,
        by rw [mem_closedBall_iff_norm, not_le]; simpa using hb⟩, rfl⟩
    · intro x hx
      obtain ⟨⟨w, hw, rfl⟩, hb, ha⟩ := hsub 2 hx
      simp [hgl w (hb2 hw), show (2 : ZMod 4).val = 2 from rfl] at ha hb
      rw [connectedComponentIn_eq hj]
      refine (isPreconnected_outerSet.image φ (h.isDisc.contMDiffOn.continuousOn.mono
        (s4.trans h.subset))).subset_connectedComponentIn
        ⟨_, neg_nine_fifths_mem_outerSet, rfl⟩ ?_ ⟨w, ?_, rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact h.notMem_circles (Or.inr (Or.inr hv))
      · exact ⟨⟨hball hw,
          by rw [mem_closedBall_iff_norm, sub_neg_eq_add, not_le]; simpa using ha⟩,
          by rw [mem_closedBall_iff_norm, not_le]; simpa using hb⟩
    · intro x hx
      obtain ⟨⟨w, hw, rfl⟩, hb, ha⟩ := hsub 3 hx
      simp [hgl w (hb2 hw), show (3 : ZMod 4).val = 3 from rfl] at ha hb
      exact ⟨w, ⟨by rw [mem_ball_iff_norm]; simpa using hb,
        by rw [mem_closedBall_iff_norm, sub_neg_eq_add, not_le]; simpa using ha⟩, rfl⟩

end IsFingerDisc

end FloerAnalysis.BP
