/-
The maps back to the box models take the images of hairpins onto the hairpins.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackCarrying
import Canon.Bridge.Proofs.Clasper.Model.BackModel
import Canon.Bridge.Proofs.Clasper.Model.BackReadArm
import Canon.Bridge.Proofs.Clasper.Model.BackReadEdge
import Canon.Bridge.Proofs.Clasper.Model.HairpinTarget

/-!
# The images of hairpins are read as all of the hairpins

The hairpins of half an edge are read by the maps back in three pieces: the middle of the
constituent up to `4`, the arm up to `283 / 50`, and the edge.  Each point of a hairpin is in one
of them, possibly seen through the joint.

## Main results

* `Clasper.ModelBridge.body_onto`, `Clasper.ModelBridge.end_onto`: both hairpins are covered.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V)
open Canon.Clasper (Constituent hairpin hairpinProfile joint edgeTurn joinMap joinMap_joinMap
  profile_eq_one profile_le_one neg_three_half_le_of_mem)

/-- The point of the plane with the coordinates of a point of a hairpin. -/
theorem planePoint_eq_of_mem {r : V} (hr : r ∈ hairpin) : planePoint (r 0) (r 1) = r := by
  ext i; fin_cases i <;> simp [planePoint, hr.2.2]

theorem planePoint_mem_hairpin {a b : ℝ} (h : -1 / 2 ≤ a) (h' : a ≤ 6) (hb : |b| = 1) :
    planePoint a b ∈ hairpin :=
  ⟨h', by rw [show hairpinProfile (planePoint a b 0) = 1 from profile_eq_one (by simpa [planePoint]
    using h), ← sq_abs, show planePoint a b 1 = b by simp [planePoint], hb, one_pow],
    by simp [planePoint]⟩

theorem abs_eq_one_of_mem {r : V} (hr : r ∈ hairpin) (h : -1 / 2 ≤ r 0) : |r 1| = 1 := by
  rw [← Real.sqrt_sq_eq_abs, hr.2.1, profile_eq_one h, Real.sqrt_one]

theorem joinMap_mem_hairpin {r : V} (s : Bool) (hr : r ∈ hairpin) (h : 4 ≤ r 0) :
    joinMap s r ∈ hairpin ∧ joinMap s r 0 = 10 - r 0 := by
  have h1 := abs_eq_one_of_mem hr (by linarith)
  have h0 : joinMap s r 0 = 10 - r 0 := by simp [joinMap]
  refine ⟨?_, h0⟩
  rw [show joinMap s r = planePoint (10 - r 0) (cond s (r 1) (-r 1)) by
    ext i; fin_cases i <;> cases s <;> simp [joinMap, planePoint, hr.2.2]]
  exact planePoint_mem_hairpin (by linarith [hr.1]) (by linarith) (by cases s <;> simpa using h1)

theorem mem_joint_of_mem_hairpin {r : V} (hr : r ∈ hairpin) (h : 4 ≤ r 0) : r ∈ joint := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_eq_one_of_mem hr (by linarith)).le
  exact ⟨⟨h, hr.1⟩, ⟨by linarith, by linarith⟩, by rw [hr.2.2]; norm_num⟩

/-! ### The arm -/

theorem kindMap_plane_armForm (k : Constituent) {a b : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ 1) :
    kindMap k (planePoint a b) = armForm k (kindMap k (planePoint a b)).2.re b := by
  have e := squeeze_eq_self hb
  cases k
  · show nodeMap _ = _
    rw [kindMap, nodeMap_plane_armForm ha (by linarith [(abs_le.1 hb).2]), e]
    rfl
  · show endMap _ = _
    rw [kindMap, endMap_plane_armForm (k := .leaf) (by decide) (by linarith), e]
    · rfl
    · decide
  · show endMap _ = _
    rw [kindMap, endMap_plane_armForm (k := .diskLeaf) (by decide) (by linarith), e]
    · rfl
    · decide

theorem kindMap_plane_re_four (k : Constituent) {b : ℝ} (hb : |b| ≤ 1) :
    (kindMap k (planePoint 4 b)).2.re = 423 / 200 := by
  have harm : IsArmMap (kindMap k) := by
    cases k
    exacts [isArmMap_nodeMap, isArmMap_endMap, isArmMap_endMap]
  rw [harm.2 _ (by simp [planePoint]; norm_num) (by simp [planePoint]; linarith [(abs_le.1 hb).2])
    (by simp [planePoint])]
  norm_num [armPoint, planePoint]

theorem kindMap_plane_re_zero (k : Constituent) {b : ℝ} (hb : |b| ≤ 1) :
    (kindMap k (planePoint 0 b)).2.re < 17 / 10 := by
  have hz0 : squeeze 0 = 0 := squeeze_eq_self (by norm_num)
  cases k
  · show (nodeMap _).2.re < _
    rw [nodeMap_plane_side le_rfl (by linarith [(abs_le.1 hb).2])]
    have hs : stretch 0 = 0 := by rw [stretch_eq_squeeze (by norm_num), hz0]
    simp only [sideAlong, hs, ramp_eq_zero (by norm_num : (0 : ℝ) ≤ 21 / 10), squeeze_eq_self hb]
    rw [nodeU_eq_self (by linarith [(abs_le.1 hb).1])]
    nlinarith [reach_bounds.1, reach_bounds.2, (abs_le.1 hb).1]
  all_goals
    show (endMap _).2.re < _
    rw [endMap_plane]
    simp [endU_eq_squeeze, hz0]

/-- In the box around the band at one slot of a body the points are in the body. -/
theorem mem_backBody_of_re_lt (k : Constituent) (j : Fin k.numEnds) {q : ℝ × ℂ}
    (hq : slotRot (endSlotOf k j) q ∈ starDomain k) (h : 79 / 50 ≤ q.2.re)
    (h' : q.2.re < 103 / 50) : slotRot (endSlotOf k j) q ∈ backBody k := by
  refine ⟨hq, fun i hi => ?_⟩
  by_cases hij : i = endSlotOf k j
  · rwa [hij, slotRotInv_slotRot]
  rcases hi with rfl | rfl
  · have hs := isSlender_of_mem (show slotRot (endSlotOf .node j) q ∈ nodeDomain from hq) i
      (endSlotOf .node j) hij
    simp only [axial_starBack_armLower, reach_axial_eq, slotRotInv_slotRot] at hs
    linarith [hs.resolve_right (not_lt.2 (show 153 / 100 ≤ q.2.re by linarith))]
  · by_cases hk : k = .node
    · subst hk
      have hs := isSlender_of_mem (show slotRot (endSlotOf .node j) q ∈ nodeDomain from hq) 0
        (endSlotOf .node j) hij
      simp only [axial_starBack_armLower, reach_axial_eq, slotRotInv_slotRot] at hs
      linarith [hs.resolve_right (not_lt.2 (show 153 / 100 ≤ q.2.re by linarith))]
    · exact absurd (endSlotOf_eq_zero hk j).symm hij

theorem abs_fst_lt_of_mem_starDomain {k : Constituent} {z : ℝ × ℂ} (h : z ∈ starDomain k) :
    |z.1| < 1 := by
  cases k
  · rcases h with h | h
    · exact h.1
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h
      exact hw.1
  · exact h.1.elim (fun h => h.1) fun h => h.1
  · exact h.elim (fun h => h.1) fun h => h.1

/-- Over the arm up to `283 / 50` each point of a hairpin is read in the body or in the box. -/
theorem arm_onto (k : Constituent) (j : Fin k.numEnds) {r : V} (hr : r ∈ hairpin) (h : 4 < r 0)
    (h' : r 0 ≤ 283 / 50) :
    (∃ p ∈ kindMap k '' (k.turn j '' hairpin), p ∈ backBody k ∧ kindBack k p = k.turn j r) ∨
      ∀ (d : Bool → Constituent × Bool) (β : Bool), (d β).1 = k → ∃ q ∈ stdOverlap,
        slotRot (endSlotOf k j) q ∈ kindMap k '' (k.turn j '' hairpin) ∧
          dataBack d β q = edgeTurn β (joinMap (d β).2 r) := by
  have hy := abs_eq_one_of_mem hr (by linarith)
  set f : ℝ → ℝ := fun a => armRun (kindMap k (planePoint a (r 1))).2.re
  have hf : Continuous f := contDiff_armRun.continuous.comp (Complex.continuous_re.comp
    (continuous_snd.comp ((contDiff_kindMap k).continuous.comp
      (contDiff_planePoint.continuous.comp (continuous_id.prodMk continuous_const)))))
  have e : armRun (17 / 10) = 4 := by rw [armRun_eq_line (by norm_num)]; norm_num
  have hlo : f 0 < 4 := e ▸ strictMono_armRun (kindMap_plane_re_zero k hy.le)
  have hhi : f 4 = 283 / 50 := by
    show armRun _ = _
    rw [kindMap_plane_re_four k hy.le, armRun_eq_line (by norm_num)]
    norm_num
  obtain ⟨a, ⟨ha, ha'⟩, hfa⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4) hf.continuousOn
    (show r 0 ∈ Icc (f 0) (f 4) from ⟨by linarith, h'.trans hhi.ge⟩)
  set u := (kindMap k (planePoint a (r 1))).2.re
  have hu : 17 / 10 < u := strictMono_armRun.lt_iff_lt.1 (by
    rw [e, show armRun u = r 0 from hfa]; exact h)
  have hu' : u ≤ 423 / 200 := strictMono_armRun.le_iff_le.1 (by
    rw [show armRun u = r 0 from hfa, armRun_eq_line (x := 423 / 200) (by norm_num)]
    linarith)
  have hform := kindMap_plane_armForm k ha hy.le
  have hp : planePoint a (r 1) ∈ hairpin := planePoint_mem_hairpin (by linarith) (by linarith) hy
  have him : slotRot (endSlotOf k j) (kindMap k (planePoint a (r 1))) ∈
      kindMap k '' (k.turn j '' hairpin) :=
    ⟨_, mem_image_of_mem _ hp, kindMap_turn k j _⟩
  have hdom : slotRot (endSlotOf k j) (kindMap k (planePoint a (r 1))) ∈ starDomain k := by
    rw [← kindMap_turn]
    exact mapsTo_kindMap k (region_subset_kindNhd k
      (turn_image_subset_region j Canon.Clasper.hairpin_subset_leafRegion (mem_image_of_mem _ hp)))
  have hset : settle 0 = 0 := settle_eq_self (by norm_num)
  have hco : armCoords k (planeChart.symm (kindMap k (planePoint a (r 1)))) = r := by
    rw [hform]
    ext i
    fin_cases i
    · simpa [armCoords, planeChart, armForm] using hfa
    · simp [armCoords, planeChart, armForm, breadth, mul_div_cancel₀, settle_eq_self hy.le]
    · simp [armCoords, planeChart, armForm, breadth, mul_div_cancel₀, hset, hr.2.2]
  rcases lt_or_ge u (103 / 50) with hb | hb
  · refine Or.inl ⟨_, him, mem_backBody_of_re_lt k j hdom (by linarith) hb, ?_⟩
    rw [kindBack_arm k j hdom hu, hco]
  · refine Or.inr fun d β hd => ⟨_, ⟨?_, hu, by linarith, ?_⟩, him, ?_⟩
    · have := abs_fst_lt_of_mem_starDomain hdom
      simpa [slotRot] using this
    · rw [hform]
      simp [armForm, abs_mul, hy, breadth]
      norm_num
    · have hk : k = if β then (d true).1 else (d false).1 := by cases β <;> simp [hd]
      rw [hform]
      show endRead β _ _ _ _ (armForm k u (r 1)) = _
      rw [hk, endRead_armForm β _ _ _ _ (by linarith), show armRun u = r 0 from hfa,
        settle_eq_self hy.le]
      cases β <;> cases (d false).2 <;> cases (d true).2 <;> ext i <;> fin_cases i <;>
        simp [edgeTurn, joinMap, twistSign, hr.2.2]

/-! ### The edge -/

/-- Up to `217 / 50` each point of a hairpin is read from the edge. -/
theorem edge_onto (k : Constituent) (j : Fin k.numEnds) (d : Bool → Constituent × Bool) (β : Bool)
    {r : V} (hr : r ∈ hairpin) (h : r 0 ≤ 217 / 50) :
    ∃ q ∈ stdOverlap, slotRot (endSlotOf k j) q ∈ slotRot (endSlotOf k j) ''
        (endFlip β ((d false).2 == (d true).2) ''
          (edgeMap ((d false).2 == (d true).2) '' (edgeTurn β '' hairpin))) ∧
      dataBack d β q = edgeTurn β r := by
  set tw := (d false).2 == (d true).2
  have h32 := neg_three_half_le_of_mem hr
  have hb : |twistSign (d false).2 * r 1| = |r 1| := by
    cases (d false).2 <;> simp [twistSign]
  have hy : |r 1| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs, hr.2.1, Real.sqrt_le_one]
    exact profile_le_one _
  obtain ⟨a, ha, ha', hrun, hpr⟩ : ∃ a, -2 ≤ a ∧ a ≤ 6 ∧ edgeRun a = r 0 ∧
      planePoint a (twistSign (d false).2 * r 1) ∈ hairpin := by
    rcases le_or_gt (r 0) 2 with h2 | h2
    · refine ⟨r 0, by linarith, by linarith, edgeRun_eq_self h2, show r 0 ≤ 6 by linarith, ?_,
        by simp [planePoint]⟩
      show (twistSign (d false).2 * r 1) ^ 2 = hairpinProfile (r 0)
      rw [← sq_abs, hb, sq_abs]
      exact hr.2.1
    · have hc : Continuous edgeRun := continuous_const.sub (contDiff_armRun.continuous.comp
        (contDiff_edgeU.continuous.comp continuous_neg))
      have h6 : edgeRun 6 = 217 / 50 := by
        rw [edgeRun, edgeU_eq_outer (by norm_num), armRun_eq_line (by norm_num)]
        norm_num
      obtain ⟨a, ⟨ha, ha'⟩, he⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 6)
        hc.continuousOn (show r 0 ∈ Icc (edgeRun 2) (edgeRun 6) from
          ⟨by rw [edgeRun_eq_self le_rfl]; linarith, h.trans h6.ge⟩)
      exact ⟨a, by linarith, ha', he, planePoint_mem_hairpin (by linarith) ha'
        (hb.trans (abs_eq_one_of_mem hr (by linarith)))⟩
  set p := planePoint a (twistSign (d false).2 * r 1) with hp
  have h0 : p 0 = a := by simp [p, planePoint]
  have h1 : p 1 = twistSign (d false).2 * r 1 := by simp [p, planePoint]
  refine ⟨endFlip β tw (edgeMap tw (edgeTurn β p)), endFlip_mem_stdOverlap _ _ (edgeMap_mem _ ?_),
    mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hpr))), ?_⟩
  · show |edgeTurn β p 0| < 61 / 10
    cases β <;> simp [edgeTurn, h0, abs_lt] <;> constructor <;> linarith
  · show endRead β _ _ _ _ _ = _
    rw [endRead_edgeMap β _ _ _ _ (by rw [h0]; linarith) (by rw [h0]; linarith)
      (by rw [h1, hb]; linarith) (by simp [p, planePoint]), h0, h1, hrun, ← mul_assoc,
      twistSign_mul, one_mul]
    refine congrArg _ ?_
    ext i; fin_cases i <;> simp [hr.2.2]

/-! ### Both hairpins -/

variable {S : ForthModel} (hS : S.chart = kindMap) (hE : S.edge = edgeMap)
  (hK : ∀ (k : Constituent) (j : Fin k.numEnds), ∀ r ∈ hairpin, r 0 ≤ 4 →
    ∃ p ∈ kindMap k '' (k.turn j '' hairpin), p ∈ backBody k ∧ kindBack k p = k.turn j r)

include hS hE hK in
/-- The hairpin at a constituent is covered, given its part up to `4`. -/
theorem body_onto (k : Constituent) (j : Fin k.numEnds) (d : Bool → Constituent × Bool) (β : Bool)
    (hd : (d β).1 = k) {r : V} (hr : r ∈ hairpin) :
    (∃ p ∈ S.endImage k j β (backModel.twist d) hairpin,
        p ∈ backModel.body k ∧ backModel.bodyMap k p = k.turn j r) ∨
      (r ∈ joint ∧ ∃ q ∈ stdOverlap,
        slotRot (endSlotOf k j) q ∈ S.endImage k j β (backModel.twist d) hairpin ∧
          backModel.endMap d β q = edgeTurn β (joinMap (d β).2 r)) := by
  simp only [ForthModel.endImage, hS, hE]
  rcases le_or_gt (r 0) 4 with h | h
  · obtain ⟨p, hp, hb⟩ := hK k j r hr h
    exact Or.inl ⟨p, Or.inl hp, hb⟩
  rcases le_or_gt (r 0) (283 / 50) with h' | h'
  · rcases arm_onto k j hr h h' with ⟨p, hp, hb⟩ | hq
    · exact Or.inl ⟨p, Or.inl hp, hb⟩
    · obtain ⟨q, hq, hi, he⟩ := hq d β hd
      exact Or.inr ⟨mem_joint_of_mem_hairpin hr h.le, q, hq, Or.inl hi, he⟩
  · obtain ⟨hm, h0⟩ := joinMap_mem_hairpin (d β).2 hr h.le
    obtain ⟨q, hq, hi, he⟩ := edge_onto k j d β hm (by linarith)
    exact Or.inr ⟨mem_joint_of_mem_hairpin hr h.le, q, hq, Or.inr hi, he⟩

include hS hE hK in
/-- The hairpin at an edge is covered, given the part up to `4` of that at the constituent. -/
theorem end_onto (k : Constituent) (j : Fin k.numEnds) (d : Bool → Constituent × Bool) (β : Bool)
    (hd : (d β).1 = k) {r : V} (hr : r ∈ hairpin) :
    (∃ q ∈ stdOverlap, slotRot (endSlotOf k j) q ∈ S.endImage k j β (backModel.twist d) hairpin ∧
        backModel.endMap d β q = edgeTurn β r) ∨
      (r ∈ joint ∧ ∃ p ∈ S.endImage k j β (backModel.twist d) hairpin,
        p ∈ backModel.body k ∧ backModel.bodyMap k p = k.turn j (joinMap (d β).2 r)) := by
  simp only [ForthModel.endImage, hS, hE]
  rcases le_or_gt (r 0) (217 / 50) with h | h
  · obtain ⟨q, hq, hi, he⟩ := edge_onto k j d β hr h
    exact Or.inl ⟨q, hq, Or.inr hi, he⟩
  have hj := mem_joint_of_mem_hairpin hr (by linarith)
  obtain ⟨hm, h0⟩ := joinMap_mem_hairpin (d β).2 hr (by linarith)
  rcases le_or_gt (joinMap (d β).2 r 0) 4 with h4 | h4
  · obtain ⟨p, hp, hb⟩ := hK k j _ hm h4
    exact Or.inr ⟨hj, p, Or.inl hp, hb⟩
  rcases arm_onto k j hm h4 (by linarith) with ⟨p, hp, hb⟩ | hq
  · exact Or.inr ⟨hj, p, Or.inl hp, hb⟩
  · obtain ⟨q, hq, hi, he⟩ := hq d β hd
    refine Or.inl ⟨q, hq, Or.inl hi, he.trans ?_⟩
    rw [joinMap_joinMap]

end Clasper.ModelBridge
