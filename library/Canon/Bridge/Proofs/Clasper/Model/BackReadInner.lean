/-
The inner part of a hairpin is covered by the reading of its image.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackReadNear

/-!
# The inner part of a hairpin is read from the constituent

Up to `4` the hairpin at an end is covered by the readings of the points of its image in the body
of the star chart.

## Main results

* `Clasper.ModelBridge.kindBack_endMap_plane`: the reading at a leaf or disk-leaf.
* `Clasper.ModelBridge.inner_onto_of_ne_node`: the inner part there is covered.
* `Clasper.ModelBridge.inner_onto_node`: at a node, given the reading across and off the arm.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent hairpin hairpinProfile profile_eq_one profile_eq_of_le
  half_le_profile profile_le_one neg_three_half_le_of_mem)

/-- At a leaf or disk-leaf the image of the plane of a hairpin is read along the axis. -/
theorem kindBack_endMap_plane {k : Constituent} (hk : k ≠ .node) {r : V} (hr : r ∈ hairpin) :
    kindBack k (kindMap k r) = planePoint (axisRun (endU (r 0)) (endU (r 0))) (r 1) := by
  conv_lhs => rw [← planePoint_eq_of_mem hr]
  exact kindBack_endMap_planePoint hk (by linarith [neg_three_half_le_of_mem hr])
    (by linarith [abs_le_one_of_mem hr]) (hole_lt_of_mem hr).le

/-- Up to `4` a hairpin at a leaf or disk-leaf is covered by readings in the body. -/
theorem inner_onto_of_ne_node {k : Constituent} (hk : k ≠ .node) (j : Fin k.numEnds) {r : V}
    (hr : r ∈ hairpin) (h : r 0 ≤ 4) :
    ∃ p ∈ kindMap k '' (k.turn j '' hairpin), p ∈ backBody k ∧ kindBack k p = k.turn j r := by
  set g : ℝ → ℝ := fun a => axisRun (endU a) (endU a)
  have hg : StrictMono g :=
    (strictMono_of_exists_hasDerivAt exists_hasDerivAt_endRun).comp strictMono_endU
  have hgc : Continuous g := (continuous_iff_continuousAt.2 fun u =>
    let ⟨_, _, h⟩ := exists_hasDerivAt_endRun u; h.continuousAt).comp contDiff_endU.continuous
  have hid : ∀ a, -3 / 2 ≤ a → a ≤ 1 → g a = a := fun a ha ha' => by
    show axisRun _ _ = a
    rw [endU_eq_squeeze ha', axisRun_bounds.1 (by linarith [(abs_lt.1 (abs_squeeze_lt a)).2]),
      settle_squeeze (abs_le.2 ⟨by linarith, by linarith⟩)]
  obtain ⟨a₁, ⟨h1, -⟩, hU⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 8 / 5)
    contDiff_endU.continuous.continuousOn
    (show (17 : ℝ) / 10 ∈ Icc (endU 1) (endU (8 / 5)) from by
      rw [endU_eq_squeeze le_rfl, squeeze_eq_self (by norm_num), endU_eq_line le_rfl]
      norm_num)
  have h4 : g a₁ = 4 := by
    simp only [g, hU, axisRun, slotStep_eq_one le_rfl,
      armRun_eq_line (by norm_num : (17 : ℝ) / 10 ≤ 213 / 100)]
    norm_num
  have h32 := neg_three_half_le_of_mem hr
  obtain ⟨a, ⟨ha, ha'⟩, he⟩ := intermediate_value_Icc (by linarith : (-3 : ℝ) / 2 ≤ a₁)
    hgc.continuousOn (show r 0 ∈ Icc (g (-3 / 2)) (g a₁) from
      ⟨by rw [hid _ le_rfl (by norm_num)]; exact h32, h.trans h4.ge⟩)
  have hp : planePoint a (r 1) ∈ hairpin := by
    rcases le_or_gt a 1 with h' | h'
    · rw [hid a ha h'] at he
      rw [he, planePoint_eq_of_mem hr]
      exact hr
    · have : (1 : ℝ) < r 0 := by
        rw [← he, ← hid 1 (by norm_num) le_rfl]
        exact hg h'
      exact planePoint_mem_hairpin (by linarith) (by
        by_contra h6
        have := strictMono_endU.monotone (show (8 : ℝ) / 5 ≤ a by linarith)
        have := strictMono_endU.monotone ha'
        rw [hU] at this
        rw [endU_eq_line le_rfl] at *
        linarith) (abs_eq_one_of_mem hr (by linarith))
  have hback := kindBack_endMap_plane hk hp
  simp only [show planePoint a (r 1) 0 = a by simp [planePoint],
    show planePoint a (r 1) 1 = r 1 by simp [planePoint]] at hback
  rw [show axisRun (endU a) (endU a) = r 0 from he, planePoint_eq_of_mem hr] at hback
  have ej := endSlotOf_eq_zero hk j
  refine ⟨kindMap k (planePoint a (r 1)),
    ⟨_, mem_image_of_mem _ hp, by rw [Canon.ClasperModels.turn_eq_self hk]⟩, ⟨?_, fun i hi => ?_⟩,
    by rw [hback, Canon.ClasperModels.turn_eq_self hk]⟩
  · refine mapsTo_kindMap k (region_subset_kindNhd k ?_)
    have := turn_image_subset_region j Canon.Clasper.hairpin_subset_leafRegion
      (mem_image_of_mem _ hp)
    rwa [Canon.ClasperModels.turn_eq_self hk] at this
  · rw [hi.resolve_left hk, slotRotInv_zero']
    have e : (kindMap k (planePoint a (r 1))).2 = (endMap (planePoint a (r 1))).2 := by
      cases k <;> first | exact absurd rfl hk | rfl
    rw [e, endMap_plane]
    show endU a < 103 / 50
    linarith [strictMono_endU.monotone ha']

/-! ### A node -/

/-- Beside a node the position in the slot increases along the hairpin. -/
theorem monotoneOn_sideAlong (b : ℝ) : MonotoneOn (fun a => sideAlong a b) (Ici 0) := by
  intro x _ y _ hxy
  have hc : 0 ≤ squeeze b / 2 + 2 := by linarith [(abs_lt.1 (abs_squeeze_lt b)).1]
  have h1 := strictMono_stretch.monotone hxy
  have h2 : ramp (stretch x) ≤ ramp (stretch y) := monotone_step (by norm_num) h1
  show sideAlong x b ≤ sideAlong y b
  simp only [sideAlong]
  linarith [mul_le_mul_of_nonneg_right h2 hc]

/-- A point of a hairpin at a node up to `4` is the reading of a point of the body. -/
theorem exists_nodeReading
    (h : ∀ r ∈ hairpin, r 0 ≤ 0 ∨ (nodeMap r).2.re ≤ 43 / 25 →
      nodeMap r ∈ backBody .node ∧ nodeBack (nodeMap r) 1 = r 1 ∧ nodeBack (nodeMap r) 2 = 0 ∧
        (r 0 ≤ 0 → nodeBack (nodeMap r) 0 = r 0))
    {r : V} (hr : r ∈ hairpin) (h4 : r 0 ≤ 4) :
    ∃ s ∈ hairpin, nodeMap s ∈ backBody .node ∧ nodeBack (nodeMap s) = r := by
  have fin : ∀ s ∈ hairpin, s 1 = r 1 → s 0 ≤ 0 ∨ (nodeMap s).2.re ≤ 43 / 25 →
      nodeBack (nodeMap s) 0 = r 0 → ∃ s ∈ hairpin, nodeMap s ∈ backBody .node ∧
        nodeBack (nodeMap s) = r := fun s hs h1 hc h0 => by
    obtain ⟨hb, e1, e2, -⟩ := h s hs hc
    refine ⟨s, hs, hb, ?_⟩
    ext i
    fin_cases i
    · exact h0
    · exact e1.trans h1
    · exact e2.trans hr.2.2.symm
  rcases le_or_gt (r 0) 0 with h0 | h0
  · exact fin r hr rfl (Or.inl h0) ((h r hr (Or.inl h0)).2.2.2 h0)
  have hy := abs_eq_one_of_mem hr (by linarith)
  have hc : Continuous fun a => planePoint a (r 1) :=
    contDiff_planePoint.continuous.comp (continuous_id.prodMk continuous_const)
  have hu : Continuous fun a => (nodeMap (planePoint a (r 1))).2.re :=
    Complex.continuous_re.comp (continuous_snd.comp (contDiff_nodeMap.continuous.comp hc))
  have hU : ∀ a, 0 ≤ a → (nodeMap (planePoint a (r 1))).2.re = reach * nodeU (sideAlong a (r 1)) :=
    fun a ha => by rw [nodeMap_plane_side ha (by linarith [(abs_le.1 hy.le).2])]
  obtain ⟨a₁, ⟨h1, h1'⟩, (he₁ : (nodeMap (planePoint a₁ (r 1))).2.re = 43 / 25)⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4)
    hu.continuousOn (show (43 : ℝ) / 25 ∈ Icc _ _ from
      ⟨le_of_lt ((kindMap_plane_re_zero .node hy.le).trans (by norm_num)),
        le_of_lt ((show (43 : ℝ) / 25 < 423 / 200 by norm_num).trans_eq
          (kindMap_plane_re_four .node hy.le).symm)⟩)
  have hle : ∀ a ∈ Icc 0 a₁, (nodeMap (planePoint a (r 1))).2.re ≤ 43 / 25 := fun a ha => by
    rw [← he₁, hU a ha.1]
    show _ ≤ (nodeMap (planePoint a₁ (r 1))).2.re
    rw [hU a₁ h1]
    exact mul_le_mul_of_nonneg_left (strictMono_nodeU.monotone
      (monotoneOn_sideAlong _ ha.1 h1 ha.2)) reach_pos.le
  have hmem : ∀ a ∈ Icc 0 a₁, planePoint a (r 1) ∈ hairpin := fun a ha =>
    planePoint_mem_hairpin (by linarith [ha.1]) (by linarith [ha.2]) hy
  have hf0 : nodeBack (nodeMap (planePoint 0 (r 1))) 0 = 0 := by
    have h' := (h _ (hmem 0 ⟨le_rfl, h1⟩) (Or.inl (by simp [planePoint]))).2.2.2
      (by simp [planePoint])
    rw [h']
    simp [planePoint]
  have hf1 : nodeBack (nodeMap (planePoint a₁ (r 1))) 0 = armRun (43 / 25) := by
    have hdom : slotRot (endSlotOf .node ⟨0, by decide⟩) (nodeMap (planePoint a₁ (r 1))) ∈
        starDomain .node := by
      rw [show endSlotOf .node ⟨0, by decide⟩ = 0 from rfl, slotRot_zero]
      exact (h _ (hmem a₁ ⟨h1, le_rfl⟩) (Or.inr (hle _ ⟨h1, le_rfl⟩))).1.1
    have := kindBack_arm .node ⟨0, by decide⟩ hdom (by rw [he₁]; norm_num)
    rw [show endSlotOf .node ⟨0, by decide⟩ = 0 from rfl, slotRot_zero] at this
    show kindBack .node _ 0 = _
    rw [this]
    simp [Constituent.turn, Canon.Clasper.nodeTurn, armCoords, planeChart, he₁]
  have hg : Continuous fun a => nodeBack (nodeMap (planePoint a (r 1))) 0 :=
    (contDiff_coord 0).continuous.comp (contDiff_nodeBack.continuous.comp
      (contDiff_nodeMap.continuous.comp hc))
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc h1 hg.continuousOn
    (show r 0 ∈ Icc (nodeBack (nodeMap (planePoint 0 (r 1))) 0)
      (nodeBack (nodeMap (planePoint a₁ (r 1))) 0) from
      ⟨hf0.trans_le h0.le, by
        rw [hf1, armRun_eq_line (by norm_num)]
        linarith⟩)
  exact fin _ (hmem a ha) (by simp [planePoint]) (Or.inr (hle a ha)) he

/-- Up to `4` a hairpin at a node is covered by readings in the body, if there the points of the
hairpin before the arm are read with the same coordinates across it. -/
theorem inner_onto_node
    (h : ∀ r ∈ hairpin, r 0 ≤ 0 ∨ (nodeMap r).2.re ≤ 43 / 25 →
      nodeMap r ∈ backBody .node ∧ nodeBack (nodeMap r) 1 = r 1 ∧ nodeBack (nodeMap r) 2 = 0 ∧
        (r 0 ≤ 0 → nodeBack (nodeMap r) 0 = r 0))
    (j : Fin Constituent.node.numEnds) {r : V} (hr : r ∈ hairpin) (h4 : r 0 ≤ 4) :
    ∃ p ∈ kindMap .node '' (Constituent.node.turn j '' hairpin),
      p ∈ backBody .node ∧ kindBack .node p = Constituent.node.turn j r := by
  obtain ⟨s, hs, hbody, he⟩ := exists_nodeReading h hr h4
  refine ⟨slotRot (endSlotOf .node j) (nodeMap s),
    ⟨_, mem_image_of_mem _ hs, kindMap_turn .node j s⟩, ⟨?_, fun i _ => ?_⟩, ?_⟩
  · rw [← nodeMap_nodeTurn]
    exact mapsTo_kindMap .node (nodeTurn_mem_nodeNhd (region_subset_nodeNhd (by
      have := turn_image_subset_region (k := .node) ⟨0, by decide⟩
        Canon.Clasper.hairpin_subset_leafRegion (mem_image_of_mem _ hs)
      simpa [Constituent.turn, Canon.Clasper.nodeTurn] using this)) _)
  · rw [← reach_axial_eq, starBack_slotRot, axial_nodeTurn, reach_axial_eq]
    exact hbody.2 _ (Or.inl rfl)
  · show nodeBack _ = Canon.Clasper.nodeTurn (endSlotOf .node j) r
    rw [nodeBack_slotRot, he]

end Clasper.ModelBridge
