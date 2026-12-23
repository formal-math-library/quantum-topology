/-
The plane of a hairpin at a node, read back into the boxes.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackReadInner
import Canon.Bridge.Proofs.Clasper.Model.HairpinLoop

/-!
# The plane of a hairpin read at a node

Over an arm of a node the map back keeps the coordinates across the arm.  Near the middle it
undoes the pull along the next arm and keeps all coordinates.

## Main results

* `Clasper.ModelBridge.nodeBack_armForm`: the reading over an arm.
* `Clasper.ModelBridge.armForm_mem_backBody`: such points before the edge are in the body.
* `Clasper.ModelBridge.isReadPlane_node_side`: the plane beside a node is read in the plane.
* `Clasper.ModelBridge.nodeBack_centre`: the plane near the middle is read as it is.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V)
open Canon.Clasper (Constituent framingPlane hairpin hairpinProfile profile_eq_one
  neg_three_half_le_of_mem)

/-- The positions in the slots of a point of the plane of a hairpin over an arm of a node. -/
theorem axial_starBack_armForm (u y : ℝ) :
    let q := planeChart.symm (armForm .node u y)
    axial 0 (starBack q) = u / reach ∧ axial 1 (starBack q) = 3 / 4 * y - u / reach / 2 ∧
      axial 2 (starBack q) = -(3 / 4 * y) - u / reach / 2 := by
  have hb : breadth ≠ 0 := by norm_num [breadth]
  refine ⟨?_, ?_, ?_⟩ <;> simp [axial, starBack, armForm, planeChart] <;> field_simp <;> ring

/-- Over an arm the other positions in the slots stay small. -/
theorem axial_armForm_le {u y : ℝ} (hu : -101 / 200 ≤ u / reach) (hy : |y| ≤ 101 / 100) (i : Fin 3)
    (hi : i ≠ 0) : axial i (starBack (planeChart.symm (armForm .node u y))) ≤ 101 / 100 := by
  obtain ⟨-, e1, e2⟩ := axial_starBack_armForm u y
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
  · rw [e1]; linarith
  · rw [e2]; linarith

/-- Over an arm of a node the map back keeps the plane of a hairpin and the coordinate across. -/
theorem nodeBack_armForm {u y : ℝ} (hu : -101 / 200 ≤ u / reach) (hy : |y| ≤ 101 / 100) :
    nodeBack (armForm .node u y) =
      planePoint (axisRun u (nodeX (u / reach) + y / 2)) (settle y) := by
  have hb : breadth ≠ 0 := by norm_num [breadth]
  obtain ⟨e0, -, -⟩ := axial_starBack_armForm u y
  set q := planeChart.symm (armForm .node u y) with hq
  have hsmall : ∀ i : Fin 3, i ≠ 0 → axial i (starBack q) ≤ 101 / 100 := axial_armForm_le hu hy
  have hr := reach_bounds
  have hrun : ∀ i : Fin 3, i ≠ 0 → reach * axial i (starBack q) ≤ 79 / 50 := fun i hi => by
    nlinarith [hsmall i hi]
  have ex : armExcess (starBack q) = nodeX (u / reach) - u / reach := by
    simp only [armExcess, e0, nodeX_eq_self ((hsmall 1 (by decide)).trans (by norm_num)),
      nodeX_eq_self ((hsmall 2 (by decide)).trans (by norm_num))]
    ring
  have el : starBack (armLower q) =
      starBack !₂[u, breadth * y, (nodeX (u / reach) + 3 / 2 * y) / 100 -
        (nodeX (u / reach) - u / reach) / 100] := by
    refine congrArg starBack ?_
    rw [armLower, ex]
    simp [hq, armForm, planeChart, armRise, armLift, armSlope]
  show nodeSettle (starBack (armLower q)) = _
  ext i
  rw [nodeSettle_apply, axial_starBack_armLower]
  fin_cases i
  · show axisRun (reach * axial 0 (starBack q)) _ = _
    simp only [Fin.zero_eta]
    rw [e0, mul_div_cancel₀ _ reach_pos.ne']
    refine congrArg _ ?_
    rw [el]
    simp [starBack]
    ring
  · show axisRun (reach * axial 1 (starBack q)) _ = _
    simp only [Fin.mk_one]
    rw [axisRun_bounds.1 (hrun 1 (by decide)),
      nodeX_eq_self ((hsmall 1 (by decide)).trans (by norm_num)), sub_self, add_zero]
    show settle _ = settle y
    refine congrArg settle ?_
    rw [el]
    simp [starBack]
    field_simp
    ring
  · show axisRun (reach * axial 2 (starBack q)) _ = _
    simp only [Fin.reduceFinMk]
    rw [axisRun_bounds.1 (hrun 2 (by decide)),
      nodeX_eq_self ((hsmall 2 (by decide)).trans (by norm_num)), sub_self, add_zero]
    show settle _ = 0
    rw [← settle_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)]
    refine congrArg settle ?_
    rw [el]
    simp [starBack]
    field_simp
    ring

/-- Over an arm of a node the points before the edge are in the body. -/
theorem armForm_mem_backBody {u y : ℝ} (hu : -101 / 200 ≤ u / reach) (hy : |y| ≤ 101 / 100)
    (hu' : u < 103 / 50) (hd : armForm .node u y ∈ starDomain .node) :
    armForm .node u y ∈ backBody .node := by
  refine ⟨hd, fun i _ => ?_⟩
  rw [← reach_axial_eq]
  rcases eq_or_ne i 0 with rfl | hi
  · rwa [(axial_starBack_armForm u y).1, mul_div_cancel₀ _ reach_pos.ne']
  · nlinarith [axial_armForm_le hu hy i hi, reach_bounds]

/-- Beside a node the position along the slot is at least that of the axis. -/
theorem sideAlong_add_nonneg {a b : ℝ} (ha : 0 ≤ a) : 0 ≤ sideAlong a b + squeeze b / 2 := by
  have hB := abs_lt.1 (abs_squeeze_lt b)
  have hA : 0 ≤ stretch a := by
    have := strictMono_stretch.monotone ha
    rwa [stretch_eq_squeeze (by norm_num : (0 : ℝ) ≤ 103 / 50),
      squeeze_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)] at this
  have := mul_nonneg (show 0 ≤ ramp (stretch a) from step_nonneg)
    (show 0 ≤ squeeze b / 2 + 2 by linarith)
  unfold sideAlong
  linarith

/-- Beside a node the position in the slot is bounded below. -/
theorem le_nodeU_sideAlong {a b : ℝ} (ha : 0 ≤ a) :
    -101 / 200 ≤ nodeU (sideAlong a b) := by
  have hB := abs_lt.1 (abs_squeeze_lt b)
  have h := strictMono_nodeU.monotone
    (show -squeeze b / 2 ≤ sideAlong a b by linarith [sideAlong_add_nonneg (b := b) ha])
  rw [nodeU_eq_self (by linarith)] at h
  linarith

/-- Beside a node a point of the plane at distance at least `1 / 2` from the axis of the slot is
read in the plane. -/
theorem isReadPlane_node_side {p : V} (hp : p ∈ framingPlane) (ha : 0 ≤ p 0)
    (hb : |p 1| ≤ 8 / 5) (hb' : 1 / 2 ≤ |p 1|) : IsReadPlane .node p := by
  refine ⟨fun _ => ha, fun hu => ?_⟩
  have hdom := mapsTo_kindMap .node (mem_kindNhd_of_mem_framingPlane .node hp)
  have he : kindMap .node p =
      armForm .node (reach * nodeU (sideAlong (p 0) (p 1))) (squeeze (p 1)) := by
    conv_lhs => rw [show p = planePoint (p 0) (p 1) by
      ext i; fin_cases i <;> simp [planePoint, hp.2.1]]
    exact nodeMap_plane_armForm ha (by linarith [(abs_le.1 hb).2])
  rw [he] at hdom hu ⊢
  set u := reach * nodeU (sideAlong (p 0) (p 1))
  have hx : u / reach = nodeU (sideAlong (p 0) (p 1)) :=
    mul_div_cancel_left₀ _ reach_pos.ne'
  have h1 := le_nodeU_sideAlong (b := p 1) ha
  rw [← hx] at h1
  have hy := (abs_squeeze_lt (p 1)).le
  have hu' : u < 103 / 50 := hu
  have hg : 0 ≤ axisRun u (nodeX (u / reach) + squeeze (p 1) / 2) := by
    have h3 : 0 ≤ nodeX (u / reach) + squeeze (p 1) / 2 := by
      rw [hx, nodeX_props.2.1]
      exact sideAlong_add_nonneg ha
    have h0 : 0 ≤ settle (nodeX (u / reach) + squeeze (p 1) / 2) := by
      have := strictMono_settle.monotone h3
      rwa [settle_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)] at this
    by_cases hs : slotStep u = 0
    · simpa [axisRun, hs] using h0
    · exact h0.trans (axisRun_bounds.2.1 hs).le
  refine ⟨armForm_mem_backBody h1 hy hu' hdom, _, ⟨?_, (axisRun_bounds.2.2.2 hu').le⟩,
    (nodeBack_armForm h1 hy).trans (by rw [settle_squeeze hb]), ?_, ?_⟩
  · linarith
  · rw [profile_eq_one (by linarith), profile_eq_one (by linarith)]
  · nlinarith [sq_abs (p 1)]

/-- Beside a node the hairpin before the edge is read with its coordinates across the arm. -/
theorem nodeBack_hairpin_side {r : V} (hr : r ∈ hairpin) (ha : 0 ≤ r 0)
    (hu : r 0 ≤ 0 ∨ (nodeMap r).2.re ≤ 43 / 25) :
    nodeMap r ∈ backBody .node ∧ nodeBack (nodeMap r) 1 = r 1 ∧ nodeBack (nodeMap r) 2 = 0 ∧
      (r 0 ≤ 0 → nodeBack (nodeMap r) 0 = r 0) := by
  have hy := abs_eq_one_of_mem hr (by linarith)
  have he : nodeMap r = armForm .node (reach * nodeU (sideAlong (r 0) (r 1))) (r 1) := by
    conv_lhs => rw [← planePoint_eq_of_mem hr]
    rw [nodeMap_plane_armForm ha (by linarith [(abs_le.1 hy.le).2]), squeeze_eq_self hy.le]
  set x := nodeU (sideAlong (r 0) (r 1)) with hxdef
  have h1 := le_nodeU_sideAlong (b := r 1) ha
  have hb : |r 1| ≤ 101 / 100 := by rw [hy]; norm_num
  have hback := nodeBack_armForm (u := reach * x)
    (by rwa [mul_div_cancel_left₀ _ reach_pos.ne']) hb
  rw [mul_div_cancel_left₀ _ reach_pos.ne', settle_eq_self hy.le] at hback
  have hzero : r 0 ≤ 0 → x = -r 1 / 2 := fun h => by
    have h0 : r 0 = 0 := le_antisymm h ha
    have hz : stretch 0 = 0 := by
      rw [stretch_eq_squeeze (by norm_num), squeeze_eq_self (by norm_num)]
    have hs : sideAlong (r 0) (r 1) = -r 1 / 2 := by
      simp [sideAlong, h0, hz, ramp_eq_zero (by norm_num : (0 : ℝ) ≤ 21 / 10),
        squeeze_eq_self hy.le]
      ring
    rw [hxdef, hs, nodeU_eq_self (by linarith [(abs_le.1 hy.le).1])]
  have hlt : reach * x < 103 / 50 := by
    rcases hu with h | h
    · rw [hzero h]; nlinarith [(abs_le.1 hy.le).1, reach_bounds]
    · rw [he] at h
      exact lt_of_le_of_lt h (by norm_num)
  have hdom : nodeMap r ∈ starDomain .node := mapsTo_kindMap .node
    (mem_kindNhd_of_mem_framingPlane .node (hairpin_subset_framingPlane hr))
  rw [he] at hdom ⊢
  refine ⟨armForm_mem_backBody (by rwa [mul_div_cancel_left₀ _ reach_pos.ne']) hb hlt hdom, ?_, ?_,
    fun h => ?_⟩
  · simp [hback, planePoint]
  · simp [hback, planePoint]
  · have h0 : r 0 = 0 := le_antisymm h ha
    simp only [hback, planePoint]
    show axisRun (reach * x) (nodeX x + r 1 / 2) = r 0
    rw [nodeX_eq_self (show x ≤ 213 / 200 by rw [hzero h]; linarith [(abs_le.1 hy.le).1])]
    rw [h0, axisRun_bounds.1 (by rw [hzero h]; nlinarith [(abs_le.1 hy.le).1, reach_bounds]),
      hzero h, show -r 1 / 2 + r 1 / 2 = (0 : ℝ) by ring, settle_eq_self (by norm_num)]

/-! ### The middle -/

/-- Where hairpins pass, the next arm is short of the box around its band. -/
theorem nodeU_lt {x : ℝ} (h : x ≤ 141 / 100) : nodeU x < 43 / 40 := by
  refine (strictMono_nodeU.monotone h).trans_lt ?_
  rw [nodeU, mix_eq_left (by norm_num) le_rfl, mix_eq_right (by norm_num) (by norm_num)]
  exact (abs_lt.1 (Canon.ClaspModel.clamp_props (b := (213 : ℝ) / 200) (B := 43 / 40)
    (by norm_num) (by norm_num) _).2).2

/-- **Near the middle of a node the plane of a hairpin is read as it is**, short of the steep part
of the next arm. -/
theorem nodeBack_centre {a b : ℝ} (ha : |a| ≤ 8 / 5) (ha' : a < 1 / 2) (hb : |b| ≤ 8 / 5)
    (h : squeeze b - squeeze a / 2 ≤ 141 / 100)
    (hd : nodeMap (planePoint a b) ∈ starDomain .node) :
    nodeMap (planePoint a b) ∈ backBody .node ∧
      nodeBack (nodeMap (planePoint a b)) = planePoint a b := by
  have hbr : breadth ≠ 0 := by norm_num [breadth]
  have hr0 := reach_pos.ne'
  have hA : squeeze a < 1 / 2 :=
    (strictMono_squeeze ha').trans_eq (squeeze_eq_self (by norm_num))
  have hA1 := abs_lt.1 (abs_squeeze_lt a)
  have hB1 := abs_lt.1 (abs_squeeze_lt b)
  set x := squeeze b - squeeze a / 2 with hxdef
  have hX := nodeU_lt h
  have hlow : -squeeze a / 2 + squeeze b ≤ nodeU x ∨ 1 ≤ nodeU x := by
    rcases le_or_gt x (213 / 200) with hx | hx
    · left; rw [nodeU_eq_self hx, hxdef]; linarith
    · right
      refine le_trans ?_ (strictMono_nodeU.monotone hx.le)
      rw [nodeU_eq_self le_rfl]; norm_num
  set q := planeChart.symm (nodeMap (planePoint a b)) with hq
  have hz := nodeMap_plane_centre ha' (by linarith [(abs_le.1 hb).2] : b < 103 / 50)
  obtain ⟨e0, e1, e2⟩ : axial 0 (starBack q) = 3 / 4 * squeeze a - nodeU x / 2 ∧
      axial 1 (starBack q) = nodeU x ∧
      axial 2 (starBack q) = -(3 / 4 * squeeze a) - nodeU x / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hq, hz, hxdef, axial, starBack, planeChart] <;>
      field_simp <;> ring
  have hsmall : ∀ i : Fin 3, i ≠ 1 → axial i (starBack q) ≤ 213 / 200 := fun i hi => by
    obtain rfl | rfl : i = 0 ∨ i = 2 := by omega
    · rw [e0]; rcases hlow with h' | h' <;> linarith
    · rw [e2]; rcases hlow with h' | h' <;> linarith
  have hle : ∀ i : Fin 3, axial i (starBack q) ≤ 43 / 40 := fun i => by
    rcases eq_or_ne i 1 with rfl | hi
    · rw [e1]; exact hX.le
    · exact (hsmall i hi).trans (by norm_num)
  have hrun : ∀ i : Fin 3, reach * axial i (starBack q) ≤ 79 / 50 := fun i => by
    nlinarith [hle i, reach_bounds]
  refine ⟨⟨hd, fun i _ => ?_⟩, ?_⟩
  · rw [← reach_axial_eq]
    exact (hrun i).trans_lt (by norm_num)
  have ex : armExcess (starBack q) = x - nodeU x := by
    simp only [armExcess, nodeX_eq_self (hsmall 0 (by decide)),
      nodeX_eq_self (hsmall 2 (by decide))]
    rw [e1, nodeX_props.2.1]
    ring
  have el : starBack (armLower q) = !₂[squeeze a, squeeze a / 2 + nodeU x, 0] := by
    have hl : armLower q = !₂[q 0, q 1, q 2 - (x - nodeU x) / 100] := by rw [armLower, ex]
    rw [hl]
    ext i
    fin_cases i <;> simp [starBack, hq, hz, hxdef, planeChart] <;> field_simp <;> ring
  show nodeSettle (starBack (armLower q)) = _
  ext i
  rw [nodeSettle_apply, axial_starBack_armLower, axisRun_bounds.1 (hrun i), el]
  fin_cases i
  · show settle (squeeze a + (nodeX (axial 0 (starBack q)) - axial 0 (starBack q))) = a
    rw [nodeX_eq_self (hsmall 0 (by decide)), sub_self, add_zero, settle_squeeze ha]
  · show settle (squeeze a / 2 + nodeU x + (nodeX (axial 1 (starBack q)) -
      axial 1 (starBack q))) = b
    rw [e1, nodeX_props.2.1,
      show squeeze a / 2 + nodeU x + (x - nodeU x) = squeeze b by rw [hxdef]; ring,
      settle_squeeze hb]
  · show settle (0 + (nodeX (axial 2 (starBack q)) - axial 2 (starBack q))) = 0
    rw [nodeX_eq_self (hsmall 2 (by decide)), sub_self, add_zero, settle_eq_self (by norm_num)]

/-- Near a hairpin at the middle of a node its plane is read in that plane. -/
theorem eventually_isReadPlane_node_centre {r : V} (hr : r ∈ hairpin) (h : r 0 ≤ 0) :
    ∀ᶠ p in 𝓝[framingPlane] r, IsReadPlane .node p := by
  have hc := fun i : Fin 3 => (Canon.UnknotTube.contDiff_coord i).continuous
  have hO : IsOpen {p : V | -8 / 5 < p 0 ∧ p 0 < 1 / 2 ∧ |p 1| < 8 / 5 ∧
      squeeze (p 1) - squeeze (p 0) / 2 < 141 / 100} :=
    (isOpen_lt continuous_const (hc 0)).inter ((isOpen_lt (hc 0) continuous_const).inter
      ((isOpen_lt (hc 1).abs continuous_const).inter (isOpen_lt
        ((contDiff_squeeze.continuous.comp (hc 1)).sub
          ((contDiff_squeeze.continuous.comp (hc 0)).div_const 2)) continuous_const)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds
    ⟨by linarith [neg_three_half_le_of_mem hr], by linarith,
      by linarith [abs_le_one_of_mem hr], profile_along_lt hr.2.1⟩), self_mem_nhdsWithin]
    with p ⟨h0, h0', h1, hx⟩ hp
  obtain ⟨a, b, rfl⟩ : ∃ a b, planePoint a b = p :=
    ⟨p 0, p 1, by ext i; fin_cases i <;> simp [planePoint, hp.2.1]⟩
  simp only [show planePoint a b 0 = a by simp [planePoint],
    show planePoint a b 1 = b by simp [planePoint]] at h0 h0' h1 hx
  obtain ⟨hb, he⟩ := nodeBack_centre (abs_le.2 ⟨by linarith, by linarith⟩) h0' h1.le hx.le
    (mapsTo_kindMap .node (mem_kindNhd_of_mem_framingPlane .node hp))
  refine ⟨fun hu => absurd (hb.2 0 (Or.inl rfl)) ?_, fun _ => ⟨hb, a,
    ⟨by linarith, by linarith⟩, he.trans (by simp [planePoint]), by simp [planePoint], ?_⟩⟩
  · rw [slotRotInv_zero']
    exact not_lt.2 hu
  · simpa [planePoint] using hp.2.2

/-- The middle of a hairpin at a node is read as it is. -/
theorem nodeBack_hairpin_centre {r : V} (hr : r ∈ hairpin) (h : r 0 ≤ 0) :
    nodeMap r ∈ backBody .node ∧ nodeBack (nodeMap r) = r := by
  have hd : nodeMap r ∈ starDomain .node := mapsTo_kindMap .node
    (mem_kindNhd_of_mem_framingPlane .node (hairpin_subset_framingPlane hr))
  rw [← planePoint_eq_of_mem hr] at hd ⊢
  exact nodeBack_centre (abs_le.2 ⟨by linarith [neg_three_half_le_of_mem hr], by linarith⟩)
    (by linarith) (by linarith [abs_le_one_of_mem hr]) (profile_along_lt hr.2.1).le hd

end Clasper.ModelBridge
