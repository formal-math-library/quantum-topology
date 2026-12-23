/-
The crossing function of the two sheets of the Y-clasper of the 3-torus on the parallel of the
solid torus of the node at slot `2`.
-/
import Canon.Lemmas.Clasper.TorusY.NodeTwoEstimates

/-!
# The crossing function on the parallel at slot `2` of the node

The parallel `s ↦ slotRot 2 (stdTube (s, 1))` of the solid torus of the node at slot `2` meets
both sheets of `Clasper.TorusY.sheetA`, `Clasper.TorusY.sheetB`: it runs through the clasp with
the component around the leaf at slot `2`, where the wall and the sheet cross, and, the three
components of the node being Borromean rings, through the cones at the slots `0` and `1`.  Cut
into sixteen arcs, at the angles `-50°, -40°, -34°, -20°, 20°, 27°, 34°, 40°, 47°, 90°, 130°,
150°, 180°, 210°, 230°, 270°, 310°`, it crosses one sheet at most on each arc, and the crossing
function `Ψ` takes the values

`y⁻¹, x⁻¹, y, 1, 1, 1, x, 1, 1, x⁻¹, 1, y, x, 1, y⁻¹, 1`

on them.  Their product `y⁻¹ x⁻¹ y² x y⁻¹` is trivial as soon as `y² = 1`.
-/

open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace Clasper.TorusY

section Crossing

variable {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle} {A B : C(LinkCompl, Circle)}
  {H : Type*} [Group H] {x y : H} {Ψ : ∀ p q : LinkCompl, Path p q → H}

/-- The first sheet function along the parallel at slot `2` of the node: the wall function of
the point `21/5 - (41/20) e^{is}`, which is the point of the parallel in the frame of the leaf
at slot `2`, times the cone function at slot `0`. -/
theorem sheetA_node_two (hd : IsSheetData wallT liftT conePT coneVT) (s : ℝ) :
    sheetA wallT conePT (toTorus (slotRot 2 (stdTube (s, 1)))) =
      wallFn (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) *
        coneP (slotRot 2 (stdTube (s, 1))) := by
  obtain ⟨h0, h1, h2⟩ := frame_sector s
  obtain ⟨hb1, hb2⟩ := node_two_bounds s
  rw [sheetA, hd.conePT_toTorus _ hb1 hb2]
  congr 1
  rw [node_two_eq_frame]
  exact hd.wallT_of_rigid _ h0 h1 h2

/-- The second sheet function along the parallel at slot `2` of the node. -/
theorem sheetB_node_two (hd : IsSheetData wallT liftT conePT coneVT) (s : ℝ) :
    sheetB liftT coneVT (toTorus (slotRot 2 (stdTube (s, 1)))) =
      -wedgeCollapse ((Circle.exp (2 * Real.pi * -(Real.sin (3 * s) / 4) / 16) : ℂ) *
          (liftFn (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) : ℂ)) *
        coneV (slotRot 2 (stdTube (s, 1))) := by
  obtain ⟨h0, h1, h2⟩ := frame_sector s
  obtain ⟨hb1, hb2⟩ := node_two_bounds s
  have hl : liftT (toTorus (slotRot 2 (stdTube (s, 1)))) =
      liftFn (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) := by
    rw [node_two_eq_frame]
    exact hd.liftT_of_rigid _ h0 h1 h2
  rw [IsSheetData.sheetB_toTorus, hd.coneVT_toTorus _ hb1 hb2, hl, node_two_fst]

/-- The two sheet functions along the parallel at slot `2` of the node, in terms of the wall
function at the frame point, the phase `nodeTwoPhase` and the level `nodeTwoLevel`. -/
theorem sheets_node_two (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) (s : ℝ) :
    A (c s) = wallFn (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) *
        wedgeCollapse (nodeTwoLevel s) ∧
      B (c s) = -wedgeCollapse (nodeTwoPhase s) *
        wedgeCollapse ((starRingEnd ℂ) (nodeTwoLevel (-s))) := by
  constructor
  · rw [hA, hc, sheetA_node_two hd, coneP_node_two]
  · rw [hB, hc, sheetB_node_two hd, coneV_node_two]
    rfl

/-- Where the frame point lies outside the collar of the wall, the two sheet functions along
the parallel are minus the cone functions. -/
theorem sheets_node_two_of_cos_le (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) {s : ℝ}
    (h : Real.cos s ≤ 3473 / 5248) :
    A (c s) = -wedgeCollapse (nodeTwoLevel s) ∧
      B (c s) = -wedgeCollapse ((starRingEnd ℂ) (nodeTwoLevel (-s))) := by
  obtain ⟨h1, h2⟩ := sheets_node_two hd hA hB c hc s
  rw [h1, h2, wallFn_frame_eq_neg_one (Or.inl h), wedgeCollapse_nodeTwoPhase_eq_one (Or.inl h),
    neg_one_mul, neg_one_mul]
  exact ⟨rfl, rfl⟩

/-- On the arc from `-50°` to `-40°` the parallel at slot `2` crosses the second sheet once. -/
theorem psi_node_two_arc_one (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (-50 * Real.pi / 180) (-40 * Real.pi / 180)) = y⁻¹ := by
  have hs := sheets_node_two hd hA hB c hc
  have hpi := Real.pi_pos
  have h40 := cos_forty
  have hsin : ∀ s ∈ Set.Icc (-50 * Real.pi / 180) (-40 * Real.pi / 180),
      Real.sin (3 * s) < 0 := fun s hs' =>
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs'.2]) (by linarith [hs'.1])
  rw [hΨ.arcPath_right_wedge c (by linarith) continuous_nodeTwoPhase.continuousOn
    (fun s hs' => nodeTwoPhase_re_neg_or (hsin s hs')) (fun s hs' => ?_) (fun s hs' => ?_)]
  · have ha : 0 < (nodeTwoPhase (-50 * Real.pi / 180)).im := by
      apply nodeTwoPhase_im_pos (hsin _ ⟨le_rfl, by linarith⟩) (Or.inl _)
      rw [show -50 * Real.pi / 180 = -(50 * Real.pi / 180) by ring, Real.cos_neg]
      exact cos_fifty
    have hb : (nodeTwoPhase (-40 * Real.pi / 180)).im < 0 := by
      have hcos : Real.cos (-40 * Real.pi / 180) = Real.cos (40 * Real.pi / 180) := by
        rw [show -40 * Real.pi / 180 = -(40 * Real.pi / 180) by ring, Real.cos_neg]
      apply nodeTwoPhase_im_neg (hsin _ ⟨by linarith, le_rfl⟩)
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
      · rw [hcos]
        exact h40.1
      · rw [hcos]
        linarith [h40.2]
    rw [if_neg (not_le.2 hb), if_pos ha.le, zero_sub, zpow_neg_one]
  · rw [(hs s).1, wedgeCollapse_nodeTwoLevel_eq_one 0 (by push_cast; linarith [hs'.1])
      (by push_cast; linarith [hs'.2]), mul_one]
    apply wallFn_frame_ne_one
    have h1 : Real.cos s ≤ Real.cos (40 * Real.pi / 180) := by
      apply cos_le_cos_of_le_abs (by positivity)
      · rw [abs_of_nonpos (by linarith [hs'.2])]
        linarith [hs'.1]
      · rw [abs_of_nonpos (by linarith [hs'.2])]
        linarith [hs'.2]
    linarith [h40.2]
  · rw [(hs s).2, wedgeCollapse_conj_nodeTwoLevel_eq_one 0 (by push_cast; linarith [hs'.2])
      (by push_cast; linarith [hs'.1]), mul_one]

/-- On the arc from `-40°` to `-34°` the parallel at slot `2` crosses the first sheet once. -/
theorem psi_node_two_arc_two (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (-40 * Real.pi / 180) (-34 * Real.pi / 180)) = x⁻¹ := by
  have hs := sheets_node_two hd hA hB c hc
  have hpi := Real.pi_pos
  have h40 := cos_forty
  have h34 := cos_thirty_four
  have hcos40 : Real.cos (-40 * Real.pi / 180) = Real.cos (40 * Real.pi / 180) := by
    rw [show -40 * Real.pi / 180 = -(40 * Real.pi / 180) by ring, Real.cos_neg]
  have hcos34 : Real.cos (-34 * Real.pi / 180) = Real.cos (34 * Real.pi / 180) := by
    rw [show -34 * Real.pi / 180 = -(34 * Real.pi / 180) by ring, Real.cos_neg]
  have ho : Continuous fun s : ℝ =>
      5 / 2 * (‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1‖ - 2) := by
    fun_prop
  rw [hΨ.arcPath_left_wall c (by linarith) ho.continuousOn (fun s hs' => ?_) (fun s hs' => ?_)]
  · have ha : 0 ≤ 5 / 2 *
        (‖(21 / 5 - 41 / 20 * Complex.exp ((-40 * Real.pi / 180 : ℝ) * Complex.I) : ℂ) - 1‖ -
          2) := by
      rw [frame_off_nonneg_iff, hcos40]
      exact h40.2.le
    have hb : ¬ 0 ≤ 5 / 2 *
        (‖(21 / 5 - 41 / 20 * Complex.exp ((-34 * Real.pi / 180 : ℝ) * Complex.I) : ℂ) - 1‖ -
          2) := by
      rw [frame_off_nonneg_iff, hcos34, not_le]
      exact h34.1
    rw [if_neg hb, if_pos ha, zero_sub, zpow_neg_one]
  · have habs : |s| = -s := abs_of_nonpos (by linarith [hs'.2])
    have h1 : Real.cos (40 * Real.pi / 180) ≤ Real.cos s :=
      cos_le_cos_of_abs_le (by linarith) (by rw [habs]; linarith [hs'.1])
    have h2 : Real.cos s ≤ Real.cos (34 * Real.pi / 180) :=
      cos_le_cos_of_le_abs (by positivity) (by rw [habs]; linarith [hs'.1])
        (by rw [habs]; linarith [hs'.2])
    have hσ := sheetHeight_frame_neg
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs'.2]) (by linarith [hs'.1]))
      (h40.1.trans h1) (h2.trans h34.2)
    have h3 : Real.sin (3 * s) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs'.2]) (by linarith [hs'.1])
    rw [(hs s).2, wedgeCollapse_conj_nodeTwoLevel_eq_one 0 (by push_cast; linarith [hs'.2])
      (by push_cast; linarith [hs'.1]), mul_one]
    exact fun h => wedgeCollapse_nodeTwoPhase_ne_neg_one (by linarith) (neg_eq_iff_eq_neg.1 h)
  · rw [(hs s).1, wedgeCollapse_nodeTwoLevel_eq_one 0 (by push_cast; linarith [hs'.1])
      (by push_cast; linarith [hs'.2]), mul_one]
    rfl

/-- On the arc from `-34°` to `-20°` the parallel at slot `2` crosses the second sheet once. -/
theorem psi_node_two_arc_three (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (-34 * Real.pi / 180) (-20 * Real.pi / 180)) = y := by
  have hs := sheets_node_two hd hA hB c hc
  have hpi := Real.pi_pos
  have h34 := cos_thirty_four
  have hsin : ∀ s ∈ Set.Icc (-34 * Real.pi / 180) (-20 * Real.pi / 180),
      Real.sin (3 * s) < 0 := fun s hs' =>
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs'.2]) (by linarith [hs'.1])
  rw [hΨ.arcPath_right_wedge c (by linarith) continuous_nodeTwoPhase.continuousOn
    (fun s hs' => nodeTwoPhase_re_neg_or (hsin s hs')) (fun s hs' => ?_) (fun s hs' => ?_)]
  · have ha : (nodeTwoPhase (-34 * Real.pi / 180)).im < 0 := by
      have hcos : Real.cos (-34 * Real.pi / 180) = Real.cos (34 * Real.pi / 180) := by
        rw [show -34 * Real.pi / 180 = -(34 * Real.pi / 180) by ring, Real.cos_neg]
      apply nodeTwoPhase_im_neg (hsin _ ⟨le_rfl, by linarith⟩)
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
      · rw [hcos]
        linarith [h34.1]
      · rw [hcos]
        exact h34.2
    have hb : 0 < (nodeTwoPhase (-20 * Real.pi / 180)).im := by
      apply nodeTwoPhase_im_pos (hsin _ ⟨by linarith, le_rfl⟩) (Or.inr _)
      rw [show -20 * Real.pi / 180 = -(20 * Real.pi / 180) by ring, Real.cos_neg]
      exact cos_twenty
    rw [if_pos hb.le, if_neg (not_le.2 ha), sub_zero, zpow_one]
  · rw [(hs s).1, wedgeCollapse_nodeTwoLevel_eq_one 0 (by push_cast; linarith [hs'.1])
      (by push_cast; linarith [hs'.2]), mul_one]
    apply wallFn_frame_ne_one
    have h1 : Real.cos (34 * Real.pi / 180) ≤ Real.cos s :=
      cos_le_cos_of_abs_le (by linarith)
        (by rw [abs_of_nonpos (by linarith [hs'.2])]; linarith [hs'.1])
    linarith [h34.1]
  · rw [(hs s).2, wedgeCollapse_conj_nodeTwoLevel_eq_one 0 (by push_cast; linarith [hs'.2])
      (by push_cast; linarith [hs'.1]), mul_one]

/-- On the arc from `-20°` to `20°` the parallel at slot `2` crosses neither sheet. -/
theorem psi_node_two_arc_four (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (-20 * Real.pi / 180) (20 * Real.pi / 180)) = 1 := by
  have hs := sheets_node_two hd hA hB c hc
  have hpi := Real.pi_pos
  have key : ∀ s ∈ Set.Icc (-20 * Real.pi / 180) (20 * Real.pi / 180),
      A (c s) = -1 ∧ B (c s) = -1 := by
    intro s hs'
    have hcos : 4753 / 5248 ≤ Real.cos s :=
      cos_twenty.trans (cos_le_cos_of_abs_le (by linarith)
        (abs_le.2 ⟨by linarith [hs'.1], hs'.2⟩))
    rw [(hs s).1, (hs s).2, wallFn_frame_eq_neg_one (Or.inr hcos),
      wedgeCollapse_nodeTwoPhase_eq_one (Or.inr hcos),
      wedgeCollapse_nodeTwoLevel_eq_one 0 (by push_cast; linarith [hs'.1])
        (by push_cast; linarith [hs'.2]),
      wedgeCollapse_conj_nodeTwoLevel_eq_one 0 (by push_cast; linarith [hs'.2])
        (by push_cast; linarith [hs'.1]), mul_one]
    exact ⟨rfl, rfl⟩
  exact hΨ.arcPath_eq_one c (by linarith)
    (fun s hs' => by rw [(key s hs').1]; exact circle_neg_one_ne_one)
    (fun s hs' => by rw [(key s hs').2]; exact circle_neg_one_ne_one)

/-- The second sheet function is not `1` on the part `0 < s ≤ 90°` of the parallel at slot `2`:
the point lies off the cone at slot `1` and not at the height of the sheet. -/
private theorem sheetB_node_two_ne_one_of_pos (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) {s : ℝ}
    (h0 : 0 < s) (h1 : s ≤ Real.pi / 2) : B (c s) ≠ 1 := by
  have hpi := Real.pi_pos
  have hV : wedgeCollapse ((starRingEnd ℂ) (nodeTwoLevel (-s))) = 1 := by
    refine wedgeCollapse_of_re_nonneg ?_
    rw [Complex.conj_re]
    exact nodeTwoLevel_re_nonneg 0 (by push_cast; linarith) (by push_cast; linarith)
  rw [(sheets_node_two hd hA hB c hc s).2, hV, mul_one]
  intro hcon
  refine wedgeCollapse_nodeTwoPhase_ne_neg_one (s := s) ?_ (by rw [← hcon, neg_neg])
  rcases lt_or_ge s (Real.pi / 3) with hs | hs
  · -- the point lies below the height `0` and the sheet above it
    have h3 : 0 < Real.sin (3 * s) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h4 := sheetHeight_frame_pos (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))
    linarith
  · -- the sheet runs at height `8`
    have h3 : Real.cos s ≤ 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hs
    rw [sheetHeight_frame_eq_eight (Or.inl (by linarith))]
    linarith [Real.neg_one_le_sin (3 * s)]

/-- The first sheet function is not `1` on the part `0 ≤ s ≤ 34°` of the parallel at slot `2`:
the point lies off the cone at slot `0` and inside the wall. -/
private theorem sheetA_node_two_ne_one_of_le (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 34 * Real.pi / 180) : A (c s) ≠ 1 := by
  have hpi := Real.pi_pos
  rw [(sheets_node_two hd hA hB c hc s).1, wedgeCollapse_of_re_nonneg
    (nodeTwoLevel_re_nonneg 0 (by push_cast; linarith) (by push_cast; linarith)), mul_one]
  refine wallFn_frame_ne_one (ne_of_gt (lt_of_lt_of_le cos_thirty_four.1 ?_))
  exact cos_le_cos_of_abs_le (by linarith) (by rwa [abs_of_nonneg h0])

/-- The first sheet function is not `1` on the part `40° ≤ s ≤ 90°` of the parallel at slot
`2`: up to `80°` the point lies off the cone at slot `0` and outside the wall, and from `80°` on
it lies above the cone, far from the wall. -/
private theorem sheetA_node_two_ne_one_of_ge (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) {s : ℝ}
    (h0 : 40 * Real.pi / 180 ≤ s) (h1 : s ≤ Real.pi / 2) : A (c s) ≠ 1 := by
  have hpi := Real.pi_pos
  rcases le_total s (4 * Real.pi / 9) with hs | hs
  · rw [(sheets_node_two hd hA hB c hc s).1, wedgeCollapse_of_re_nonneg
      (nodeTwoLevel_re_nonneg 0 (by push_cast; linarith) (by push_cast; linarith)), mul_one]
    refine wallFn_frame_ne_one (ne_of_lt (lt_of_le_of_lt ?_ cos_forty.2))
    exact cos_le_cos_of_abs_le (by linarith)
      (by rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 40 * Real.pi / 180)])
  · rw [(sheets_node_two_of_cos_le hd hA hB c hc
      (cos_le_of_mem (by linarith) (by linarith))).1]
    exact neg_wedgeCollapse_ne_one
      (nodeTwoLevel_im_pos 0 (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)).ne'

/-- On the arc from `20°` to `27°` the parallel at slot `2` crosses neither sheet. -/
theorem psi_node_two_arc_five (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (20 * Real.pi / 180) (27 * Real.pi / 180)) = 1 := by
  have hpi := Real.pi_pos
  refine hΨ.arcPath_eq_one c (by linarith) (fun s hs => ?_) (fun s hs => ?_)
  · exact sheetA_node_two_ne_one_of_le hd hA hB c hc (by linarith [hs.1]) (by linarith [hs.2])
  · exact sheetB_node_two_ne_one_of_pos hd hA hB c hc (by linarith [hs.1]) (by linarith [hs.2])

/-- On the arc from `27°` to `34°` the parallel at slot `2` crosses neither sheet. -/
theorem psi_node_two_arc_six (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (27 * Real.pi / 180) (34 * Real.pi / 180)) = 1 := by
  have hpi := Real.pi_pos
  refine hΨ.arcPath_eq_one c (by linarith) (fun s hs => ?_) (fun s hs => ?_)
  · exact sheetA_node_two_ne_one_of_le hd hA hB c hc (by linarith [hs.1]) hs.2
  · exact sheetB_node_two_ne_one_of_pos hd hA hB c hc (by linarith [hs.1]) (by linarith [hs.2])

/-- On the arc from `34°` to `40°` the parallel at slot `2` crosses the first sheet once. -/
theorem psi_node_two_arc_seven (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (34 * Real.pi / 180) (40 * Real.pi / 180)) = x := by
  have hpi := Real.pi_pos
  have hcont : Continuous fun s : ℝ =>
      5 / 2 * (‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1‖ - 2) := by
    fun_prop
  rw [hΨ.arcPath_left_wall c (by linarith) hcont.continuousOn
    (fun s hs => sheetB_node_two_ne_one_of_pos hd hA hB c hc (by linarith [hs.1])
      (by linarith [hs.2]))
    (fun s hs => by
      rw [(sheets_node_two hd hA hB c hc s).1, wedgeCollapse_of_re_nonneg
        (nodeTwoLevel_re_nonneg 0 (by push_cast; linarith [hs.1])
          (by push_cast; linarith [hs.2])), mul_one]
      rfl),
    if_pos ((frame_off_nonneg_iff _).2 cos_forty.2.le),
    if_neg (fun h => absurd ((frame_off_nonneg_iff _).1 h) (not_le.2 cos_thirty_four.1)),
    sub_zero, zpow_one]

/-- On the arc from `40°` to `47°` the parallel at slot `2` crosses neither sheet. -/
theorem psi_node_two_arc_eight (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (40 * Real.pi / 180) (47 * Real.pi / 180)) = 1 := by
  have hpi := Real.pi_pos
  refine hΨ.arcPath_eq_one c (by linarith) (fun s hs => ?_) (fun s hs => ?_)
  · exact sheetA_node_two_ne_one_of_ge hd hA hB c hc hs.1 (by linarith [hs.2])
  · exact sheetB_node_two_ne_one_of_pos hd hA hB c hc (by linarith [hs.1]) (by linarith [hs.2])

/-- On the arc from `47°` to `90°` the parallel at slot `2` crosses neither sheet. -/
theorem psi_node_two_arc_nine (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (47 * Real.pi / 180) (90 * Real.pi / 180)) = 1 := by
  have hpi := Real.pi_pos
  refine hΨ.arcPath_eq_one c (by linarith) (fun s hs => ?_) (fun s hs => ?_)
  · exact sheetA_node_two_ne_one_of_ge hd hA hB c hc (by linarith [hs.1]) (by linarith [hs.2])
  · exact sheetB_node_two_ne_one_of_pos hd hA hB c hc (by linarith [hs.1]) (by linarith [hs.2])

/-- On the arc from `90°` to `130°` the parallel at slot `2` crosses the first sheet once. -/
theorem psi_node_two_arc_ten (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (90 * Real.pi / 180) (130 * Real.pi / 180)) = x⁻¹ := by
  have hpi := Real.pi_pos
  have hcos : ∀ s ∈ Set.Icc (90 * Real.pi / 180) (130 * Real.pi / 180),
      Real.cos s ≤ 3473 / 5248 :=
    fun s hs => cos_le_of_mem (by linarith [hs.1]) (by linarith [hs.2])
  have key := hΨ.arcPath_left_wedge c (a := 90 * Real.pi / 180) (b := 130 * Real.pi / 180)
    (by linarith) continuous_nodeTwoLevel.continuousOn
    (fun s hs => Or.inl (nodeTwoLevel_re_neg 0 (by push_cast; linarith [hs.1])
      (by push_cast; linarith [hs.2])))
    (fun s hs => by
      rw [(sheets_node_two_of_cos_le hd hA hB c hc (hcos s hs)).2,
        wedgeCollapse_of_re_nonneg (by
          rw [Complex.conj_re]
          exact nodeTwoLevel_re_nonneg 0 (by push_cast; linarith [hs.2])
            (by push_cast; linarith [hs.1]))]
      exact circle_neg_one_ne_one)
    (fun s hs => (sheets_node_two_of_cos_le hd hA hB c hc (hcos s hs)).1)
  have h90 : 0 ≤ (nodeTwoLevel (90 * Real.pi / 180)).im :=
    (nodeTwoLevel_im_pos 0 (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)).le
  have h130 : ¬ 0 ≤ (nodeTwoLevel (130 * Real.pi / 180)).im :=
    not_le.2 (nodeTwoLevel_im_neg 0 (by push_cast; linarith) (by push_cast; linarith))
  rw [key, if_neg h130, if_pos h90, zero_sub, zpow_neg, zpow_one]

/-- On the arc from `130°` to `150°` the parallel at slot `2` crosses neither sheet. -/
theorem psi_node_two_arc_eleven (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (130 * Real.pi / 180) (150 * Real.pi / 180)) = 1 := by
  have hpi := Real.pi_pos
  have hcos : ∀ s ∈ Set.Icc (130 * Real.pi / 180) (150 * Real.pi / 180),
      Real.cos s ≤ 3473 / 5248 :=
    fun s hs => cos_le_of_mem (by linarith [hs.1]) (by linarith [hs.2])
  refine hΨ.arcPath_eq_one c (by linarith) (fun s hs => ?_) (fun s hs => ?_)
  · rw [(sheets_node_two_of_cos_le hd hA hB c hc (hcos s hs)).1]
    exact neg_wedgeCollapse_ne_one
      (nodeTwoLevel_im_neg 0 (by push_cast; linarith [hs.1]) (by push_cast; linarith [hs.2])).ne
  · rw [(sheets_node_two_of_cos_le hd hA hB c hc (hcos s hs)).2]
    rcases le_total s (140 * Real.pi / 180) with h | h
    · rw [wedgeCollapse_of_re_nonneg (by
        rw [Complex.conj_re]
        exact nodeTwoLevel_re_nonneg 0 (by push_cast; linarith) (by push_cast; linarith [hs.1]))]
      exact circle_neg_one_ne_one
    · refine neg_wedgeCollapse_ne_one ?_
      rw [Complex.conj_im]
      exact (neg_neg_of_pos (nodeTwoLevel_im_pos (-1) (Or.inr
        ⟨by push_cast; linarith [hs.2], by push_cast; linarith⟩))).ne

/-- On the arc from `150°` to `180°` the parallel at slot `2` crosses the second sheet once. -/
theorem psi_node_two_arc_twelve (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (150 * Real.pi / 180) (180 * Real.pi / 180)) = y := by
  have hpi := Real.pi_pos
  have hcos : ∀ s ∈ Set.Icc (150 * Real.pi / 180) (180 * Real.pi / 180),
      Real.cos s ≤ 3473 / 5248 :=
    fun s hs => cos_le_of_mem (by linarith [hs.1]) (by linarith [hs.2])
  have key := hΨ.arcPath_right_wedge c (a := 150 * Real.pi / 180) (b := 180 * Real.pi / 180)
    (u := fun s => (starRingEnd ℂ) (nodeTwoLevel (-s))) (by linarith)
    (Complex.continuous_conj.comp (continuous_nodeTwoLevel.comp continuous_neg)).continuousOn
    (fun s hs => Or.inl (by
      rw [Complex.conj_re]
      exact nodeTwoLevel_re_neg (-1) (by push_cast; linarith [hs.2])
        (by push_cast; linarith [hs.1])))
    (fun s hs => by
      rw [(sheets_node_two_of_cos_le hd hA hB c hc (hcos s hs)).1]
      exact neg_wedgeCollapse_ne_one
        (nodeTwoLevel_im_neg 0 (by push_cast; linarith [hs.1]) (by push_cast; linarith [hs.2])).ne)
    (fun s hs => (sheets_node_two_of_cos_le hd hA hB c hc (hcos s hs)).2)
  have h150 : ¬ 0 ≤ ((starRingEnd ℂ) (nodeTwoLevel (-(150 * Real.pi / 180)))).im := by
    rw [Complex.conj_im, not_le]
    exact neg_neg_of_pos (nodeTwoLevel_im_pos (-1) (Or.inr
      ⟨by push_cast; linarith, by push_cast; linarith⟩))
  have h180 : 0 ≤ ((starRingEnd ℂ) (nodeTwoLevel (-(180 * Real.pi / 180)))).im := by
    rw [Complex.conj_im]
    exact (neg_pos.2 (nodeTwoLevel_im_neg (-1) (by push_cast; linarith)
      (by push_cast; linarith))).le
  rw [key, if_pos h180, if_neg h150, sub_zero, zpow_one]

/-- On the arc from `180°` to `210°` the parallel at slot `2` crosses the first sheet once. -/
theorem psi_node_two_arc_thirteen (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (180 * Real.pi / 180) (210 * Real.pi / 180)) = x := by
  have hpi := Real.pi_pos
  have hcos : ∀ s ∈ Set.Icc (180 * Real.pi / 180) (210 * Real.pi / 180),
      Real.cos s ≤ 3473 / 5248 :=
    fun s hs => cos_le_of_mem (by linarith [hs.1]) (by linarith [hs.2])
  have key := hΨ.arcPath_left_wedge c (a := 180 * Real.pi / 180) (b := 210 * Real.pi / 180)
    (by linarith) continuous_nodeTwoLevel.continuousOn
    (fun s hs => Or.inl (nodeTwoLevel_re_neg 0 (by push_cast; linarith [hs.1])
      (by push_cast; linarith [hs.2])))
    (fun s hs => by
      rw [(sheets_node_two_of_cos_le hd hA hB c hc (hcos s hs)).2]
      refine neg_wedgeCollapse_ne_one ?_
      rw [Complex.conj_im]
      exact (neg_pos.2 (nodeTwoLevel_im_neg (-1) (by push_cast; linarith [hs.2])
        (by push_cast; linarith [hs.1]))).ne')
    (fun s hs => (sheets_node_two_of_cos_le hd hA hB c hc (hcos s hs)).1)
  have h180 : ¬ 0 ≤ (nodeTwoLevel (180 * Real.pi / 180)).im :=
    not_le.2 (nodeTwoLevel_im_neg 0 (by push_cast; linarith) (by push_cast; linarith))
  have h210 : 0 ≤ (nodeTwoLevel (210 * Real.pi / 180)).im :=
    (nodeTwoLevel_im_pos 0 (Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩)).le
  rw [key, if_pos h210, if_neg h180, sub_zero, zpow_one]

/-- On the arc from `210°` to `230°` the parallel at slot `2` crosses neither sheet. -/
theorem psi_node_two_arc_fourteen (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (210 * Real.pi / 180) (230 * Real.pi / 180)) = 1 := by
  have hpi := Real.pi_pos
  have hs : ∀ s ∈ Set.Icc (210 * Real.pi / 180) (230 * Real.pi / 180),
      A (c s) = -wedgeCollapse (nodeTwoLevel s) ∧
        B (c s) = -wedgeCollapse ((starRingEnd ℂ) (nodeTwoLevel (-s))) := fun s hs' =>
    sheets_node_two_of_cos_le hd hA hB c hc
      (cos_le_of_mem (by linarith [hs'.1]) (by linarith [hs'.2]))
  refine hΨ.arcPath_eq_one c (by linarith) (fun s hs' => ?_) (fun s hs' => ?_)
  · rw [(hs s hs').1]
    rcases le_total s (11 * Real.pi / 9) with h | h
    · exact neg_wedgeCollapse_ne_one (nodeTwoLevel_im_pos 0
        (Or.inr ⟨by push_cast; linarith [hs'.1], by push_cast; linarith⟩)).ne'
    · rw [wedgeCollapse_nodeTwoLevel_eq_one 1 (by push_cast; linarith)
        (by push_cast; linarith [hs'.2])]
      exact circle_neg_one_ne_one
  · rw [(hs s hs').2]
    apply neg_wedgeCollapse_ne_one
    rw [Complex.conj_im]
    exact neg_ne_zero.2 (nodeTwoLevel_im_neg (-1) (by push_cast; linarith [hs'.2])
      (by push_cast; linarith [hs'.1])).ne

/-- On the arc from `230°` to `270°` the parallel at slot `2` crosses the second sheet once. -/
theorem psi_node_two_arc_fifteen (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (230 * Real.pi / 180) (270 * Real.pi / 180)) = y⁻¹ := by
  have hpi := Real.pi_pos
  have hs : ∀ s ∈ Set.Icc (230 * Real.pi / 180) (270 * Real.pi / 180),
      A (c s) = -wedgeCollapse (nodeTwoLevel s) ∧
        B (c s) = -wedgeCollapse ((starRingEnd ℂ) (nodeTwoLevel (-s))) := fun s hs' =>
    sheets_node_two_of_cos_le hd hA hB c hc
      (cos_le_of_mem (by linarith [hs'.1]) (by linarith [hs'.2]))
  have hu : Continuous fun s : ℝ => (starRingEnd ℂ) (nodeTwoLevel (-s)) :=
    Complex.continuous_conj.comp (continuous_nodeTwoLevel.comp continuous_neg)
  rw [hΨ.arcPath_right_wedge c (by linarith) hu.continuousOn (fun s hs' => Or.inl ?_)
    (fun s hs' => ?_) (fun s hs' => (hs s hs').2)]
  · have ha : 0 < ((starRingEnd ℂ) (nodeTwoLevel (-(230 * Real.pi / 180)))).im := by
      rw [Complex.conj_im]
      exact neg_pos.2 (nodeTwoLevel_im_neg (-1) (by push_cast; linarith) (by push_cast; linarith))
    have hb : ((starRingEnd ℂ) (nodeTwoLevel (-(270 * Real.pi / 180)))).im < 0 := by
      rw [Complex.conj_im]
      exact neg_lt_zero.2 (nodeTwoLevel_im_pos (-1)
        (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩))
    rw [if_neg (not_le.2 hb), if_pos ha.le, zero_sub, zpow_neg_one]
  · rw [Complex.conj_re]
    exact nodeTwoLevel_re_neg (-1) (by push_cast; linarith [hs'.2])
      (by push_cast; linarith [hs'.1])
  · rw [(hs s hs').1, wedgeCollapse_nodeTwoLevel_eq_one 1 (by push_cast; linarith [hs'.1])
      (by push_cast; linarith [hs'.2])]
    exact circle_neg_one_ne_one

/-- On the arc from `270°` to `310°` the parallel at slot `2` crosses neither sheet. -/
theorem psi_node_two_arc_sixteen (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (270 * Real.pi / 180) (310 * Real.pi / 180)) = 1 := by
  have hpi := Real.pi_pos
  have hs : ∀ s ∈ Set.Icc (270 * Real.pi / 180) (310 * Real.pi / 180),
      A (c s) = -wedgeCollapse (nodeTwoLevel s) ∧
        B (c s) = -wedgeCollapse ((starRingEnd ℂ) (nodeTwoLevel (-s))) := fun s hs' =>
    sheets_node_two_of_cos_le hd hA hB c hc
      (cos_le_of_mem (by linarith [hs'.1]) (by linarith [hs'.2]))
  refine hΨ.arcPath_eq_one c (by linarith) (fun s hs' => ?_) (fun s hs' => ?_)
  · rw [(hs s hs').1, wedgeCollapse_nodeTwoLevel_eq_one 1 (by push_cast; linarith [hs'.1])
      (by push_cast; linarith [hs'.2])]
    exact circle_neg_one_ne_one
  · rw [(hs s hs').2]
    rcases le_total s (14 * Real.pi / 9) with h | h
    · apply neg_wedgeCollapse_ne_one
      rw [Complex.conj_im]
      exact neg_ne_zero.2 (nodeTwoLevel_im_pos (-1)
        (Or.inl ⟨by push_cast; linarith, by push_cast; linarith [hs'.1]⟩)).ne'
    · rw [wedgeCollapse_conj_nodeTwoLevel_eq_one (-1) (by push_cast; linarith [hs'.2])
        (by push_cast; linarith)]
      exact circle_neg_one_ne_one

/-- **The parallel of the solid torus of the node at slot `2`**: the crossing function is
trivial on it as soon as the letter `y` is an involution. -/
theorem psi_parallel_node_two (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (hy : y * y = 1) (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 2 (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (-50 * Real.pi / 180) (-50 * Real.pi / 180 + 2 * Real.pi)) = 1 := by
  have e : -50 * Real.pi / 180 + 2 * Real.pi = 310 * Real.pi / 180 := by ring
  rw [e, hΨ.arcPath_mul c (-50 * Real.pi / 180) (-40 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (-40 * Real.pi / 180) (-34 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (-34 * Real.pi / 180) (-20 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (-20 * Real.pi / 180) (20 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (20 * Real.pi / 180) (27 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (27 * Real.pi / 180) (34 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (34 * Real.pi / 180) (40 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (40 * Real.pi / 180) (47 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (47 * Real.pi / 180) (90 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (90 * Real.pi / 180) (130 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (130 * Real.pi / 180) (150 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (150 * Real.pi / 180) (180 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (180 * Real.pi / 180) (210 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (210 * Real.pi / 180) (230 * Real.pi / 180) (310 * Real.pi / 180),
    hΨ.arcPath_mul c (230 * Real.pi / 180) (270 * Real.pi / 180) (310 * Real.pi / 180),
    psi_node_two_arc_one hd hA hB hΨ c hc, psi_node_two_arc_two hd hA hB hΨ c hc,
    psi_node_two_arc_three hd hA hB hΨ c hc, psi_node_two_arc_four hd hA hB hΨ c hc,
    psi_node_two_arc_five hd hA hB hΨ c hc, psi_node_two_arc_six hd hA hB hΨ c hc,
    psi_node_two_arc_seven hd hA hB hΨ c hc, psi_node_two_arc_eight hd hA hB hΨ c hc,
    psi_node_two_arc_nine hd hA hB hΨ c hc, psi_node_two_arc_ten hd hA hB hΨ c hc,
    psi_node_two_arc_eleven hd hA hB hΨ c hc, psi_node_two_arc_twelve hd hA hB hΨ c hc,
    psi_node_two_arc_thirteen hd hA hB hΨ c hc, psi_node_two_arc_fourteen hd hA hB hΨ c hc,
    psi_node_two_arc_fifteen hd hA hB hΨ c hc, psi_node_two_arc_sixteen hd hA hB hΨ c hc]
  have e' : y⁻¹ * (x⁻¹ * (y * (1 * (1 * (1 * (x * (1 * (1 * (x⁻¹ * (1 * (y * (x * (1 *
      (y⁻¹ * 1)))))))))))))) = y⁻¹ * x⁻¹ * (y * y) * x * (y * y)⁻¹ * y := by
    group
  rw [e', hy]
  group

end Crossing

end Clasper.TorusY
