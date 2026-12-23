/-
The turn above a hole near the loops and the coupon.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapNearGraph
import Canon.DefectTQFT.Proofs.RT.Handlebody.TopSlices

/-!
# The turn above a hole near the graph

Near the coupon and the loops the turn of the slices above a hole is the full turn of the loop
over the hole at its top.

## Main results

* `DefectTQFT.HandlebodyModel.exists_nhd_topTurn`: the turn near the graph.
-/

open scoped ContDiff Topology
open Set Filter DGGPR
open DGGPR.StateSpace (Handlebody.loopStrand Handlebody.loopPlace Handlebody.loopProfile
  Handlebody.loopHeight Handlebody.handleSquare Handlebody.xinv)
open RibbonGraphB (smoothStep)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ}

theorem sq_cos_le_half {x : ℝ} (h : |x| < 3 / 5) (h' : Real.cos (Real.pi / 4) ≤ |x|) : False := by
  have h2 : (1 : ℝ) / 2 ≤ x ^ 2 := by
    rw [← sq_abs]
    refine le_trans ?_ (pow_le_pow_left₀ (by rw [Real.cos_pi_div_four]; positivity) h' 2)
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [abs_lt.1 h]

/-- A loop is a half ellipse where it is near the middle of its hole. -/
theorem loopProfile_eq_cos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : |Handlebody.loopProfile s| < 3 / 5) :
    Handlebody.loopProfile s = Real.cos (Real.pi * s) := by
  have hπ := Real.pi_pos
  by_cases h1 : s < 1 / 4
  · exfalso
    have hc : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * s) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [hs.1]) (by linarith) (by nlinarith)
    have hc0 : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    refine sq_cos_le_half h (le_trans ?_ (le_abs_self _))
    rw [Handlebody.loopProfile,
      RibbonGraphB.smoothStep_of_le (a := 3 / 4) (by norm_num) (by linarith)]
    nlinarith [RibbonGraphB.smoothStep_le_one (1 / 8) (1 / 4) s, Real.cos_le_one (Real.pi * s)]
  by_cases h2 : 3 / 4 < s
  · exfalso
    have hc : Real.cos (Real.pi * s) ≤ -Real.cos (Real.pi / 4) := by
      rw [← Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by nlinarith [hs.2]) (by nlinarith)
    have hc0 : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    refine sq_cos_le_half h (le_trans ?_ (neg_le_abs _))
    rw [Handlebody.loopProfile,
      RibbonGraphB.smoothStep_of_ge (a := 1 / 8) (by norm_num) (by linarith)]
    nlinarith [RibbonGraphB.smoothStep_nonneg (3 / 4) (7 / 8) s,
      Real.neg_one_le_cos (Real.pi * s)]
  rw [Handlebody.loopProfile,
    RibbonGraphB.smoothStep_of_ge (a := 1 / 8) (by norm_num) (by linarith),
    RibbonGraphB.smoothStep_of_le (a := 3 / 4) (by norm_num) (by linarith)]
  ring

/-- Where the points of the graph are, seen from the middle of the hole `j`. -/
theorem graphPoints_top (j : Fin (g + 1)) {q : ℝ × ℝ × ℝ} (hq : q ∈ graphPoints g) :
    q.2.2 = 0 ∧ (q.2.1 < -(1 / 2) ∨ 11 / 100 < |q.1 - holeMiddle j| ∨
      (|q.1 - holeMiddle j| < 19 / 100 ∧ q.2.1 = topOrdinate j q.1)) := by
  obtain ⟨p, hp, rfl⟩ := hq
  rcases hp with hp | hp
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    rw [Handlebody.loopStrand, cubeToSpace_xinv]
    refine ⟨rfl, Or.inr ?_⟩
    dsimp only
    by_cases hfar : 11 / 100 < |Handlebody.loopPlace g i s - holeMiddle j|
    · exact Or.inl hfar
    refine Or.inr ⟨by linarith, ?_⟩
    obtain ⟨hp1, hp2⟩ := abs_le.1 (StateSpace.Handlebody.abs_loopProfile_le s)
    obtain ⟨h1, h2⟩ := abs_le.1 (not_lt.1 hfar)
    simp only [Handlebody.loopPlace, holeMiddle] at h1 h2 ⊢
    obtain rfl : i = j := by
      refine Fin.ext (le_antisymm ?_ ?_) <;> by_contra hne <;> rw [not_le] at hne
      · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hne
        linarith
      · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hne
        linarith
    have hc := loopProfile_eq_cos hs (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [topOrdinate, holeMiddle, hc, Handlebody.loopHeight]
    have e : (3 * (((i : ℕ) : ℝ) + 1) - 29 / 20 * Real.cos (Real.pi * s) -
        3 * (((i : ℕ) : ℝ) + 1)) / (29 / 20) = -Real.cos (Real.pi * s) := by ring
    rw [e, neg_sq, ← Real.sin_sq, Real.sqrt_sq
      (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hs.1, Real.pi_pos])
        (by nlinarith [hs.2, Real.pi_pos]))]
    ring
  · obtain ⟨u, hu, rfl⟩ := hp
    rw [Handlebody.handleSquare, cubeToSpace_xinv]
    refine ⟨rfl, Or.inl ?_⟩
    have h2 : u.2 ≤ 1 := hu.2.2
    dsimp only
    linarith

theorem topTurn_of_turns {j : ℕ} {q : ℝ × ℝ × ℝ} {n : ℤ}
    (h : turnAngle (holeMiddle j - 1 / 10) (holeMiddle j + 1 / 10) q.1 = n * (2 * Real.pi)) :
    topTurn j q = q := by
  rw [topTurn]
  split_ifs
  · have hs : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi _
    simp only [h, Real.cos_int_mul_two_pi, hs]
    simp
  · rfl

/-- **The turn above a hole near the graph.** -/
theorem exists_nhd_topTurn (j : Fin (g + 1)) :
    ∃ V : Set (ℝ × ℝ × ℝ), IsOpen V ∧ graphPoints g ⊆ V ∧
      ∀ q ∈ V, (topSlices g j).turn (topAngle j) q = topTurn j q := by
  set S := topSlices g j
  have hN : Continuous fun q : ℝ × ℝ × ℝ =>
      (q.2.1 - topOrdinate j q.1) ^ 2 + (turnRatio * q.2.2) ^ 2 := by
    have := (continuous_topOrdinate j).comp (continuous_fst (X := ℝ) (Y := ℝ × ℝ))
    fun_prop
  have hx : Continuous fun q : ℝ × ℝ × ℝ => |q.1 - holeMiddle j| := by fun_prop
  have hy : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  refine ⟨{q | q.2.1 < -(1 / 2)} ∪ {q | 11 / 100 < |q.1 - holeMiddle j|} ∪
    {q | |q.1 - holeMiddle j| < 19 / 100 ∧
      (q.2.1 - topOrdinate j q.1) ^ 2 + (turnRatio * q.2.2) ^ 2 < (1 / 10) ^ 2},
    ((isOpen_lt hy continuous_const).union (isOpen_lt continuous_const hx)).union
      ((isOpen_lt hx continuous_const).inter (isOpen_lt hN continuous_const)), ?_, ?_⟩
  · intro q hq
    obtain ⟨hz, h | h | ⟨h1, h2⟩⟩ := graphPoints_top j hq
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h1, by rw [h2, hz]; norm_num⟩
  rintro q ((hq | hq) | ⟨hq, hr⟩)
  · -- below the axis nothing is turned
    have hq' : q.2.1 < -(1 / 2) := hq
    rw [topTurn, if_neg fun h => ?_]
    · refine S.turn_of_notMem fun p hp _ e => ?_
      have hb : 0 < (topPlace j p).2.1 := hp.2.1.1
      rw [← e] at hq'
      change (topPlace j p).2.1 < _ at hq'
      linarith
    · have := (topOrdinate_mem (h.1.trans (by norm_num))).1
      linarith [(abs_lt.1 h.2).1]
  · have hq' : 1 / 10 ≤ |q.1 - holeMiddle j| := le_trans (by norm_num) (le_of_lt hq)
    obtain ⟨n, hn⟩ := topAngle_int_of_far (q := (q.1, 0)) hq'
    rw [topAngle_eq] at hn
    rw [topTurn_of_turns hn]
    refine S.turn_of_int fun p _ hp _ => ⟨n, ?_⟩
    rw [topAngle_eq]
    dsimp only
    rw [show p.1 = q.1 by rw [← hp]; rfl, hn]
  · -- near the loop the round coordinates are the slice coordinates
    set p := topCoord j q with hp
    have hn : Complex.normSq p.2 < (1 / 10) ^ 2 := by
      rw [Complex.normSq_apply]
      simpa [hp, topCoord, sq] using hr
    have hq' : |p.1 - holeMiddle j| < 2 / 5 := lt_trans hq (by norm_num)
    obtain ⟨hd, hf⟩ := top_le_topField j hq' (hn.trans (by norm_num))
    obtain ⟨hd', hf'⟩ := top_le_topField j (p := rotateSlices (topAngle j) p) hq'
      (by rw [normSq_rotateSlices]; exact hn.trans (by norm_num))
    have hmem : p ∈ S.discs := by
      refine ⟨⟨by linarith [(abs_lt.1 hq).1, show p.1 = q.1 from rfl],
        by linarith [(abs_lt.1 hq).2, show p.1 = q.1 from rfl]⟩, le_trans hn.le ?_⟩
      rw [topRimSq, le_div_iff₀ (show 0 < topCoeff g from (topField g j).coeff_pos)]
      have hE := Canon.HandlebodyProfile.edge_pos
      have : topCoeff g ≤ Canon.HandlebodyProfile.edge / 4 :=
        div_le_div_of_nonneg_left hE.le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) g])
      linarith [middle_le_half_edge g]
    have e := S.turn_of_top_le (A := topAngle j) hd hmem hf hd' hf'
    rw [show S.place p = q from topPlace_topCoord j q] at e
    rw [e]
    have habs : |q.2.1 - topOrdinate j q.1| < 1 / 10 :=
      abs_lt_of_sq_lt_sq (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hr) (by norm_num)
    rw [topTurn, if_pos ⟨lt_trans hq (by norm_num), habs⟩]
    show topPlace j (p.1, (Circle.exp (topAngle j (p.1, Complex.normSq p.2)) : ℂ) * p.2) = _
    rw [topAngle_eq]
    have htr := turnRatio_pos.ne'
    simp [topPlace, hp, topCoord, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    constructor
    · ring
    · field_simp

end DefectTQFT.HandlebodyModel

end
